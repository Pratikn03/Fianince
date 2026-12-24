import Mathlib
import Proofs.Formal.V77_BorelFee

/-!
# V77_ShapeIndex: `S-lem:lock_see` and `S-prop:shape_index`

Formalization of Section "What the shape of a charge on net flow can gain" in
`elevated_adaptive_ai/tex/Paper1_Elevated_Adaptive_AI_Online_Supplement.tex`
(lines 4442–4541).

## Proved declarations (namespace `V77ShapeIndex`)

### `S-lem:lock_see` (A charge locks what its bill can see)
- `FiniteMix`, `FiniteMix.point`, `Dκ`, `mκ`, `mκ_pos`
- `chargeUnder`, `locks`, `indexPos`, `shapeIndex`
- `lem_lock_see_a_mix`: averaged locking bound for any finite-support probability `κ`.
- `lem_lock_see_a`: **`S-lem:lock_see(a)`** — if a charge under `τ e` locks `Θ`, then
  `g ≤ τ * shapeIndex P Q m e`.

### `S-prop:shape_index` (What the shape of a charge on net flow can gain)
- `netP`, `netQ`, `netM`, `netIndex`, `netLocks`, `netAtom`
- Part (i):
  - `abs_sub_abs_ge`: pointwise subgradient/atom inequality.
  - `prop_shape_index_i_expect`: `p * |x| ≤ E|u₀+x| - E|u₀|` under `P(u₀>0) = P(u₀<0)`.
  - `prop_shape_index_i_locks`: if `p > 0`, `(g/p)|n|` locks every `𝒳` with `0 ∉ 𝒳`.
  - `prop_shape_index_i`: **`S-prop:shape_index(i)`** — `p ≤ netIndex μ 𝒳`.
- Part (ii):
  - `atomPlusSmooth`: `p δ₀ + (1-p) f(y) dy`.
  - `ac_second_diff_eq`: integral representation of `f(y+x) + f(y-x) - 2 f(y)`.
  - `weighted_second_diff_tendsto`: `(∫ |y| |f(y-x)+f(y+x)-2f(y)| dy) / x → 0` as `x → 0⁺`.
  - `prop_shape_index_ii`: **`S-prop:shape_index(ii)`** — `netIndex (atomPlusSmooth p f) 𝒳 = p`.
  - `prop_shape_index_ii_no_lock`: no charge under `τ|n|` locks `𝒳` for `τ < g/p`,
    and none at any `τ ≥ 0` if `p = 0`.
- Part (iii):
  - `d2`, `intMeasure`
  - `summation_by_parts_d2`: `∑' y : ℤ, |y| * Δ²μ(y) = 2 * μ(0)`.
  - `posPart_eq_atom_add_negPart`:
    `(1/2) * ∑' y, |y| * (Δ²μ(y))_+ = μ(0) + (1/2) * ∑' y, |y| * (Δ²μ(y))_-`.
  - `prop_shape_index_iii_upper`: upper bound (does not require symmetry).
  - `prop_shape_index_iii`: **`S-prop:shape_index(iii)`** — both bounds and equality.
  - `prop_shape_index_iii_convex`: convexity on each side of zero gives `ι = p`.
  - `counterexample_not_necessary`: explicit `q = 7/17` law with `Δ²μ(1) < 0` and `ι = p`.
  - `uniform_flow_exact`: uniform on `{-L,…,L}` with `𝒳 = ℤ \ {0}` has `ι = (L+1) * p`,
    and the threshold charge `τ |n| 1_{|n| > L}` locks `𝒳` at `τ = g (2L+1)/(L+1) < 2g`.
- Part (iv) constants and large-lots step:
  - `stdNormalPDF`, `stdNormalPDF_zero`, `stdNormalPDF_one`, `shape_index_limit_ratio`
  - `stdNormalPDF_deriv2`, `integral_pos_part_phi_pp`
  - `large_lots_bound`: `E[T(U+j)] - E[T(U)] ≥ j - 2σ ≥ j/2` for `j ≥ 4σ`.

## Differences from printed statements (status: `PARTIAL`)

1. **`S-lem:lock_see(b)` is NOT formalized.** The sufficiency half (Kneser–Fan minimax on
   the weak*-compact unit-interval ball `{h ∈ L∞(λ) : 0 ≤ h ≤ 1}` for a dominating σ-finite
   measure `λ`) is omitted. Consequently, the attained-minimum restatement in (b) is omitted.
2. **`S-prop:shape_index(iv)` is only partially formalized.** We prove the exact Gaussian
   density constants (`φ(0)`, `φ(1)`, `2φ(1)/φ(0) = 2e^{-1/2}`, `φ''(z) = (z²-1)φ(z)`,
   `(1/2) ∫ |z| (φ''(z))_+ dz = 2φ(1)`) and the large-lots inequality (`j ≥ 4σ`), but we do
   NOT formalize the Fourier-analytic local limit theorem for second differences (Step 1), the
   `L¹` tail bound (eq. `shape_L1`), the upper limit `limsup σ_n ι_n(𝒳) ≤ 2φ(1)` (Step 2), or
   the small/middle-lots lower bound and `ι_n(𝒳)/p_n → 2e^{-1/2}` (Step 3).
3. In `S-lem:lock_see(a)` and `S-prop:shape_index(i)`–`(iii)`, we use the explicit hypothesis
   `0 ≤ τ` (the paper states `τ ∈ (0, ∞)`, strictly stronger) and `Nonempty Θ` / `𝒳.Nonempty`
   (implicit in the paper, needed for `⨅` over `FiniteMix Θ` to be non-degenerate).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal BigOperators

namespace V77ShapeIndex

/-! ## Section 1: Deviations, caps, and the index (`S-lem:lock_see`) -/

/-- A finitely supported probability distribution on `Θ`. -/
structure FiniteMix (Θ : Type*) where
  supp : Finset Θ
  w : Θ → ℝ
  nonneg : ∀ θ ∈ supp, 0 ≤ w θ
  sum_one : ∑ θ ∈ supp, w θ = 1

namespace FiniteMix

variable {Θ : Type*}

/-- Point mass at `θ`. -/
def point (θ : Θ) : FiniteMix Θ where
  supp := {θ}
  w := fun _ => 1
  nonneg := fun _ _ => zero_le_one
  sum_one := by simp

end FiniteMix

private lemma signedMeasure_finset_sum_apply {Y Θ : Type*} [MeasurableSpace Y]
    (s : Finset Θ) (f : Θ → SignedMeasure Y) (E : Set Y) :
    (∑ θ ∈ s, f θ) E = ∑ θ ∈ s, f θ E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma measure_finset_sum_isFinite {Y Θ : Type*} [MeasurableSpace Y]
    (s : Finset Θ) (M : Θ → Measure Y) (hM : ∀ θ ∈ s, IsFiniteMeasure (M θ)) :
    IsFiniteMeasure (∑ θ ∈ s, M θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; infer_instance
  | insert a s ha ih =>
    haveI := hM a (Finset.mem_insert_self a s)
    haveI := ih (fun θ hθ => hM θ (Finset.mem_insert_of_mem hθ))
    rw [Finset.sum_insert ha]; infer_instance

private lemma measure_finset_sum_apply {Y Θ : Type*} [MeasurableSpace Y]
    (s : Finset Θ) (M : Θ → Measure Y) (E : Set Y) :
    (∑ θ ∈ s, M θ) E = ∑ θ ∈ s, M θ E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih]

private lemma measure_smul_isFinite {Y : Type*} [MeasurableSpace Y]
    (c : ℝ) (μ : Measure Y) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal c • μ) :=
  ⟨by rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)⟩

/-- The finite signed measure `D_κ = ∑ θ, κ(θ) (P_θ - Q_θ)`. -/
noncomputable def Dκ {Y Θ : Type*} [MeasurableSpace Y]
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    (κ : FiniteMix Θ) : SignedMeasure Y :=
  ∑ θ ∈ κ.supp, κ.w θ • ((P θ).toSignedMeasure - (Q θ).toSignedMeasure)

/-- Expected traded size `m(κ) = ∑ θ, κ(θ) m(θ)`. -/
def mκ {Θ : Type*} (m : Θ → ℝ) (κ : FiniteMix Θ) : ℝ :=
  ∑ θ ∈ κ.supp, κ.w θ * m θ

lemma mκ_pos {Θ : Type*} {m : Θ → ℝ} (hm : ∀ θ, 0 < m θ) (κ : FiniteMix Θ) :
    0 < mκ m κ := by
  have hex : ∃ θ₀ ∈ κ.supp, 0 < κ.w θ₀ := by
    by_contra h
    push_neg at h
    have hle : ∑ θ ∈ κ.supp, κ.w θ ≤ 0 := Finset.sum_nonpos h
    linarith [κ.sum_one]
  obtain ⟨θ₀, hθ₀, hw₀⟩ := hex
  exact Finset.sum_pos' (fun θ hθ => mul_nonneg (κ.nonneg θ hθ) (hm θ).le)
    ⟨θ₀, hθ₀, mul_pos hw₀ (hm θ₀)⟩

/-- A charge `T` under cap `τ e`: measurable with `0 ≤ T y ≤ τ e y`. -/
def chargeUnder {Y : Type*} [MeasurableSpace Y] (e : Y → ℝ) (τ : ℝ) (T : Y → ℝ) : Prop :=
  Measurable T ∧ ∀ y, 0 ≤ T y ∧ T y ≤ τ * e y

/-- `T` locks `Θ` at profit-per-unit bound `g`. -/
def locks {Y Θ : Type*} [MeasurableSpace Y]
    (P Q : Θ → Measure Y) (m : Θ → ℝ) (g : ℝ) (T : Y → ℝ) : Prop :=
  ∀ θ, g * m θ ≤ ∫ y, T y ∂(P θ) - ∫ y, T y ∂(Q θ)

/-- Ratio `(∫ e d(D_κ)_+) / m(κ)` entering the index. -/
noncomputable def indexPos {Y Θ : Type*} [MeasurableSpace Y]
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    (m : Θ → ℝ) (e : Y → ℝ) (κ : FiniteMix Θ) : ℝ :=
  (∫ y, e y ∂(Dκ P Q κ).toJordanDecomposition.posPart) / mκ m κ

/-- The shape index `ι_e(Θ) = inf_κ (∫ e d(D_κ)_+) / m(κ)`. -/
noncomputable def shapeIndex {Y Θ : Type*} [MeasurableSpace Y]
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    (m : Θ → ℝ) (e : Y → ℝ) : ℝ :=
  ⨅ κ : FiniteMix Θ, indexPos P Q m e κ

/-- `indexPos` is always nonnegative when `e ≥ 0` and `m > 0`. -/
lemma indexPos_nonneg {Y Θ : Type*} [MeasurableSpace Y]
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    {m : Θ → ℝ} (hm : ∀ θ, 0 < m θ) {e : Y → ℝ} (he : ∀ y, 0 ≤ e y)
    (κ : FiniteMix Θ) : 0 ≤ indexPos P Q m e κ :=
  div_nonneg (integral_nonneg he) (mκ_pos hm κ).le

/-- `shapeIndex` is always nonnegative when `e ≥ 0` and `m > 0`. -/
lemma shapeIndex_nonneg {Y Θ : Type*} [MeasurableSpace Y]
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    {m : Θ → ℝ} (hm : ∀ θ, 0 < m θ) {e : Y → ℝ} (he : ∀ y, 0 ≤ e y) :
    0 ≤ shapeIndex P Q m e :=
  Real.iInf_nonneg (indexPos_nonneg P Q hm he)

/-- `shapeIndex` is bounded above by any `indexPos`. -/
lemma shapeIndex_le {Y Θ : Type*} [MeasurableSpace Y]
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    {m : Θ → ℝ} (hm : ∀ θ, 0 < m θ) {e : Y → ℝ} (he : ∀ y, 0 ≤ e y)
    (κ : FiniteMix Θ) : shapeIndex P Q m e ≤ indexPos P Q m e κ :=
  ciInf_le ⟨0, by rintro _ ⟨κ', rfl⟩; exact indexPos_nonneg P Q hm he κ'⟩ κ

/-- Helper: for any finite signed measure `ν = μ₁ - μ₂`, `ν⁺ ≤ μ₁`. -/
lemma posPart_le_of_eq_sub {Y : Type*} [MeasurableSpace Y]
    {μ₁ μ₂ : Measure Y} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.posPart ≤ μ₁ := by
  let ν : SignedMeasure Y := μ₁.toSignedMeasure - μ₂.toSignedMeasure
  let posM : Measure Y := ν.toJordanDecomposition.posPart
  let negM : Measure Y := ν.toJordanDecomposition.negPart
  obtain ⟨S, hS, hposS, hnegSc⟩ := ν.toJordanDecomposition.mutuallySingular
  refine Measure.le_iff.2 fun E hE => ?_
  have hsplit : posM E = posM (E ∩ Sᶜ) := by
    have hadd : posM (E ∩ Sᶜ) + posM (E \ Sᶜ) = posM E := measure_inter_add_diff E hS.compl
    have hdiff : posM (E \ Sᶜ) = 0 :=
      measure_mono_null (fun x (hx : x ∈ E \ Sᶜ) => not_not.1 hx.2) hposS
    rw [← hadd, hdiff, add_zero]
  rw [hsplit]
  have hE' : MeasurableSet (E ∩ Sᶜ) := hE.inter hS.compl
  have hval : posM.real (E ∩ Sᶜ) - negM.real (E ∩ Sᶜ) = μ₁.real (E ∩ Sᶜ) - μ₂.real (E ∩ Sᶜ) := by
    have h := congrArg (fun m : SignedMeasure Y => m (E ∩ Sᶜ))
      ν.toSignedMeasure_toJordanDecomposition
    change (posM.toSignedMeasure - negM.toSignedMeasure) (E ∩ Sᶜ) =
      (μ₁.toSignedMeasure - μ₂.toSignedMeasure) (E ∩ Sᶜ) at h
    rw [sub_apply, sub_apply, Measure.toSignedMeasure_apply_measurable hE',
      Measure.toSignedMeasure_apply_measurable hE',
      Measure.toSignedMeasure_apply_measurable hE',
      Measure.toSignedMeasure_apply_measurable hE'] at h
    exact h
  have hneg0 : negM.real (E ∩ Sᶜ) = 0 := by
    rw [Measure.real, measure_mono_null (inter_subset_right : E ∩ Sᶜ ⊆ Sᶜ) hnegSc]; simp
  have hle_real : posM.real (E ∩ Sᶜ) ≤ μ₁.real (E ∩ Sᶜ) := by
    have h2nn : 0 ≤ μ₂.real (E ∩ Sᶜ) := measureReal_nonneg
    linarith
  have h1 : posM (E ∩ Sᶜ) ≤ μ₁ (E ∩ Sᶜ) := by
    rwa [← ENNReal.toReal_le_toReal (measure_ne_top posM _) (measure_ne_top μ₁ _)]
  exact h1.trans (measure_mono inter_subset_left)

/-- Helper: for any finite signed measure `ν = μ₁ - μ₂`, `ν⁻ ≤ μ₂`. -/
lemma negPart_le_of_eq_sub {Y : Type*} [MeasurableSpace Y]
    {μ₁ μ₂ : Measure Y} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.negPart ≤ μ₂ := by
  let ν : SignedMeasure Y := μ₁.toSignedMeasure - μ₂.toSignedMeasure
  let posM : Measure Y := ν.toJordanDecomposition.posPart
  let negM : Measure Y := ν.toJordanDecomposition.negPart
  obtain ⟨S, hS, hposS, hnegSc⟩ := ν.toJordanDecomposition.mutuallySingular
  refine Measure.le_iff.2 fun E hE => ?_
  have hsplit : negM E = negM (E ∩ S) := by
    have hadd : negM (E ∩ S) + negM (E \ S) = negM E := measure_inter_add_diff E hS
    have hdiff : negM (E \ S) = 0 :=
      measure_mono_null (fun x (hx : x ∈ E \ S) => hx.2) hnegSc
    rw [← hadd, hdiff, add_zero]
  rw [hsplit]
  have hE' : MeasurableSet (E ∩ S) := hE.inter hS
  have hval : posM.real (E ∩ S) - negM.real (E ∩ S) = μ₁.real (E ∩ S) - μ₂.real (E ∩ S) := by
    have h := congrArg (fun m : SignedMeasure Y => m (E ∩ S))
      ν.toSignedMeasure_toJordanDecomposition
    change (posM.toSignedMeasure - negM.toSignedMeasure) (E ∩ S) =
      (μ₁.toSignedMeasure - μ₂.toSignedMeasure) (E ∩ S) at h
    rw [sub_apply, sub_apply, Measure.toSignedMeasure_apply_measurable hE',
      Measure.toSignedMeasure_apply_measurable hE',
      Measure.toSignedMeasure_apply_measurable hE',
      Measure.toSignedMeasure_apply_measurable hE'] at h
    exact h
  have hpos0 : posM.real (E ∩ S) = 0 := by
    rw [Measure.real, measure_mono_null (inter_subset_right : E ∩ S ⊆ S) hposS]; simp
  have hle_real : negM.real (E ∩ S) ≤ μ₂.real (E ∩ S) := by
    have h1nn : 0 ≤ μ₁.real (E ∩ S) := measureReal_nonneg
    linarith
  have h1 : negM (E ∩ S) ≤ μ₂ (E ∩ S) := by
    rwa [← ENNReal.toReal_le_toReal (measure_ne_top negM _) (measure_ne_top μ₂ _)]
  exact h1.trans (measure_mono inter_subset_left)

/-- For a signed measure `ν = ν₁ + ν₂` and nonneg `e` integrable w.r.t. `ν₁⁺` and `ν₂⁺`,
`∫ e d(ν₁ + ν₂)⁺ ≤ ∫ e dν₁⁺ + ∫ e dν₂⁺`. -/
lemma integral_posPart_add_le {Y : Type*} [MeasurableSpace Y]
    (ν₁ ν₂ : SignedMeasure Y) {e : Y → ℝ} (he_nn : ∀ y, 0 ≤ e y)
    (h1 : Integrable e ν₁.toJordanDecomposition.posPart)
    (h2 : Integrable e ν₂.toJordanDecomposition.posPart) :
    ∫ y, e y ∂(ν₁ + ν₂).toJordanDecomposition.posPart ≤
      ∫ y, e y ∂ν₁.toJordanDecomposition.posPart +
        ∫ y, e y ∂ν₂.toJordanDecomposition.posPart := by
  have heq : ν₁ + ν₂ =
      (ν₁.toJordanDecomposition.posPart + ν₂.toJordanDecomposition.posPart).toSignedMeasure -
      (ν₁.toJordanDecomposition.negPart + ν₂.toJordanDecomposition.negPart).toSignedMeasure := by
    ext E hE
    have e1 := congrArg (fun m : SignedMeasure Y => m E) ν₁.toSignedMeasure_toJordanDecomposition
    have e2 := congrArg (fun m : SignedMeasure Y => m E) ν₂.toSignedMeasure_toJordanDecomposition
    change (ν₁.toJordanDecomposition.posPart.toSignedMeasure -
      ν₁.toJordanDecomposition.negPart.toSignedMeasure) E = ν₁ E at e1
    change (ν₂.toJordanDecomposition.posPart.toSignedMeasure -
      ν₂.toJordanDecomposition.negPart.toSignedMeasure) E = ν₂ E at e2
    rw [add_apply, sub_apply,
      Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE,
      Measure.real, Measure.real, Measure.add_apply, Measure.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE, Measure.real, Measure.real] at e1 e2
    linarith
  have hle : (ν₁ + ν₂).toJordanDecomposition.posPart ≤
      ν₁.toJordanDecomposition.posPart + ν₂.toJordanDecomposition.posPart := by
    rw [heq]; exact posPart_le_of_eq_sub
  rw [← integral_add_measure h1 h2]
  exact integral_mono_measure hle (Eventually.of_forall he_nn) (h1.add_measure h2)

/-- For a signed measure `ν` and `c ≥ 0`, `(c • ν)⁺ ≤ c • ν⁺`. -/
lemma posPart_smul_le {Y : Type*} [MeasurableSpace Y]
    {c : ℝ} (hc : 0 ≤ c) (ν : SignedMeasure Y) :
    (c • ν).toJordanDecomposition.posPart ≤
      ENNReal.ofReal c • ν.toJordanDecomposition.posPart := by
  haveI : IsFiniteMeasure (ENNReal.ofReal c • ν.toJordanDecomposition.posPart) :=
    measure_smul_isFinite c _
  haveI : IsFiniteMeasure (ENNReal.ofReal c • ν.toJordanDecomposition.negPart) :=
    measure_smul_isFinite c _
  have heq : c • ν =
      (ENNReal.ofReal c • ν.toJordanDecomposition.posPart).toSignedMeasure -
      (ENNReal.ofReal c • ν.toJordanDecomposition.negPart).toSignedMeasure := by
    ext E hE
    have e1 := congrArg (fun m : SignedMeasure Y => m E) ν.toSignedMeasure_toJordanDecomposition
    change (ν.toJordanDecomposition.posPart.toSignedMeasure -
      ν.toJordanDecomposition.negPart.toSignedMeasure) E = ν E at e1
    rw [smul_apply, smul_eq_mul, sub_apply,
      Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE,
      Measure.real, Measure.real, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE, Measure.real, Measure.real] at e1
    rw [← e1]; ring
  rw [heq]; exact posPart_le_of_eq_sub

/-- Rewrite `Dκ` as `A.toSignedMeasure - B.toSignedMeasure` for finite measures `A, B`. -/
lemma Dκ_eq_sub {Y Θ : Type*} [MeasurableSpace Y]
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    (κ : FiniteMix Θ) :
    let A : Measure Y := ∑ θ ∈ κ.supp, ENNReal.ofReal (κ.w θ) • P θ
    let B : Measure Y := ∑ θ ∈ κ.supp, ENNReal.ofReal (κ.w θ) • Q θ
    IsFiniteMeasure A ∧ IsFiniteMeasure B ∧
      ∀ (_hA : IsFiniteMeasure A) (_hB : IsFiniteMeasure B),
        Dκ P Q κ = A.toSignedMeasure - B.toSignedMeasure := by
  intro A B
  have hAf : IsFiniteMeasure A :=
    measure_finset_sum_isFinite κ.supp _ (fun θ _ => measure_smul_isFinite (κ.w θ) (P θ))
  have hBf : IsFiniteMeasure B :=
    measure_finset_sum_isFinite κ.supp _ (fun θ _ => measure_smul_isFinite (κ.w θ) (Q θ))
  refine ⟨hAf, hBf, fun _ _ => ?_⟩
  ext E hE
  simp only [Dκ, A, B, signedMeasure_finset_sum_apply, smul_apply, sub_apply,
    Measure.toSignedMeasure_apply_measurable hE, smul_eq_mul, measure_finset_sum_apply]
  rw [Finset.sum_congr rfl (fun θ _ => mul_sub (κ.w θ) ((P θ).real E) ((Q θ).real E)),
    Finset.sum_sub_distrib]
  have hP_sum : ENNReal.toReal (∑ θ ∈ κ.supp, (ENNReal.ofReal (κ.w θ) • P θ) E) =
      ∑ θ ∈ κ.supp, κ.w θ * (P θ).real E := by
    rw [ENNReal.toReal_sum (fun θ _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun θ hθ => ?_
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (κ.nonneg θ hθ), Measure.real]
  have hQ_sum : ENNReal.toReal (∑ θ ∈ κ.supp, (ENNReal.ofReal (κ.w θ) • Q θ) E) =
      ∑ θ ∈ κ.supp, κ.w θ * (Q θ).real E := by
    rw [ENNReal.toReal_sum (fun θ _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun θ hθ => ?_
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (κ.nonneg θ hθ), Measure.real]
  simp only [Measure.real] at hP_sum hQ_sum ⊢
  rw [measure_finset_sum_apply, measure_finset_sum_apply, hP_sum, hQ_sum]

/-- Averaged locking inequality for a single finite-support probability `κ`. -/
lemma lem_lock_see_a_mix {Y Θ : Type*} [MeasurableSpace Y]
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    {m : Θ → ℝ} (hm : ∀ θ, 0 < m θ) {e : Y → ℝ} (he_nn : ∀ y, 0 ≤ e y)
    (heP : ∀ θ, Integrable e (P θ)) (heQ : ∀ θ, Integrable e (Q θ))
    {g τ : ℝ} (hτ : 0 ≤ τ) {T : Y → ℝ}
    (hcharge : chargeUnder e τ T) (hlock : locks P Q m g T)
    (κ : FiniteMix Θ) :
    g ≤ τ * indexPos P Q m e κ := by
  let A : Measure Y := ∑ θ ∈ κ.supp, ENNReal.ofReal (κ.w θ) • P θ
  let B : Measure Y := ∑ θ ∈ κ.supp, ENNReal.ofReal (κ.w θ) • Q θ
  obtain ⟨hAf, hBf, hDκ_eq_fn⟩ := Dκ_eq_sub P Q κ
  haveI : IsFiniteMeasure A := hAf
  haveI : IsFiniteMeasure B := hBf
  have hDκ_eq : Dκ P Q κ = A.toSignedMeasure - B.toSignedMeasure := hDκ_eq_fn hAf hBf
  let posM : Measure Y := (Dκ P Q κ).toJordanDecomposition.posPart
  let negM : Measure Y := (Dκ P Q κ).toJordanDecomposition.negPart
  have hpos_le_A : posM ≤ A := by dsimp [posM]; rw [hDκ_eq]; exact posPart_le_of_eq_sub
  have hneg_le_B : negM ≤ B := by dsimp [negM]; rw [hDκ_eq]; exact negPart_le_of_eq_sub
  have hmeas_eq : A + negM = B + posM := by
    refine Measure.ext fun E hE => ?_
    have hval := congrArg (fun ν : SignedMeasure Y => ν E)
      (Dκ P Q κ).toSignedMeasure_toJordanDecomposition
    change (posM.toSignedMeasure - negM.toSignedMeasure) E = (Dκ P Q κ) E at hval
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE, Measure.real, Measure.real] at hval
    have hval2 := congrArg (fun ν : SignedMeasure Y => ν E) hDκ_eq
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE, Measure.real, Measure.real] at hval2
    rw [hval2] at hval
    simp only [Measure.add_apply]
    rw [← ENNReal.toReal_eq_toReal_iff'
      (ENNReal.add_ne_top.2 ⟨measure_ne_top A E, measure_ne_top negM E⟩)
      (ENNReal.add_ne_top.2 ⟨measure_ne_top B E, measure_ne_top posM E⟩),
      ENNReal.toReal_add (measure_ne_top A E) (measure_ne_top negM E),
      ENNReal.toReal_add (measure_ne_top B E) (measure_ne_top posM E)]
    linarith
  have hT_int_P : ∀ θ, Integrable T (P θ) := fun θ =>
    ((heP θ).const_mul τ).mono' hcharge.1.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hcharge.2 y).1]; exact (hcharge.2 y).2)
  have hT_int_Q : ∀ θ, Integrable T (Q θ) := fun θ =>
    ((heQ θ).const_mul τ).mono' hcharge.1.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hcharge.2 y).1]; exact (hcharge.2 y).2)
  have hA_int_e : Integrable e A :=
    integrable_finset_sum_measure.2 fun θ _ => (heP θ).smul_measure ENNReal.ofReal_ne_top
  have hA_int_T : Integrable T A :=
    integrable_finset_sum_measure.2 fun θ _ => (hT_int_P θ).smul_measure ENNReal.ofReal_ne_top
  have hB_int_T : Integrable T B :=
    integrable_finset_sum_measure.2 fun θ _ => (hT_int_Q θ).smul_measure ENNReal.ofReal_ne_top
  have he_int_pos : Integrable e posM := hA_int_e.mono_measure hpos_le_A
  have hT_int_pos : Integrable T posM := hA_int_T.mono_measure hpos_le_A
  have hT_int_neg : Integrable T negM := hB_int_T.mono_measure hneg_le_B
  have hA_eval : ∫ y, T y ∂A = ∑ θ ∈ κ.supp, κ.w θ * ∫ y, T y ∂(P θ) := by
    rw [integral_finset_sum_measure (fun θ _ => (hT_int_P θ).smul_measure ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun θ hθ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (κ.nonneg θ hθ), smul_eq_mul]
  have hB_eval : ∫ y, T y ∂B = ∑ θ ∈ κ.supp, κ.w θ * ∫ y, T y ∂(Q θ) := by
    rw [integral_finset_sum_measure (fun θ _ => (hT_int_Q θ).smul_measure ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun θ hθ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (κ.nonneg θ hθ), smul_eq_mul]
  have h1 : g * mκ m κ ≤ ∫ y, T y ∂A - ∫ y, T y ∂B := by
    rw [mκ, Finset.mul_sum, hA_eval, hB_eval, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun θ hθ => ?_
    rw [← mul_sub, ← mul_assoc, mul_comm g (κ.w θ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlock θ) (κ.nonneg θ hθ)
  have h2 : ∫ y, T y ∂A - ∫ y, T y ∂B ≤ ∫ y, T y ∂posM := by
    have hint_eq : ∫ y, T y ∂A + ∫ y, T y ∂negM = ∫ y, T y ∂B + ∫ y, T y ∂posM := by
      rw [← integral_add_measure hA_int_T hT_int_neg, hmeas_eq,
        integral_add_measure hB_int_T hT_int_pos]
    have hnn : 0 ≤ ∫ y, T y ∂negM := integral_nonneg fun y => (hcharge.2 y).1
    linarith
  have h3 : ∫ y, T y ∂posM ≤ τ * ∫ y, e y ∂posM := by
    rw [← integral_const_mul]
    exact integral_mono hT_int_pos (he_int_pos.const_mul τ) (fun y => (hcharge.2 y).2)
  rw [indexPos, ← mul_div_assoc]
  exact (le_div_iff₀ (mκ_pos hm κ)).2 (h1.trans (h2.trans h3))

/-- **`S-lem:lock_see(a)`**: If a charge under cap `τ e` locks `Θ`, then `g ≤ τ * ι_e(Θ)`. -/
theorem lem_lock_see_a {Y Θ : Type*} [MeasurableSpace Y] [Nonempty Θ]
    (P Q : Θ → Measure Y) [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    {m : Θ → ℝ} (hm : ∀ θ, 0 < m θ) {e : Y → ℝ} (he_nn : ∀ y, 0 ≤ e y)
    (heP : ∀ θ, Integrable e (P θ)) (heQ : ∀ θ, Integrable e (Q θ))
    {g τ : ℝ} (hτ : 0 ≤ τ) {T : Y → ℝ}
    (hcharge : chargeUnder e τ T) (hlock : locks P Q m g T) :
    g ≤ τ * shapeIndex P Q m e := by
  haveI : Nonempty (FiniteMix Θ) := ⟨FiniteMix.point (Classical.arbitrary Θ)⟩
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · obtain ⟨θ₀⟩ := ‹Nonempty Θ›
    simpa using lem_lock_see_a_mix P Q hm he_nn heP heQ le_rfl hcharge hlock (FiniteMix.point θ₀)
  · rw [← div_le_iff₀' hτ_pos]
    exact le_ciInf fun κ => (div_le_iff₀' hτ_pos).2
      (lem_lock_see_a_mix P Q hm he_nn heP heQ hτ hcharge hlock κ)

/-! ## Section 2: Net flow setup (`S-prop:shape_index`) -/

/-- Shifted law `P_x = μ(· - x)`, i.e. law of `u₀ + x`. -/
noncomputable def netP (μ : Measure ℝ) (x : ℝ) : Measure ℝ :=
  μ.map (fun u : ℝ => u + x)

/-- Baseline law `Q_x = μ`. -/
def netQ (μ : Measure ℝ) (_x : ℝ) : Measure ℝ := μ

instance netP_isFinite (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    IsFiniteMeasure (netP μ x) :=
  inferInstanceAs (IsFiniteMeasure (μ.map _))

instance netQ_isFinite (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    IsFiniteMeasure (netQ μ x) :=
  ‹IsFiniteMeasure μ›

/-- Expected trade size `m(x) = |x|` on `𝒳`. -/
def netM {𝒳 : Set ℝ} (x : 𝒳) : ℝ := |x.1|

/-- The shape index `ι(𝒳)` for net flow `n = u₀ + x` with envelope `e(n) = |n|`. -/
noncomputable def netIndex (μ : Measure ℝ) [IsFiniteMeasure μ] (𝒳 : Set ℝ) : ℝ :=
  haveI : ∀ x : 𝒳, IsFiniteMeasure (netP μ x.1) := fun _ => inferInstanceAs (IsFiniteMeasure (μ.map _))
  shapeIndex (fun x : 𝒳 => netP μ x.1) (fun x : 𝒳 => netQ μ x.1) netM (fun n => |n|)

/-- A charge `T` locks `𝒳` on net flow with law `μ` at rate bound `g`. -/
def netLocks (μ : Measure ℝ) (𝒳 : Set ℝ) (g : ℝ) (T : ℝ → ℝ) : Prop :=
  locks (fun x : 𝒳 => netP μ x.1) (fun x : 𝒳 => netQ μ x.1) netM g T

/-- The atom probability `p = P(u₀ = 0)`. -/
noncomputable def netAtom (μ : Measure ℝ) : ℝ := μ.real {0}

lemma netM_pos {𝒳 : Set ℝ} (h0 : (0 : ℝ) ∉ 𝒳) (x : 𝒳) : 0 < netM x :=
  abs_pos.2 (fun h => h0 (h ▸ x.2))

lemma net_abs_int_P {μ : Measure ℝ} [IsFiniteMeasure μ]
    (habs : Integrable (fun u : ℝ => |u|) μ) (x : ℝ) :
    Integrable (fun n : ℝ => |n|) (netP μ x) := by
  dsimp [netP]
  refine (integrable_map_measure (by fun_prop) (by fun_prop)).2 ?_
  refine (habs.add (integrable_const |x|)).mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_abs]
  exact abs_add_le u x

lemma net_integral_P {μ : Measure ℝ} {T : ℝ → ℝ} (hT : Measurable T) (x : ℝ) :
    ∫ n, T n ∂(netP μ x) = ∫ u, T (u + x) ∂μ := by
  dsimp [netP]
  exact integral_map (by fun_prop) hT.aestronglyMeasurable

/-! ## Section 3: Part (i) — The atom is a lower bound -/

/-- Pointwise inequality: `|u + x| - |u| ≥ x * sign(u) + |x| * 1_{u = 0}`. -/
lemma abs_sub_abs_ge (u x : ℝ) :
    x * (if 0 < u then (1 : ℝ) else if u < 0 then -1 else 0) +
      |x| * (if u = 0 then (1 : ℝ) else 0) ≤ |u + x| - |u| := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · simp only [not_lt.2 hu.le, ↓reduceIte, hu, hu.ne, mul_one, mul_zero, add_zero, mul_neg]
    rw [abs_of_neg hu]
    linarith [neg_abs_le (u + x)]
  · simp
  · simp only [hu, ↓reduceIte, hu.ne', mul_one, mul_zero, add_zero]
    rw [abs_of_pos hu]
    linarith [le_abs_self (u + x)]

/-- Expectation bound: under `P(u₀ > 0) = P(u₀ < 0)`, `p * |x| ≤ E|u₀+x| - E|u₀|`. -/
theorem prop_shape_index_i_expect {μ : Measure ℝ} [IsFiniteMeasure μ]
    (habs : Integrable (fun u : ℝ => |u|) μ)
    (hsym : μ.real (Ioi 0) = μ.real (Iio 0)) (x : ℝ) :
    netAtom μ * |x| ≤ ∫ u, |u + x| ∂μ - ∫ u, |u| ∂μ := by
  have hint_pos : Integrable (fun u : ℝ => |u + x|) μ := by
    refine (habs.add (integrable_const |x|)).mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_abs]; exact abs_add_le u x
  have hint_sgn : Integrable (fun u : ℝ =>
      x * (if 0 < u then (1 : ℝ) else if u < 0 then -1 else 0)) μ := by
    refine Integrable.of_bound ?_ |x| (Eventually.of_forall fun u => ?_)
    · exact (measurable_const.mul (Measurable.ite measurableSet_Ioi measurable_const
        (Measurable.ite measurableSet_Iio measurable_const measurable_const))).aestronglyMeasurable
    · split_ifs <;> simp
  have hint_ind : Integrable (fun u : ℝ => |x| * (if u = 0 then (1 : ℝ) else 0)) μ := by
    refine Integrable.of_bound ?_ |x| (Eventually.of_forall fun u => ?_)
    · exact (measurable_const.mul
        (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)).aestronglyMeasurable
    · split_ifs <;> simp
  have hle : ∫ u, (x * (if 0 < u then (1 : ℝ) else if u < 0 then -1 else 0) +
      |x| * (if u = 0 then (1 : ℝ) else 0)) ∂μ ≤ ∫ u, (|u + x| - |u|) ∂μ :=
    integral_mono (hint_sgn.add hint_ind) (hint_pos.sub habs) (fun u => abs_sub_abs_ge u x)
  rw [integral_add hint_sgn hint_ind, integral_sub hint_pos habs] at hle
  have hsgn0 : ∫ u, x * (if 0 < u then (1 : ℝ) else if u < 0 then -1 else 0) ∂μ = 0 := by
    rw [integral_const_mul]
    have hfn : (fun u : ℝ => if 0 < u then (1 : ℝ) else if u < 0 then -1 else 0) =
        fun u => (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) u -
          (Iio (0 : ℝ)).indicator (fun _ => (1 : ℝ)) u := by
      ext u
      rcases lt_trichotomy u 0 with hu | rfl | hu
      · simp [Set.indicator, hu, not_lt.2 hu.le]
      · simp [Set.indicator]
      · simp [Set.indicator, hu, not_lt.2 hu.le]
    rw [hfn, integral_sub ((integrable_const 1).indicator measurableSet_Ioi)
        ((integrable_const 1).indicator measurableSet_Iio),
      integral_indicator_const _ measurableSet_Ioi,
      integral_indicator_const _ measurableSet_Iio]
    simp [hsym]
  have hind_eq : ∫ u, |x| * (if u = 0 then (1 : ℝ) else 0) ∂μ = netAtom μ * |x| := by
    rw [integral_const_mul]
    have hfn : (fun u : ℝ => if u = 0 then (1 : ℝ) else 0) =
        ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) := by
      ext u; simp [Set.indicator]
    rw [hfn, integral_indicator_const _ (measurableSet_singleton 0)]
    simp [netAtom, mul_comm]
  linarith

/-- If `p > 0` and `P(u₀ > 0) = P(u₀ < 0)`, then the proportional fee `(g / p) |n|` locks `𝒳`. -/
theorem prop_shape_index_i_locks {μ : Measure ℝ} [IsFiniteMeasure μ]
    (habs : Integrable (fun u : ℝ => |u|) μ)
    (hsym : μ.real (Ioi 0) = μ.real (Iio 0))
    (hp : 0 < netAtom μ) {g : ℝ} (hg : 0 ≤ g) (𝒳 : Set ℝ) :
    chargeUnder (fun n => |n|) (g / netAtom μ) (fun n => (g / netAtom μ) * |n|) ∧
      netLocks μ 𝒳 g (fun n => (g / netAtom μ) * |n|) := by
  have hrate : 0 ≤ g / netAtom μ := div_nonneg hg hp.le
  refine ⟨⟨by fun_prop, fun n => ⟨mul_nonneg hrate (abs_nonneg n), le_rfl⟩⟩, fun x => ?_⟩
  rw [net_integral_P (by fun_prop), integral_const_mul]
  change g * |x.1| ≤ (g / netAtom μ) * ∫ u, |u + x.1| ∂μ - ∫ u, (g / netAtom μ) * |u| ∂μ
  rw [integral_const_mul, ← mul_sub]
  have h := prop_shape_index_i_expect habs hsym x.1
  calc g * |x.1| = (g / netAtom μ) * (netAtom μ * |x.1|) := by field_simp
    _ ≤ (g / netAtom μ) * (∫ u, |u + x.1| ∂μ - ∫ u, |u| ∂μ) :=
        mul_le_mul_of_nonneg_left h hrate

/-- **`S-prop:shape_index(i)`**: For every nonempty `𝒳` not containing `0`, `p ≤ ι(𝒳)`. -/
theorem prop_shape_index_i {μ : Measure ℝ} [IsFiniteMeasure μ]
    (habs : Integrable (fun u : ℝ => |u|) μ)
    (hsym : μ.real (Ioi 0) = μ.real (Iio 0))
    {𝒳 : Set ℝ} (h𝒳 : 𝒳.Nonempty) (h0 : (0 : ℝ) ∉ 𝒳) :
    netAtom μ ≤ netIndex μ 𝒳 := by
  haveI : Nonempty 𝒳 := h𝒳.to_subtype
  haveI : ∀ x : 𝒳, IsFiniteMeasure (netP μ x.1) := fun _ => inferInstanceAs (IsFiniteMeasure (μ.map _))
  rcases measureReal_nonneg (μ := μ) (s := {0}) |>.eq_or_lt with hp0 | hp
  · have hp0' : netAtom μ = 0 := hp0.symm
    rw [hp0']
    exact shapeIndex_nonneg _ _ (netM_pos h0) (fun n => abs_nonneg n)
  · obtain ⟨hc, hl⟩ := prop_shape_index_i_locks habs hsym hp hp.le 𝒳
    have h := lem_lock_see_a (fun x : 𝒳 => netP μ x.1) (fun x : 𝒳 => netQ μ x.1)
      (netM_pos h0) (fun n => abs_nonneg n) (fun x => net_abs_int_P habs x.1) (fun _ => habs)
      (by positivity : (0 : ℝ) ≤ netAtom μ / netAtom μ) hc hl
    have hd : netAtom μ / netAtom μ = 1 := div_self hp.ne'
    rw [hd, one_mul] at h
    exact h

/-! ## Section 4: Part (ii) — An atom plus smooth flow: no shape gains -/

/-- The law `p δ₀ + (1 - p) f(y) dy`. -/
noncomputable def atomPlusSmooth (p : ℝ) (f : ℝ → ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 0 +
    ENNReal.ofReal (1 - p) • volume.withDensity (fun y => ENNReal.ofReal (f y))

/-- Fundamental theorem of calculus representation for the symmetric second difference of an
absolutely continuous density `f` with derivative `f'`. -/
lemma ac_second_diff_eq {f f' : ℝ → ℝ}
    (hf' : Integrable f')
    (hac : ∀ a b, f b - f a = ∫ t in a..b, f' t)
    (y x : ℝ) :
    f (y + x) + f (y - x) - 2 * f y =
      x * ∫ r in (0 : ℝ)..1, (f' (y + r * x) - f' (y - r * x)) := by
  have h1 : f (y + x) - f y = ∫ t in y..(y + x), f' t := hac y (y + x)
  have h2 : f y - f (y - x) = ∫ t in (y - x)..y, f' t := hac (y - x) y
  have hsub : f (y + x) + f (y - x) - 2 * f y =
      (∫ t in y..(y + x), f' t) - (∫ t in (y - x)..y, f' t) := by linarith
  rw [hsub]
  by_cases hx : x = 0
  · simp [hx]
  have heq1 : ∫ t in y..(y + x), f' t = x * ∫ r in (0 : ℝ)..1, f' (y + r * x) := by
    have hc := intervalIntegral.integral_comp_mul_right (fun t => f' (y + t)) hx (a := (0 : ℝ)) (b := 1)
    simp only [zero_mul, one_mul, smul_eq_mul] at hc
    have hshift : ∫ t in y..(y + x), f' t = ∫ t in (0 : ℝ)..x, f' (y + t) := by
      simpa [add_zero] using (intervalIntegral.integral_comp_add_left f' y (a := (0 : ℝ)) (b := x)).symm
    rw [hshift]
    have hmul : x * (x⁻¹ * ∫ t in (0 : ℝ)..x, f' (y + t)) = ∫ t in (0 : ℝ)..x, f' (y + t) := by
      field_simp
    rw [← hmul, ← hc]
  have heq2 : ∫ t in (y - x)..y, f' t = x * ∫ r in (0 : ℝ)..1, f' (y - r * x) := by
    have hrev : ∫ t in (y - x)..y, f' t = -∫ t in y..(y - x), f' t :=
      intervalIntegral.integral_symm y (y - x)
    have hshift : ∫ t in y..(y - x), f' t = ∫ t in (0 : ℝ)..(-x), f' (y + t) := by
      simpa [sub_eq_add_neg] using
        (intervalIntegral.integral_comp_add_left f' y (a := (0 : ℝ)) (b := -x)).symm
    have hneg : -∫ t in (0 : ℝ)..(-x), f' (y + t) =
        x * ∫ r in (0 : ℝ)..1, f' (y - r * x) := by
      have hc := intervalIntegral.integral_comp_mul_right (fun t => f' (y + t))
        (neg_ne_zero.2 hx) (a := (0 : ℝ)) (b := 1)
      simp only [zero_mul, one_mul, smul_eq_mul] at hc
      have hmul : (-x) * ((-x)⁻¹ * ∫ t in (0 : ℝ)..(-x), f' (y + t)) =
          ∫ t in (0 : ℝ)..(-x), f' (y + t) := by field_simp
      have : -∫ t in (0 : ℝ)..(-x), f' (y + t) = x * ((-x)⁻¹ * ∫ t in (0 : ℝ)..(-x), f' (y + t)) := by
        field_simp
      rw [this, ← hc]
      simp [sub_eq_add_neg]
    rw [hrev, hshift, hneg]
  rw [heq1, heq2, ← mul_sub]
  congr 1
  have hi1 : IntervalIntegrable (fun r : ℝ => f' (y + r * x)) volume 0 1 :=
    ((hf'.comp_add_left y).comp_mul_right' hx).intervalIntegrable
  have hi2 : IntervalIntegrable (fun r : ℝ => f' (y - r * x)) volume 0 1 := by
    have : Integrable (fun r : ℝ => f' (y + r * (-x))) volume :=
      (hf'.comp_add_left y).comp_mul_right' (neg_ne_zero.2 hx)
    simpa [sub_eq_add_neg] using this.intervalIntegrable
  exact (intervalIntegral.integral_sub hi1 hi2).symm

/-- Key `L¹((1+|y|)dy)` continuity estimate for the symmetric second difference of an AC density:
`(∫ |y| |f(y-x) + f(y+x) - 2 f(y)| dy) / x → 0` as `x → 0⁺`. -/
lemma weighted_second_diff_tendsto {f f' : ℝ → ℝ}
    (hf'_meas : Measurable f')
    (hwf' : Integrable (fun y : ℝ => (1 + |y|) * f' y))
    (hac : ∀ a b, f b - f a = ∫ t in a..b, f' t) :
    Tendsto (fun x : ℝ => (∫ y : ℝ, |y| * |f (y - x) + f (y + x) - 2 * f y|) / x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hf'_int : Integrable f' := by
    refine hwf'.norm.mono' hf'_meas.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + |y|)]
    nlinarith [abs_nonneg (f' y), abs_nonneg y, mul_nonneg (abs_nonneg y) (abs_nonneg (f' y))]
  let g : ℝ → ℝ := fun y => (1 + |y|) * f' y
  have hg_int : Integrable g := hwf'
  have hpoint : ∀ (x r y : ℝ), 0 < x → r ∈ Ioc (0 : ℝ) 1 →
      |y| * |f' (y + r * x) - f' (y - r * x)| ≤
        |g (y + r * x) - g (y - r * x)| +
          (|(y + r * x) - (y - r * x)| * |f' (y - r * x)|) +
          x * |f' (y + r * x) - f' (y - r * x)| := by
    intro x r y hx hr
    have hrx : 0 ≤ r * x := mul_nonneg hr.1.le hx.le
    have hrx_le : r * x ≤ x := by nlinarith [hr.2]
    have htri : |y| ≤ |y + r * x| + x := by
      calc |y| = |(y + r * x) - r * x| := by ring_nf
        _ ≤ |y + r * x| + |r * x| := abs_sub _ _
        _ = |y + r * x| + r * x := by rw [abs_of_nonneg hrx]
        _ ≤ |y + r * x| + x := by linarith
    have hdiff_id : (1 + |y + r * x|) * (f' (y + r * x) - f' (y - r * x)) =
        (g (y + r * x) - g (y - r * x)) +
          (|y - r * x| - |y + r * x|) * f' (y - r * x) := by
      dsimp only [g]; ring
    have hdiff_le : (1 + |y + r * x|) * |f' (y + r * x) - f' (y - r * x)| ≤
        |g (y + r * x) - g (y - r * x)| +
          |(y + r * x) - (y - r * x)| * |f' (y - r * x)| := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ 1 + |y + r * x|), ← abs_mul, hdiff_id]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_sub_comm |y - r * x| |y + r * x|]
      exact mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) (abs_nonneg _)
    calc |y| * |f' (y + r * x) - f' (y - r * x)|
        ≤ ((1 + |y + r * x|) + x) * |f' (y + r * x) - f' (y - r * x)| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = (1 + |y + r * x|) * |f' (y + r * x) - f' (y - r * x)| +
            x * |f' (y + r * x) - f' (y - r * x)| := by ring
      _ ≤ _ := add_le_add hdiff_le le_rfl
  have htr_g : Tendsto (fun s : ℝ => ∫ y : ℝ, |g (y - s) - g y|) (𝓝 0) (𝓝 0) :=
    V77BorelFee.translate_L1 hg_int
  have htr_g2 : Tendsto (fun s : ℝ => ∫ y : ℝ, |g (y + s) - g (y - s)|) (𝓝 0) (𝓝 0) := by
    have hlim : Tendsto (fun s : ℝ => -2 * s) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => -2 * s) := continuous_const.mul continuous_id
      simpa using hc.tendsto 0
    have hcomp : Tendsto (fun s : ℝ => ∫ y : ℝ, |g (y - (-2 * s)) - g y|) (𝓝 0) (𝓝 0) :=
      htr_g.comp hlim
    refine hcomp.congr fun s => ?_
    have := integral_sub_right_eq_self (μ := volume) (fun y : ℝ => |g (y - (-2 * s)) - g y|) s
    rw [← this]
    congr 1; ext y; congr 1; congr 1 <;> ring_nf
  have htr_cont : Continuous (fun s : ℝ => ∫ y : ℝ, |g (y + s) - g (y - s)|) := by
    haveI : Fact ((1 : ENNReal) ≤ 1) := ⟨le_rfl⟩
    haveI : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
    let G : Lp ℝ 1 (volume : Measure ℝ) := (memLp_one_iff_integrable.2 hg_int).toLp g
    have hc : Continuous (fun s : ℝ =>
        ‖(DomAddAct.mk (2 * s) +ᵥ G : Lp ℝ 1 (volume : Measure ℝ)) - G‖) :=
      (((DomAddAct.continuous_mk.comp (continuous_const.mul continuous_id)).vadd
        continuous_const).sub continuous_const).norm
    refine hc.congr fun s => ?_
    rw [L1.norm_eq_integral_norm]
    have h1 : ∫ y : ℝ, ‖((DomAddAct.mk (2 * s) +ᵥ G) - G : Lp ℝ 1 (volume : Measure ℝ)) y‖ =
        ∫ y : ℝ, |g (2 * s + y) - g y| := by
      refine integral_congr_ae ?_
      have e1 : (DomAddAct.mk (2 * s) +ᵥ G : Lp ℝ 1 (volume : Measure ℝ)) =ᵐ[volume]
          fun y => g (2 * s + y) := by
        rw [DomAddAct.mk_vadd_toLp]
        exact MemLp.coeFn_toLp _
      filter_upwards [Lp.coeFn_sub (DomAddAct.mk (2 * s) +ᵥ G : Lp ℝ 1 (volume : Measure ℝ)) G,
        e1, (memLp_one_iff_integrable.2 hg_int).coeFn_toLp] with y a b c
      rw [a, Pi.sub_apply, b, c, Real.norm_eq_abs]
    rw [h1, ← integral_sub_right_eq_self (fun y : ℝ => |g (2 * s + y) - g y|) s]
    congr 1; ext y; congr 1; congr 1 <;> ring_nf
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.1 htr_g2 (ε / 2) hε2
  let M : ℝ := ∫ y : ℝ, |f' y|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  let δ : ℝ := min δ₁ (ε / (8 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with x ⟨hx_pos, hx_lt⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hx_pos.le)]
  have hinner_bound : ∀ r ∈ Ioc (0 : ℝ) 1,
      ∫ y : ℝ, |y| * |f' (y + r * x) - f' (y - r * x)| ≤
        (∫ y : ℝ, |g (y + r * x) - g (y - r * x)|) + 4 * x * M := by
    intro r hr
    have hA_int : Integrable (fun y : ℝ => |g (y + r * x) - g (y - r * x)|) :=
      ((hg_int.comp_add_right (r * x)).sub (hg_int.comp_sub_right (r * x))).norm
    have hB_eq_fn : (fun y : ℝ => |(y + r * x) - (y - r * x)| * |f' (y - r * x)|) =
        fun y => (2 * r * x) * |f' (y - r * x)| := by
      ext y
      have hrx : 0 ≤ 2 * r * x := by nlinarith [hr.1, hx_pos]
      rw [show (y + r * x) - (y - r * x) = 2 * r * x by ring, abs_of_nonneg hrx]
    have hB_int : Integrable (fun y : ℝ => |(y + r * x) - (y - r * x)| * |f' (y - r * x)|) := by
      rw [hB_eq_fn]; exact (hf'_int.norm.comp_sub_right (r * x)).const_mul _
    have hC_int' : Integrable (fun y : ℝ => x * |f' (y + r * x) - f' (y - r * x)|) :=
      (((hf'_int.comp_add_right (r * x)).sub (hf'_int.comp_sub_right (r * x))).norm).const_mul x
    have hB_eq : ∫ y : ℝ, |(y + r * x) - (y - r * x)| * |f' (y - r * x)| = 2 * r * x * M := by
      rw [hB_eq_fn, integral_const_mul, integral_sub_right_eq_self (fun y => |f' y|) (r * x)]
    have hC_le : ∫ y : ℝ, x * |f' (y + r * x) - f' (y - r * x)| ≤ 2 * x * M := by
      rw [integral_const_mul]
      have htri_int : ∫ y : ℝ, |f' (y + r * x) - f' (y - r * x)| ≤
          ∫ y : ℝ, (|f' (y + r * x)| + |f' (y - r * x)|) :=
        integral_mono (((hf'_int.comp_add_right _).sub (hf'_int.comp_sub_right _)).norm)
          ((hf'_int.norm.comp_add_right _).add (hf'_int.norm.comp_sub_right _))
          (fun y => abs_sub _ _)
      rw [integral_add (f := fun y => |f' (y + r * x)|) (g := fun y => |f' (y - r * x)|)
          (hf'_int.norm.comp_add_right _) (hf'_int.norm.comp_sub_right _),
        integral_add_right_eq_self (fun y => |f' y|) (r * x),
        integral_sub_right_eq_self (fun y => |f' y|) (r * x)] at htri_int
      nlinarith
    have hmono' : ∫ y : ℝ, |y| * |f' (y + r * x) - f' (y - r * x)| ≤
        (∫ y : ℝ, |g (y + r * x) - g (y - r * x)|) + (2 * r * x * M) +
          (∫ y : ℝ, x * |f' (y + r * x) - f' (y - r * x)|) := by
      rw [← hB_eq,
        ← integral_add (f := fun y => |g (y + r * x) - g (y - r * x)|)
          (g := fun y => |(y + r * x) - (y - r * x)| * |f' (y - r * x)|) hA_int hB_int,
        ← integral_add (f := fun y => |g (y + r * x) - g (y - r * x)| +
            |(y + r * x) - (y - r * x)| * |f' (y - r * x)|)
          (g := fun y => x * |f' (y + r * x) - f' (y - r * x)|) (hA_int.add hB_int) hC_int']
      exact integral_mono_of_nonneg
        (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        ((hA_int.add hB_int).add hC_int')
        (Eventually.of_forall fun y => hpoint x r y hx_pos hr)
    have hhr_le : 2 * r * x * M ≤ 2 * x * M := by
      have := mul_le_mul_of_nonneg_right hr.2 (by positivity : 0 ≤ 2 * x * M)
      linarith
    calc ∫ y : ℝ, |y| * |f' (y + r * x) - f' (y - r * x)|
        ≤ (∫ y : ℝ, |g (y + r * x) - g (y - r * x)|) + 2 * r * x * M +
            ∫ y : ℝ, x * |f' (y + r * x) - f' (y - r * x)| := hmono'
      _ ≤ (∫ y : ℝ, |g (y + r * x) - g (y - r * x)|) + 2 * x * M + 2 * x * M :=
          add_le_add (add_le_add le_rfl hhr_le) hC_le
      _ = (∫ y : ℝ, |g (y + r * x) - g (y - r * x)|) + 4 * x * M := by ring
  have hmain_le : (∫ y : ℝ, |y| * |f (y - x) + f (y + x) - 2 * f y|) / x ≤
      ∫ r in Ioc (0 : ℝ) 1,
        ((∫ y : ℝ, |g (y + r * x) - g (y - r * x)|) + 4 * x * M) := by
    let F : ℝ × ℝ → ℝ := fun p => |p.2| * |f' (p.2 + p.1 * x) - f' (p.2 - p.1 * x)|
    have hF_meas : AEStronglyMeasurable F ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
      refine (Measurable.mul ?_ ?_).aestronglyMeasurable
      · exact continuous_abs.measurable.comp measurable_snd
      · exact continuous_abs.measurable.comp
          ((hf'_meas.comp (measurable_snd.add (measurable_fst.mul measurable_const))).sub
           (hf'_meas.comp (measurable_snd.sub (measurable_fst.mul measurable_const))))
    have hF_int_bound : Integrable F ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
      refine (integrable_prod_iff hF_meas).2 ⟨?_, ?_⟩
      · refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
        have hA_int : Integrable (fun y : ℝ => |g (y + r * x) - g (y - r * x)|) :=
          ((hg_int.comp_add_right (r * x)).sub (hg_int.comp_sub_right (r * x))).norm
        have hB_eq_fn : (fun y : ℝ => |(y + r * x) - (y - r * x)| * |f' (y - r * x)|) =
            fun y => (2 * r * x) * |f' (y - r * x)| := by
          ext y
          have hrx : 0 ≤ 2 * r * x := by nlinarith [hr.1, hx_pos]
          rw [show (y + r * x) - (y - r * x) = 2 * r * x by ring, abs_of_nonneg hrx]
        have hB_int : Integrable (fun y : ℝ => |(y + r * x) - (y - r * x)| * |f' (y - r * x)|) := by
          rw [hB_eq_fn]; exact (hf'_int.norm.comp_sub_right (r * x)).const_mul _
        have hC_int' : Integrable (fun y : ℝ => x * |f' (y + r * x) - f' (y - r * x)|) :=
          (((hf'_int.comp_add_right (r * x)).sub (hf'_int.comp_sub_right (r * x))).norm).const_mul x
        have hnorm_meas : AEStronglyMeasurable (fun y : ℝ => F (r, y)) volume :=
          (continuous_abs.measurable.mul
            (continuous_abs.measurable.comp
              ((hf'_meas.comp (measurable_id.add_const (r * x))).sub
               (hf'_meas.comp (measurable_id.sub_const (r * x)))))).aestronglyMeasurable
        exact ((hA_int.add hB_int).add hC_int').mono' hnorm_meas
          (Eventually.of_forall fun y => by
            dsimp only [F]
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg y) (abs_nonneg _))]
            exact hpoint x r y hx_pos hr)
      · refine Integrable.of_bound hF_meas.norm.integral_prod_right' ((2 * ∫ y, |g y|) + 4 * x * M) ?_
        refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have h1 := hinner_bound r hr
        have hgnorm : ∫ y : ℝ, |g (y + r * x) - g (y - r * x)| ≤ 2 * ∫ y : ℝ, |g y| := by
          have := integral_mono (f := fun y => |g (y + r * x) - g (y - r * x)|)
            (g := fun y => |g (y + r * x)| + |g (y - r * x)|)
            (((hg_int.comp_add_right _).sub (hg_int.comp_sub_right _)).norm)
            ((hg_int.norm.comp_add_right _).add (hg_int.norm.comp_sub_right _))
            (fun y => abs_sub _ _)
          rw [integral_add (f := fun y => |g (y + r * x)|) (g := fun y => |g (y - r * x)|)
              (hg_int.norm.comp_add_right _) (hg_int.norm.comp_sub_right _),
            integral_add_right_eq_self (fun y => |g y|) (r * x),
            integral_sub_right_eq_self (fun y => |g y|) (r * x)] at this
          linarith
        have hnorm_eq : ∫ y, ‖F (r, y)‖ = ∫ y, |y| * |f' (y + r * x) - f' (y - r * x)| := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only [F]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg y) (abs_nonneg _))]
        rw [hnorm_eq]
        exact h1.trans (by linarith [hgnorm, mul_nonneg hx_pos.le hM_nn])
    have hpt_y : ∀ y : ℝ,
        |y| * |f (y - x) + f (y + x) - 2 * f y| ≤ x * ∫ r in Ioc (0 : ℝ) 1, F (r, y) := by
      intro y
      have heq := ac_second_diff_eq hf'_int hac y x
      rw [add_comm (f (y - x)) (f (y + x)), heq, abs_mul, abs_of_pos hx_pos,
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have h1 : |∫ r in Ioc (0 : ℝ) 1, (f' (y + r * x) - f' (y - r * x))| ≤
          ∫ r in Ioc (0 : ℝ) 1, |f' (y + r * x) - f' (y - r * x)| :=
        abs_integral_le_integral_abs
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg y)
      rw [← integral_const_mul] at h2
      nlinarith
    have hswap : ∫ y : ℝ, (∫ r in Ioc (0 : ℝ) 1, F (r, y)) =
        ∫ r in Ioc (0 : ℝ) 1, (∫ y : ℝ, F (r, y)) :=
      (integral_integral_swap hF_int_bound).symm
    have hlhs_le : ∫ y : ℝ, |y| * |f (y - x) + f (y + x) - 2 * f y| ≤
        x * ∫ y : ℝ, (∫ r in Ioc (0 : ℝ) 1, F (r, y)) := by
      rw [← integral_const_mul]
      exact integral_mono_of_nonneg
        (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        ((hF_int_bound.integral_prod_right).const_mul x)
        (Eventually.of_forall hpt_y)
    rw [div_le_iff₀ hx_pos]
    calc ∫ y : ℝ, |y| * |f (y - x) + f (y + x) - 2 * f y|
        ≤ x * ∫ r in Ioc (0 : ℝ) 1, (∫ y : ℝ, F (r, y)) := by rw [← hswap]; exact hlhs_le
      _ ≤ x * ∫ r in Ioc (0 : ℝ) 1,
            ((∫ y : ℝ, |g (y + r * x) - g (y - r * x)|) + 4 * x * M) := by
          refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
          refine integral_mono_ae hF_int_bound.integral_prod_left ?_ ?_
          · refine Integrable.of_bound
              ((htr_cont.comp (continuous_id.mul continuous_const)).add continuous_const).aestronglyMeasurable
              ((2 * ∫ y, |g y|) + 4 * x * M) ?_
            refine (ae_restrict_mem measurableSet_Ioc).mono fun r _ => ?_
            have hnn : 0 ≤ ∫ y : ℝ, |g (y + r * x) - g (y - r * x)| :=
              integral_nonneg fun _ => abs_nonneg _
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have := integral_mono (f := fun y => |g (y + r * x) - g (y - r * x)|)
              (g := fun y => |g (y + r * x)| + |g (y - r * x)|)
              (((hg_int.comp_add_right (r * x)).sub (hg_int.comp_sub_right (r * x))).norm)
              ((hg_int.norm.comp_add_right (r * x)).add (hg_int.norm.comp_sub_right (r * x)))
              (fun y => abs_sub _ _)
            rw [integral_add (f := fun y => |g (y + r * x)|) (g := fun y => |g (y - r * x)|)
                (hg_int.norm.comp_add_right (r * x)) (hg_int.norm.comp_sub_right (r * x)),
              integral_add_right_eq_self (fun y => |g y|) (r * x),
              integral_sub_right_eq_self (fun y => |g y|) (r * x)] at this
            linarith
          · exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr => hinner_bound r hr
      _ = _ := by ring
  have hgap : ∀ r ∈ Ioc (0 : ℝ) 1,
      (∫ y : ℝ, |g (y + r * x) - g (y - r * x)|) + 4 * x * M ≤ ε / 2 + 4 * x * M := by
    intro r hr
    have hrx_dist : dist (r * x) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hr.1 hx_pos)]
      exact (by nlinarith [hr.2] : r * x ≤ x).trans_lt (hx_lt.trans_le (min_le_left _ _))
    have h1 := hδ₁ hrx_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
    linarith
  have h2 : 4 * x * M < ε / 2 := by
    have hx_small : x < ε / (8 * (M + 1)) := hx_lt.trans_le (min_le_right _ _)
    have : 4 * x * M ≤ 4 * x * (M + 1) := by nlinarith [hx_pos]
    have h3 : 4 * (ε / (8 * (M + 1))) * (M + 1) = ε / 2 := by field_simp; ring
    nlinarith [hM_nn]
  have hle_c : ∫ r in Ioc (0 : ℝ) 1,
      ((∫ y : ℝ, |g (y + r * x) - g (y - r * x)|) + 4 * x * M) ≤ ε / 2 + 4 * x * M := by
    have hc : ∫ _r in Ioc (0 : ℝ) 1, (ε / 2 + 4 * x * M) = ε / 2 + 4 * x * M := by
      simp [Real.volume_Ioc]
    rw [← hc]
    exact integral_mono_of_nonneg
      (Eventually.of_forall fun _ => add_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity))
      (integrable_const _) ((ae_restrict_mem measurableSet_Ioc).mono hgap)
  linarith

private lemma atomPlusSmooth_isFinite {p : ℝ} {f : ℝ → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hf_int : Integrable f) :
    IsFiniteMeasure (atomPlusSmooth p f) := by
  haveI : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (f y))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf_nn)).1 hf_int.hasFiniteIntegral⟩
  haveI : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac (0 : ℝ)) :=
    measure_smul_isFinite p (Measure.dirac 0)
  haveI : IsFiniteMeasure (ENNReal.ofReal (1 - p) • volume.withDensity (fun y => ENNReal.ofReal (f y))) :=
    measure_smul_isFinite (1 - p) _
  dsimp [atomPlusSmooth]; infer_instance

private lemma atomPlusSmooth_abs_int {p : ℝ} {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ y, 0 ≤ f y) (hxf_int : Integrable (fun y => |y| * f y)) :
    Integrable (fun u : ℝ => |u|) (atomPlusSmooth p f) := by
  dsimp [atomPlusSmooth]
  refine Integrable.add_measure ?_ ?_
  · exact (integrable_dirac (by simp : ‖|(0 : ℝ)|‖ₑ < ∞)).smul_measure ENNReal.ofReal_ne_top
  · refine ((integrable_withDensity_iff (by fun_prop) (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)).2 ?_).smul_measure ENNReal.ofReal_ne_top
    exact hxf_int.congr (Eventually.of_forall fun y => by
      dsimp only; rw [ENNReal.toReal_ofReal (hf_nn y), mul_comm])

/-- **`S-prop:shape_index(ii)`**: For `μ = p δ₀ + (1-p) f(y) dy` with `f` absolutely continuous,
`∫(1+|y|)|f'(y)| dy < ∞`, and `𝒳` containing `x_k` and `-x_k` for `x_k ↓ 0`, we have `ι(𝒳) = p`. -/
theorem prop_shape_index_ii
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f f' : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ y, 0 ≤ f y)
    (hf_int : Integrable f) (hxf_int : Integrable (fun y => |y| * f y))
    (hf_sym : ∫ y in Ioi (0 : ℝ), f y = ∫ y in Iio (0 : ℝ), f y)
    (hf'_meas : Measurable f')
    (hwf' : Integrable (fun y : ℝ => (1 + |y|) * f' y))
    (hac : ∀ a b, f b - f a = ∫ t in a..b, f' t)
    {𝒳 : Set ℝ} (h0 : (0 : ℝ) ∉ 𝒳)
    {xs : ℕ → ℝ} (hxs_pos : ∀ k, 0 < xs k) (hxs_lim : Tendsto xs atTop (𝓝 0))
    (hxs_mem : ∀ k, xs k ∈ 𝒳 ∧ -xs k ∈ 𝒳) :
    letI : IsFiniteMeasure (atomPlusSmooth p f) := atomPlusSmooth_isFinite hf_nn hf_int
    netIndex (atomPlusSmooth p f) 𝒳 = p := by
  haveI : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (f y))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf_nn)).1 hf_int.hasFiniteIntegral⟩
  haveI : IsFiniteMeasure (atomPlusSmooth p f) := atomPlusSmooth_isFinite hf_nn hf_int
  let μ := atomPlusSmooth p f
  have habs_μ : Integrable (fun u : ℝ => |u|) μ := atomPlusSmooth_abs_int hf_meas hf_nn hxf_int
  have hsym_μ : μ.real (Ioi 0) = μ.real (Iio 0) := by
    have hdir_pos : Measure.dirac (0 : ℝ) (Ioi 0) = 0 := by simp [Measure.dirac_apply' _ measurableSet_Ioi]
    have hdir_neg : Measure.dirac (0 : ℝ) (Iio 0) = 0 := by simp [Measure.dirac_apply' _ measurableSet_Iio]
    have hwd_pos : (volume.withDensity (fun y => ENNReal.ofReal (f y))).real (Ioi 0) =
        ∫ y in Ioi (0 : ℝ), f y := by
      simp only [Measure.real, withDensity_apply _ measurableSet_Ioi]
      exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hf_meas.aestronglyMeasurable).symm
    have hwd_neg : (volume.withDensity (fun y => ENNReal.ofReal (f y))).real (Iio 0) =
        ∫ y in Iio (0 : ℝ), f y := by
      simp only [Measure.real, withDensity_apply _ measurableSet_Iio]
      exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hf_meas.aestronglyMeasurable).symm
    simp only [μ, atomPlusSmooth, Measure.real, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      hdir_pos, hdir_neg, mul_zero, zero_add]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
      hwd_pos, hwd_neg, hf_sym]
  have hatom_μ : netAtom μ = p := by
    have hwd0 : (volume.withDensity (fun y => ENNReal.ofReal (f y))) {0} = 0 := by
      rw [withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_singleton,
        Real.volume_singleton, zero_smul, lintegral_zero_measure]
    simp only [netAtom, μ, atomPlusSmooth, Measure.real, Measure.add_apply, Measure.smul_apply,
      smul_eq_mul, hwd0, mul_zero, add_zero]
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_mem (mem_singleton 0), Pi.one_apply, mul_one, ENNReal.toReal_ofReal hp0]
  have hlow : p ≤ netIndex μ 𝒳 := by
    rw [← hatom_μ]; exact prop_shape_index_i habs_μ hsym_μ ⟨xs 0, (hxs_mem 0).1⟩ h0
  have hup_k : ∀ k, netIndex μ 𝒳 ≤
      p + ((1 - p) / 2) *
        ((∫ y : ℝ, |y| * |f (y - xs k) + f (y + xs k) - 2 * f y|) / xs k) := by
    intro k
    have hx_pos : 0 < xs k := hxs_pos k
    have hne : (⟨xs k, (hxs_mem k).1⟩ : 𝒳) ≠ ⟨-xs k, (hxs_mem k).2⟩ := by
      intro h; have := congrArg Subtype.val h; linarith
    let κ : FiniteMix 𝒳 := {
      supp := {⟨xs k, (hxs_mem k).1⟩, ⟨-xs k, (hxs_mem k).2⟩}
      w := fun _ => (1 / 2 : ℝ)
      nonneg := fun _ _ => by norm_num
      sum_one := by rw [Finset.sum_pair hne]; norm_num
    }
    have hmκ_eq : mκ netM κ = xs k := by
      simp [mκ, κ, netM, Finset.sum_pair hne, abs_of_pos hx_pos]; ring
    let g_k : ℝ → ℝ := fun y => f (y - xs k) + f (y + xs k) - 2 * f y
    let wd_pos : Measure ℝ := volume.withDensity (fun y => ENNReal.ofReal (max (g_k y) 0))
    let wd_neg : Measure ℝ := volume.withDensity (fun y => ENNReal.ofReal (max (-(g_k y)) 0))
    have hgk_int : Integrable g_k :=
      ((hf_int.comp_sub_right _).add (hf_int.comp_add_right _)).sub (hf_int.const_mul 2)
    have hgk_abs_int : Integrable (fun y => |y| * |g_k y|) := by
      have h1 : Integrable (fun y => |y| * f (y - xs k)) := by
        have := (hxf_int.add (hf_int.const_mul |xs k|)).comp_sub_right (xs k)
        refine this.mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hf_nn _))]
        have htri : |y| ≤ |y - xs k| + |xs k| := by
          calc |y| = |(y - xs k) + xs k| := by ring_nf
            _ ≤ |y - xs k| + |xs k| := abs_add_le _ _
        change |y| * f (y - xs k) ≤ |y - xs k| * f (y - xs k) + |xs k| * f (y - xs k)
        nlinarith [hf_nn (y - xs k)]
      have h2 : Integrable (fun y => |y| * f (y + xs k)) := by
        have := (hxf_int.add (hf_int.const_mul |xs k|)).comp_add_right (xs k)
        refine this.mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hf_nn _))]
        have htri : |y| ≤ |y + xs k| + |xs k| := by
          calc |y| = |(y + xs k) - xs k| := by ring_nf
            _ ≤ |y + xs k| + |xs k| := abs_sub _ _
        change |y| * f (y + xs k) ≤ |y + xs k| * f (y + xs k) + |xs k| * f (y + xs k)
        nlinarith [hf_nn (y + xs k)]
      refine ((h1.add h2).add (hxf_int.const_mul 2)).mono' (by fun_prop)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      have htri : |g_k y| ≤ f (y - xs k) + f (y + xs k) + 2 * f y := by
        dsimp [g_k]
        calc |f (y - xs k) + f (y + xs k) - 2 * f y|
            ≤ |f (y - xs k) + f (y + xs k)| + |2 * f y| := abs_sub _ _
          _ ≤ |f (y - xs k)| + |f (y + xs k)| + |2 * f y| := add_le_add (abs_add_le _ _) le_rfl
          _ = f (y - xs k) + f (y + xs k) + 2 * f y := by
              rw [abs_of_nonneg (hf_nn _), abs_of_nonneg (hf_nn _),
                abs_of_nonneg (by linarith [hf_nn y] : 0 ≤ 2 * f y)]
      change |y| * |g_k y| ≤ |y| * f (y - xs k) + |y| * f (y + xs k) + 2 * (|y| * f y)
      nlinarith [abs_nonneg y]
    haveI : IsFiniteMeasure wd_pos := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => le_max_right _ _)).1
        (hgk_int.norm.mono' (by fun_prop) (Eventually.of_forall fun _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (le_abs_self _) (abs_nonneg _))).hasFiniteIntegral⟩
    haveI : IsFiniteMeasure wd_neg := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => le_max_right _ _)).1
        (hgk_int.norm.mono' (by fun_prop) (Eventually.of_forall fun _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (neg_le_abs _) (abs_nonneg _))).hasFiniteIntegral⟩
    haveI : IsFiniteMeasure (Measure.dirac (xs k) + Measure.dirac (-xs k)) := inferInstance
    haveI : IsFiniteMeasure ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
      ⟨by simp [Measure.smul_apply]⟩
    let ν_atom : SignedMeasure ℝ :=
      (p / 2) • ((Measure.dirac (xs k) + Measure.dirac (-xs k)).toSignedMeasure -
        ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)).toSignedMeasure)
    let ν_dens : SignedMeasure ℝ :=
      ((1 - p) / 2) • (wd_pos.toSignedMeasure - wd_neg.toSignedMeasure)
    have hDκ_eq : Dκ (fun x : 𝒳 => netP μ x.1) (fun x : 𝒳 => netQ μ x.1) κ = ν_atom + ν_dens := by
      ext E hE
      have hwd_pos_eq : wd_pos.real E = ∫ y in E, max (g_k y) 0 := by
        simp only [Measure.real, wd_pos, withDensity_apply _ hE]
        exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => le_max_right _ _)
          (by fun_prop)).symm
      have hwd_neg_eq : wd_neg.real E = ∫ y in E, max (-(g_k y)) 0 := by
        simp only [Measure.real, wd_neg, withDensity_apply _ hE]
        exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => le_max_right _ _)
          (by fun_prop)).symm
      have hwd_diff : wd_pos.real E - wd_neg.real E = ∫ y in E, g_k y := by
        have hpos_i : IntegrableOn (fun y => max (g_k y) 0) E :=
          hgk_int.integrableOn.norm.mono' (by fun_prop) (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
            exact max_le (le_abs_self _) (abs_nonneg _))
        have hneg_i : IntegrableOn (fun y => max (-(g_k y)) 0) E :=
          hgk_int.integrableOn.norm.mono' (by fun_prop) (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
            exact max_le (neg_le_abs _) (abs_nonneg _))
        rw [hwd_pos_eq, hwd_neg_eq, ← integral_sub hpos_i hneg_i]
        exact integral_congr_ae (Eventually.of_forall fun y => max_zero_sub_eq_self (g_k y))
      have hwd_f : ∀ x : ℝ,
          ((volume.withDensity (fun y => ENNReal.ofReal (f y))).map (fun u => u + x)).real E =
            ∫ y in E, f (y - x) := by
        intro x
        have hI : (volume.withDensity (fun y => ENNReal.ofReal (f y))) ((fun u => u + x) ⁻¹' E) =
            volume.withDensity (fun y => ENNReal.ofReal (f (y - x))) E := by
          rw [withDensity_apply _ (by measurability), withDensity_apply _ hE,
            ← lintegral_indicator (by measurability : MeasurableSet ((fun u => u + x) ⁻¹' E)),
            ← lintegral_indicator hE,
            ← lintegral_add_right_eq_self
              (fun y => E.indicator (fun y => ENNReal.ofReal (f (y - x))) y) x]
          congr 1; ext u; by_cases hu : u + x ∈ E <;> simp [hu]
        rw [Measure.real, Measure.map_apply (by fun_prop) hE, hI, withDensity_apply _ hE]
        exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => hf_nn _)
          (hf_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable).symm
      have hwd_f0 : (volume.withDensity (fun y => ENNReal.ofReal (f y))).real E = ∫ y in E, f y := by
        simp only [Measure.real, withDensity_apply _ hE]
        exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn)
          hf_meas.aestronglyMeasurable).symm
      have hgk_eval : ∫ y in E, g_k y =
          (∫ y in E, f (y - xs k)) + (∫ y in E, f (y + xs k)) - 2 * ∫ y in E, f y := by
        dsimp [g_k]
        rw [integral_sub (f := fun y => f (y - xs k) + f (y + xs k)) (g := fun y => 2 * f y)
            ((hf_int.comp_sub_right _).integrableOn.add (hf_int.comp_add_right _).integrableOn)
            (hf_int.const_mul 2).integrableOn,
          integral_add (f := fun y => f (y - xs k)) (g := fun y => f (y + xs k))
            (hf_int.comp_sub_right _).integrableOn (hf_int.comp_add_right _).integrableOn,
          integral_const_mul]
      have hnetP_eval : ∀ x : ℝ, (netP μ x).real E =
          p * (Measure.dirac x).real E + (1 - p) * ∫ y in E, f (y - x) := by
        intro x
        have hadd_m : Measurable (fun u : ℝ => u + x) := by fun_prop
        have hpre : MeasurableSet ((fun u : ℝ => u + x) ⁻¹' E) := hadd_m hE
        simp only [netP, μ, atomPlusSmooth, Measure.real, Measure.map_apply hadd_m hE,
          Measure.add_apply, Measure.smul_apply, smul_eq_mul]
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0,
          ENNReal.toReal_ofReal (sub_nonneg.2 hp1)]
        congr 1
        · congr 1
          rw [Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hE]
          by_cases hxE : x ∈ E <;> simp [Set.indicator, Set.mem_preimage, hxE]
        · congr 1
          simpa [Measure.real, Measure.map_apply hadd_m hE] using hwd_f x
      have hnetQ_eval : (netQ μ (xs k)).real E =
          p * (Measure.dirac 0).real E + (1 - p) * ∫ y in E, f y := by
        simp only [netQ, μ, atomPlusSmooth, Measure.real, Measure.add_apply, Measure.smul_apply,
          smul_eq_mul]
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0,
          ENNReal.toReal_ofReal (sub_nonneg.2 hp1), ← Measure.real, ← Measure.real, hwd_f0]
      simp only [Dκ, κ, Finset.sum_pair hne, ν_atom, ν_dens, add_apply, smul_apply, sub_apply,
        Measure.toSignedMeasure_apply_measurable hE, smul_eq_mul, Measure.add_apply,
        Measure.smul_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_mul]
      have hsub_eq : ∫ y in E, f (y - -xs k) = ∫ y in E, f (y + xs k) := by
        simp [sub_neg_eq_add]
      have hcomm1 : ∫ y in E, f (y - xs k) = ∫ y in E, f (-xs k + y) := by
        congr 1; ext y; congr 1; ring
      have hcomm2 : ∫ y in E, f (y + xs k) = ∫ y in E, f (xs k + y) := by
        congr 1; ext y; congr 1; ring
      have hQ_same : netQ μ (-xs k) = netQ μ (xs k) := rfl
      rw [hQ_same, hnetP_eval (xs k), hnetP_eval (-xs k), hnetQ_eval, hwd_diff, hgk_eval,
        hsub_eq, hcomm1, hcomm2]
      simp only [Measure.real, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_mul, ENNReal.toReal_ofNat]
      ring
    have hatom_le : ν_atom.toJordanDecomposition.posPart ≤
        ENNReal.ofReal (p / 2) • (Measure.dirac (xs k) + Measure.dirac (-xs k)) :=
      (posPart_smul_le (by positivity : 0 ≤ p / 2) _).trans
        (Measure.le_iff.2 fun E _ => mul_le_mul_of_nonneg_left (posPart_le_of_eq_sub E) zero_le')
    have hwd_pos_int : Integrable (fun n : ℝ => |n|) wd_pos := by
      refine (integrable_withDensity_iff (by fun_prop) (Eventually.of_forall fun _ =>
        ENNReal.ofReal_lt_top)).2 ?_
      refine hgk_abs_int.mono' (by fun_prop) (Eventually.of_forall fun _ => ?_)
      rw [ENNReal.toReal_ofReal (le_max_right _ _), Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) (le_max_right _ _))]
      exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _)
    have hdens_le : ν_dens.toJordanDecomposition.posPart ≤ ENNReal.ofReal ((1 - p) / 2) • wd_pos :=
      (posPart_smul_le (by linarith : 0 ≤ (1 - p) / 2) _).trans
        (Measure.le_iff.2 fun E _ => mul_le_mul_of_nonneg_left (posPart_le_of_eq_sub E) zero_le')
    have hdir_sum_int : Integrable (fun n : ℝ => |n|)
        (ENNReal.ofReal (p / 2) • (Measure.dirac (xs k) + Measure.dirac (-xs k))) :=
      ((integrable_dirac (by simp : ‖|xs k|‖ₑ < ∞)).add_measure
        (integrable_dirac (by simp : ‖|-xs k|‖ₑ < ∞))).smul_measure ENNReal.ofReal_ne_top
    have hatom_pos_int : Integrable (fun n : ℝ => |n|) ν_atom.toJordanDecomposition.posPart :=
      hdir_sum_int.mono_measure hatom_le
    have hdens_pos_int : Integrable (fun n : ℝ => |n|) ν_dens.toJordanDecomposition.posPart :=
      (hwd_pos_int.smul_measure ENNReal.ofReal_ne_top).mono_measure hdens_le
    have hatom_bound : ∫ n, |n| ∂ν_atom.toJordanDecomposition.posPart ≤ p * xs k := by
      calc ∫ n, |n| ∂ν_atom.toJordanDecomposition.posPart
          ≤ ∫ n, |n| ∂(ENNReal.ofReal (p / 2) • (Measure.dirac (xs k) + Measure.dirac (-xs k))) :=
            integral_mono_measure hatom_le (Eventually.of_forall fun _ => abs_nonneg _) hdir_sum_int
        _ = (p / 2) * (|xs k| + |-xs k|) := by
            rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
              integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
              integral_dirac, integral_dirac]
        _ = p * xs k := by rw [abs_neg, abs_of_pos hx_pos]; ring
    have hdens_bound : ∫ n, |n| ∂ν_dens.toJordanDecomposition.posPart ≤
        ((1 - p) / 2) * ∫ y : ℝ, |y| * |g_k y| := by
      calc ∫ n, |n| ∂ν_dens.toJordanDecomposition.posPart
          ≤ ∫ n, |n| ∂(ENNReal.ofReal ((1 - p) / 2) • wd_pos) :=
            integral_mono_measure hdens_le (Eventually.of_forall fun _ => abs_nonneg _)
              (hwd_pos_int.smul_measure ENNReal.ofReal_ne_top)
        _ = ((1 - p) / 2) * ∫ y, |y| * max (g_k y) 0 := by
            rw [integral_smul_measure, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
            congr 1
            rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
              (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul, mul_comm]
        _ ≤ ((1 - p) / 2) * ∫ y, |y| * |g_k y| := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            exact integral_mono_of_nonneg
              (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (le_max_right _ _))
              hgk_abs_int
              (Eventually.of_forall fun _ => mul_le_mul_of_nonneg_left
                (max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _))
    haveI : ∀ x : 𝒳, IsFiniteMeasure (netP μ x.1) := fun _ => inferInstanceAs (IsFiniteMeasure (μ.map _))
    have hidx := shapeIndex_le (fun x : 𝒳 => netP μ x.1) (fun x : 𝒳 => netQ μ x.1)
      (netM_pos h0) (fun n => abs_nonneg n) κ
    rw [indexPos, hmκ_eq, hDκ_eq] at hidx
    calc netIndex μ 𝒳
        ≤ (∫ n, |n| ∂(ν_atom + ν_dens).toJordanDecomposition.posPart) / xs k := hidx
      _ ≤ (∫ n, |n| ∂ν_atom.toJordanDecomposition.posPart +
            ∫ n, |n| ∂ν_dens.toJordanDecomposition.posPart) / xs k :=
          div_le_div_of_nonneg_right
            (integral_posPart_add_le ν_atom ν_dens (fun n => abs_nonneg n) hatom_pos_int hdens_pos_int)
            hx_pos.le
      _ ≤ (p * xs k + ((1 - p) / 2) * ∫ y, |y| * |g_k y|) / xs k :=
          div_le_div_of_nonneg_right (add_le_add hatom_bound hdens_bound) hx_pos.le
      _ = p + ((1 - p) / 2) * ((∫ y, |y| * |g_k y|) / xs k) := by field_simp
  have hxs_nhdsGT : Tendsto xs atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxs_lim (Eventually.of_forall hxs_pos)
  have hlim_rhs : Tendsto (fun k => p + ((1 - p) / 2) *
      ((∫ y : ℝ, |y| * |f (y - xs k) + f (y + xs k) - 2 * f y|) / xs k)) atTop (𝓝 p) := by
    have h0' := (weighted_second_diff_tendsto hf'_meas hwf' hac).comp hxs_nhdsGT
    simpa using (tendsto_const_nhds.add (h0'.const_mul ((1 - p) / 2)))
  exact le_antisymm (ge_of_tendsto hlim_rhs (Eventually.of_forall hup_k)) hlow

/-- Corollary of `prop_shape_index_ii` and `lem_lock_see_a`: no charge under `τ|n|` locks `𝒳`
at rate `τ < g / p`, and none at any rate `τ ≥ 0` if `p = 0`. -/
theorem prop_shape_index_ii_no_lock
    {p g τ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hg : 0 < g) (hτ : 0 ≤ τ)
    {f f' : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ y, 0 ≤ f y)
    (hf_int : Integrable f) (hxf_int : Integrable (fun y => |y| * f y))
    (hf_sym : ∫ y in Ioi (0 : ℝ), f y = ∫ y in Iio (0 : ℝ), f y)
    (hf'_meas : Measurable f')
    (hwf' : Integrable (fun y : ℝ => (1 + |y|) * f' y))
    (hac : ∀ a b, f b - f a = ∫ t in a..b, f' t)
    {𝒳 : Set ℝ} (h0 : (0 : ℝ) ∉ 𝒳)
    {xs : ℕ → ℝ} (hxs_pos : ∀ k, 0 < xs k) (hxs_lim : Tendsto xs atTop (𝓝 0))
    (hxs_mem : ∀ k, xs k ∈ 𝒳 ∧ -xs k ∈ 𝒳)
    (hsmall : τ * p < g)
    {T : ℝ → ℝ} (hcharge : chargeUnder (fun n => |n|) τ T) :
    ¬ netLocks (atomPlusSmooth p f) 𝒳 g T := by
  intro hlock
  haveI : IsFiniteMeasure (atomPlusSmooth p f) := atomPlusSmooth_isFinite hf_nn hf_int
  have habs_μ : Integrable (fun u : ℝ => |u|) (atomPlusSmooth p f) :=
    atomPlusSmooth_abs_int hf_meas hf_nn hxf_int
  haveI : Nonempty 𝒳 := ⟨⟨xs 0, (hxs_mem 0).1⟩⟩
  haveI : ∀ x : 𝒳, IsFiniteMeasure (netP (atomPlusSmooth p f) x.1) :=
    fun _ => inferInstanceAs (IsFiniteMeasure ((atomPlusSmooth p f).map _))
  have hge := lem_lock_see_a
    (fun x : 𝒳 => netP (atomPlusSmooth p f) x.1)
    (fun x : 𝒳 => netQ (atomPlusSmooth p f) x.1)
    (netM_pos h0) (fun n => abs_nonneg n)
    (fun x => net_abs_int_P habs_μ x.1) (fun _ => habs_μ)
    hτ hcharge hlock
  have heq := prop_shape_index_ii hp0 hp1 hf_meas hf_nn hf_int hxf_int hf_sym hf'_meas hwf' hac
    h0 hxs_pos hxs_lim hxs_mem
  have hge' : g ≤ τ * netIndex (atomPlusSmooth p f) 𝒳 := hge
  rw [heq] at hge'
  linarith

/-! ## Section 5: Part (iii) — Lots (`u₀ ∈ ℤ`) -/

/-- Discrete second difference `Δ²μ(y) = μ(y+1) + μ(y-1) - 2 μ(y)`. -/
def d2 (μ : ℤ → ℝ) (y : ℤ) : ℝ := μ (y + 1) + μ (y - 1) - 2 * μ y

/-- Discrete law `μ : ℤ → ℝ` embedded as a measure on `ℝ`. -/
noncomputable def intMeasure (μ : ℤ → ℝ) : Measure ℝ :=
  Measure.sum fun y : ℤ => ENNReal.ofReal (μ y) • Measure.dirac (y : ℝ)

private lemma summable_abs_shift_add {μ : ℤ → ℝ} (hnn : ∀ y, 0 ≤ μ y)
    (hsum : Summable μ) (habs : Summable (fun y : ℤ => |(y : ℝ)| * μ y)) :
    Summable (fun y : ℤ => |(y : ℝ)| * μ (y + 1)) := by
  have hdom : Summable (fun y : ℤ => |((y + 1 : ℤ) : ℝ)| * μ (y + 1) + μ (y + 1)) :=
    ((Equiv.addRight (1 : ℤ)).summable_iff.2 habs).add
      ((Equiv.addRight (1 : ℤ)).summable_iff.2 hsum)
  refine Summable.of_nonneg_of_le (fun y => mul_nonneg (abs_nonneg _) (hnn _)) (fun y => ?_) hdom
  have htri : |(y : ℝ)| ≤ |((y + 1 : ℤ) : ℝ)| + 1 := by
    calc |(y : ℝ)| = |((y + 1 : ℤ) : ℝ) - 1| := by push_cast; ring_nf
      _ ≤ |((y + 1 : ℤ) : ℝ)| + |(1 : ℝ)| := abs_sub _ _
      _ = |((y + 1 : ℤ) : ℝ)| + 1 := by norm_num
  nlinarith [hnn (y + 1)]

private lemma summable_abs_shift_sub {μ : ℤ → ℝ} (hnn : ∀ y, 0 ≤ μ y)
    (hsum : Summable μ) (habs : Summable (fun y : ℤ => |(y : ℝ)| * μ y)) :
    Summable (fun y : ℤ => |(y : ℝ)| * μ (y - 1)) := by
  have hdom : Summable (fun y : ℤ => |((y - 1 : ℤ) : ℝ)| * μ (y - 1) + μ (y - 1)) :=
    ((Equiv.subRight (1 : ℤ)).summable_iff.2 habs).add
      ((Equiv.subRight (1 : ℤ)).summable_iff.2 hsum)
  refine Summable.of_nonneg_of_le (fun y => mul_nonneg (abs_nonneg _) (hnn _)) (fun y => ?_) hdom
  have htri : |(y : ℝ)| ≤ |((y - 1 : ℤ) : ℝ)| + 1 := by
    calc |(y : ℝ)| = |((y - 1 : ℤ) : ℝ) + 1| := by push_cast; ring_nf
      _ ≤ |((y - 1 : ℤ) : ℝ)| + |(1 : ℝ)| := abs_add_le _ _
      _ = |((y - 1 : ℤ) : ℝ)| + 1 := by norm_num
  nlinarith [hnn (y - 1)]

/-- Discrete summation by parts: `∑' y : ℤ, |y| * Δ²μ(y) = 2 * μ(0)`. -/
theorem summation_by_parts_d2 {μ : ℤ → ℝ} (hnn : ∀ y, 0 ≤ μ y)
    (hsum : Summable μ) (habs : Summable (fun y : ℤ => |(y : ℝ)| * μ y)) :
    ∑' y : ℤ, |(y : ℝ)| * d2 μ y = 2 * μ 0 := by
  have hsh_p := summable_abs_shift_add hnn hsum habs
  have hsh_m := summable_abs_shift_sub hnn hsum habs
  have hsplit : (fun y : ℤ => |(y : ℝ)| * d2 μ y) =
      fun y : ℤ => |(y : ℝ)| * μ (y + 1) + |(y : ℝ)| * μ (y - 1) - 2 * (|(y : ℝ)| * μ y) := by
    funext y; dsimp [d2]; ring
  rw [hsplit, (hsh_p.add hsh_m).tsum_sub (habs.mul_left 2), hsh_p.tsum_add hsh_m, tsum_mul_left]
  have e1 : ∑' y : ℤ, |(y : ℝ)| * μ (y + 1) = ∑' y : ℤ, |((y - 1 : ℤ) : ℝ)| * μ y := by
    simpa using (Equiv.addRight (1 : ℤ)).tsum_eq (fun y : ℤ => |((y - 1 : ℤ) : ℝ)| * μ y)
  have e2 : ∑' y : ℤ, |(y : ℝ)| * μ (y - 1) = ∑' y : ℤ, |((y + 1 : ℤ) : ℝ)| * μ y := by
    simpa using (Equiv.subRight (1 : ℤ)).tsum_eq (fun y : ℤ => |((y + 1 : ℤ) : ℝ)| * μ y)
  rw [e1, e2]
  have hs1 : Summable (fun y : ℤ => |((y - 1 : ℤ) : ℝ)| * μ y) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.1 (hsh_p.congr fun y => by
      change |(y : ℝ)| * μ (y + 1) = |((y + 1 - 1 : ℤ) : ℝ)| * μ (y + 1)
      simp [add_sub_cancel_right])
  have hs2 : Summable (fun y : ℤ => |((y + 1 : ℤ) : ℝ)| * μ y) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.1 (hsh_m.congr fun y => by
      change |(y : ℝ)| * μ (y - 1) = |((y - 1 + 1 : ℤ) : ℝ)| * μ (y - 1)
      simp [sub_add_cancel])
  rw [← hs1.tsum_add hs2, ← tsum_mul_left, ← (hs1.add hs2).tsum_sub (habs.mul_left 2)]
  have hpoint : (fun y : ℤ => |((y - 1 : ℤ) : ℝ)| * μ y + |((y + 1 : ℤ) : ℝ)| * μ y -
      2 * (|(y : ℝ)| * μ y)) = fun y => if y = 0 then 2 * μ 0 else 0 := by
    ext y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have h1 : (y : ℝ) < 0 := by exact_mod_cast hy
      have h2 : ((y - 1 : ℤ) : ℝ) < 0 := by push_cast; linarith
      have h3 : ((y + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : y + 1 ≤ 0)
      simp only [hy.ne, ↓reduceIte]
      rw [abs_of_neg h1, abs_of_neg h2, abs_of_nonpos h3]; push_cast; ring
    · simp; ring
    · have h1 : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
      have h2 : (0 : ℝ) < ((y + 1 : ℤ) : ℝ) := by push_cast; linarith
      have h3 : (0 : ℝ) ≤ ((y - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ y - 1)
      simp only [hy.ne', ↓reduceIte]
      rw [abs_of_pos h1, abs_of_pos h2, abs_of_nonneg h3]; push_cast; ring
  rw [hpoint, tsum_ite_eq]

/-- Identity from `S-prop:shape_index(iii)`:
`(1/2) * ∑' y, |y| (Δ²μ(y))_+ = μ(0) + (1/2) * ∑' y, |y| (Δ²μ(y))_-`. -/
theorem posPart_eq_atom_add_negPart {μ : ℤ → ℝ} (hnn : ∀ y, 0 ≤ μ y)
    (hsum : Summable μ) (habs : Summable (fun y : ℤ => |(y : ℝ)| * μ y)) :
    (1 / 2 : ℝ) * (∑' y : ℤ, |(y : ℝ)| * max (d2 μ y) 0) =
      μ 0 + (1 / 2 : ℝ) * (∑' y : ℤ, |(y : ℝ)| * max (-(d2 μ y)) 0) := by
  have hsd2 : Summable (fun y : ℤ => |(y : ℝ)| * d2 μ y) :=
    (((summable_abs_shift_add hnn hsum habs).add
      (summable_abs_shift_sub hnn hsum habs)).sub (habs.mul_left 2)).congr
      fun y => by dsimp [d2]; ring
  have hs_pos : Summable (fun y : ℤ => |(y : ℝ)| * max (d2 μ y) 0) :=
    Summable.of_nonneg_of_le (fun y => mul_nonneg (abs_nonneg _) (le_max_right _ _))
      (fun y => mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _))
      (by simpa [abs_mul] using hsd2.abs)
  have hs_neg : Summable (fun y : ℤ => |(y : ℝ)| * max (-(d2 μ y)) 0) :=
    Summable.of_nonneg_of_le (fun y => mul_nonneg (abs_nonneg _) (le_max_right _ _))
      (fun y => mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (abs_nonneg _))
      (by simpa [abs_mul] using hsd2.abs)
  have hsub : ∑' y : ℤ, |(y : ℝ)| * max (d2 μ y) 0 -
      ∑' y : ℤ, |(y : ℝ)| * max (-(d2 μ y)) 0 = ∑' y : ℤ, |(y : ℝ)| * d2 μ y := by
    rw [← hs_pos.tsum_sub hs_neg]
    congr 1; ext y
    have hmul : |(y : ℝ)| * max (d2 μ y) 0 - |(y : ℝ)| * max (-(d2 μ y)) 0 = |(y : ℝ)| * d2 μ y := by
      rw [← mul_sub, max_zero_sub_eq_self]
    exact hmul
  rw [summation_by_parts_d2 hnn hsum habs] at hsub
  linarith

lemma intMeasure_isFinite {μ : ℤ → ℝ} (hnn : ∀ y, 0 ≤ μ y) (hsum : Summable μ) :
    IsFiniteMeasure (intMeasure μ) := by
  refine ⟨?_⟩
  simp only [intMeasure, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  exact ENNReal.ofReal_lt_top

lemma intMeasure_atom {μ : ℤ → ℝ} (hnn : ∀ y, 0 ≤ μ y) :
    netAtom (intMeasure μ) = μ 0 := by
  simp only [netAtom, Measure.real, intMeasure,
    Measure.sum_apply _ (measurableSet_singleton (0 : ℝ)), Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))]
  have hterm : (fun y : ℤ => ENNReal.ofReal (μ y) *
      ({0} : Set ℝ).indicator 1 (y : ℝ)) =
      fun y : ℤ => if y = 0 then ENNReal.ofReal (μ 0) else 0 := by
    funext y
    by_cases hy : y = 0
    · simp [hy]
    · have : (y : ℝ) ≠ 0 := by exact_mod_cast hy
      simp [hy, this]
  rw [hterm, tsum_ite_eq, ENNReal.toReal_ofReal (hnn 0)]

lemma intMeasure_abs_int {μ : ℤ → ℝ} (hnn : ∀ y, 0 ≤ μ y)
    (habs : Summable (fun y : ℤ => |(y : ℝ)| * μ y)) :
    Integrable (fun n : ℝ => |n|) (intMeasure μ) := by
  refine ⟨by fun_prop, ?_⟩
  simp only [HasFiniteIntegral, intMeasure, lintegral_sum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul]
  have hterm : (fun y : ℤ => ENNReal.ofReal (μ y) * ‖|(y : ℝ)|‖ₑ) =
      fun y : ℤ => ENNReal.ofReal (|(y : ℝ)| * μ y) := by
    funext y; rw [Real.enorm_eq_ofReal (abs_nonneg _), ← ENNReal.ofReal_mul (hnn y), mul_comm]
  rw [tsum_congr fun y => congrFun hterm y]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (abs_nonneg _) (hnn y)) habs]
  exact ENNReal.ofReal_lt_top

lemma intMeasure_integral {μ : ℤ → ℝ} (hnn : ∀ y, 0 ≤ μ y)
    {T : ℝ → ℝ} (hT_int : Integrable T (intMeasure μ)) :
    ∫ n, T n ∂(intMeasure μ) = ∑' y : ℤ, μ y * T (y : ℝ) := by
  simp only [intMeasure] at hT_int ⊢
  rw [integral_sum_measure hT_int]
  refine tsum_congr fun y => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hnn y), smul_eq_mul, integral_dirac]

open Classical in
lemma intMeasure_eval_real {μ : ℤ → ℝ} (hnn : ∀ y, 0 ≤ μ y) (hsum : Summable μ)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (intMeasure μ).real E = ∑' y : ℤ, if (y : ℝ) ∈ E then μ y else 0 := by
  simp only [Measure.real, intMeasure, Measure.sum_apply _ hE, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hE]
  have hterm : (fun y : ℤ => ENNReal.ofReal (μ y) * E.indicator 1 (y : ℝ)) =
      fun y : ℤ => ENNReal.ofReal (if (y : ℝ) ∈ E then μ y else 0) := by
    funext y; by_cases hy : (y : ℝ) ∈ E <;> simp [hy]
  rw [hterm]
  have hs : Summable (fun y : ℤ => if (y : ℝ) ∈ E then μ y else 0) :=
    Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact hnn y; exact le_rfl])
      (fun y => by split_ifs <;> [exact le_rfl; exact hnn y]) hsum
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => by split_ifs <;> [exact hnn y; exact le_rfl]) hs,
    ENNReal.toReal_ofReal (tsum_nonneg fun y => by split_ifs <;> [exact hnn y; exact le_rfl])]

open Classical in
lemma intMeasure_map_eval_real {μ : ℤ → ℝ} (hnn : ∀ y, 0 ≤ μ y) (hsum : Summable μ)
    (j : ℤ) {E : Set ℝ} (hE : MeasurableSet E) :
    (netP (intMeasure μ) (j : ℝ)).real E = ∑' y : ℤ, if (y : ℝ) ∈ E then μ (y - j) else 0 := by
  rw [Measure.real, netP, Measure.map_apply (by fun_prop) hE, ← Measure.real,
    intMeasure_eval_real hnn hsum (by measurability)]
  have hts : ∑' y : ℤ, (if (y : ℝ) ∈ E then μ (y - j) else 0) =
      ∑' y : ℤ, (if ((y + j : ℤ) : ℝ) ∈ E then μ y else 0) :=
    (Equiv.subRight j).tsum_eq (fun y : ℤ => if ((y + j : ℤ) : ℝ) ∈ E then μ y else 0) |>.symm ▸
      tsum_congr fun y => by simp [Equiv.subRight_apply, sub_add_cancel]
  rw [hts]
  refine tsum_congr fun y => ?_
  simp only [Set.mem_preimage]; congr 1; push_cast; rfl

open Classical in
/-- Direct upper bound in `S-prop:shape_index(iii)` (does not require symmetry). -/
theorem prop_shape_index_iii_upper {μ : ℤ → ℝ} (hnn : ∀ y, 0 ≤ μ y)
    (hsum : Summable μ) (habs : Summable (fun y : ℤ => |(y : ℝ)| * μ y))
    {𝒳 : Set ℝ} (h0 : (0 : ℝ) ∉ 𝒳) (h1 : (1 : ℝ) ∈ 𝒳) (hm1 : (-1 : ℝ) ∈ 𝒳) :
    letI : IsFiniteMeasure (intMeasure μ) := intMeasure_isFinite hnn hsum
    netIndex (intMeasure μ) 𝒳 ≤ (1 / 2 : ℝ) * ∑' y : ℤ, |(y : ℝ)| * max (d2 μ y) 0 := by
  haveI : IsFiniteMeasure (intMeasure μ) := intMeasure_isFinite hnn hsum
  haveI : ∀ x : 𝒳, IsFiniteMeasure (netP (intMeasure μ) x.1) :=
    fun _ => inferInstanceAs (IsFiniteMeasure ((intMeasure μ).map _))
  have hne : (⟨(1 : ℝ), h1⟩ : 𝒳) ≠ ⟨(-1 : ℝ), hm1⟩ := by
    intro h; have := congrArg Subtype.val h; norm_num at this
  let κ : FiniteMix 𝒳 := {
    supp := {⟨(1 : ℝ), h1⟩, ⟨(-1 : ℝ), hm1⟩}
    w := fun _ => (1 / 2 : ℝ)
    nonneg := fun _ _ => by norm_num
    sum_one := by rw [Finset.sum_pair hne]; norm_num
  }
  have hmκ_eq : mκ netM κ = 1 := by simp [mκ, κ, netM, Finset.sum_pair hne]; norm_num
  let posM : Measure ℝ := intMeasure (fun y => (1 / 2 : ℝ) * max (d2 μ y) 0)
  let negM : Measure ℝ := intMeasure (fun y => (1 / 2 : ℝ) * max (-(d2 μ y)) 0)
  have hs_d2 : Summable (fun y : ℤ => d2 μ y) :=
    ((((Equiv.addRight (1 : ℤ)).summable_iff.2 hsum).add
      ((Equiv.subRight (1 : ℤ)).summable_iff.2 hsum)).sub (hsum.mul_left 2)).congr
      fun y => by
        show μ (y + 1) + μ (y - 1) - 2 * μ y = μ (y + 1) + μ (y - 1) - 2 * μ y
        rfl
  have hs_pos : Summable (fun y : ℤ => (1 / 2 : ℝ) * max (d2 μ y) 0) :=
    (Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun _ => max_le (le_abs_self _) (abs_nonneg _)) hs_d2.abs).mul_left (1 / 2)
  have hs_neg : Summable (fun y : ℤ => (1 / 2 : ℝ) * max (-(d2 μ y)) 0) :=
    (Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun _ => max_le (neg_le_abs _) (abs_nonneg _)) hs_d2.abs).mul_left (1 / 2)
  haveI : IsFiniteMeasure posM := intMeasure_isFinite (fun _ => by positivity) hs_pos
  haveI : IsFiniteMeasure negM := intMeasure_isFinite (fun _ => by positivity) hs_neg
  have hDκ_eq : Dκ (fun x : 𝒳 => netP (intMeasure μ) x.1)
      (fun x : 𝒳 => netQ (intMeasure μ) x.1) κ = posM.toSignedMeasure - negM.toSignedMeasure := by
    ext E hE
    simp only [Dκ, κ, Finset.sum_pair hne, add_apply, smul_apply, sub_apply,
      Measure.toSignedMeasure_apply_measurable hE, smul_eq_mul]
    have hmul1 := intMeasure_map_eval_real hnn hsum 1 hE
    have hmul2 := intMeasure_map_eval_real hnn hsum (-1) hE
    rw [Int.cast_one] at hmul1
    rw [Int.cast_neg, Int.cast_one] at hmul2
    have hq1 := intMeasure_eval_real hnn hsum hE
    have hp1 := intMeasure_eval_real (μ := fun y => (1 / 2 : ℝ) * max (d2 μ y) 0)
      (fun _ => by positivity) hs_pos hE
    have hn1 := intMeasure_eval_real (μ := fun y => (1 / 2 : ℝ) * max (-(d2 μ y)) 0)
      (fun _ => by positivity) hs_neg hE
    have hQ1 : netQ (intMeasure μ) (1 : ℝ) = intMeasure μ := rfl
    have hQ2 : netQ (intMeasure μ) (-1 : ℝ) = intMeasure μ := rfl
    rw [hQ1, hQ2, hmul1, hmul2, hq1]
    change _ = (intMeasure (fun y => (1 / 2 : ℝ) * max (d2 μ y) 0)).real E -
      (intMeasure (fun y => (1 / 2 : ℝ) * max (-(d2 μ y)) 0)).real E
    rw [hp1, hn1]
    have hi1 : Summable (fun y : ℤ => if (y : ℝ) ∈ E then μ (y - 1) else 0) :=
      Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact hnn _; exact le_rfl])
        (fun y => by split_ifs <;> [exact le_rfl; exact hnn _])
        ((Equiv.subRight (1 : ℤ)).summable_iff.2 hsum)
    have hi2 : Summable (fun y : ℤ => if (y : ℝ) ∈ E then μ (y - -1) else 0) :=
      Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact hnn _; exact le_rfl])
        (fun y => by split_ifs <;> [exact le_rfl; exact hnn _])
        ((Equiv.subRight (-1 : ℤ)).summable_iff.2 hsum)
    have hi0 : Summable (fun y : ℤ => if (y : ℝ) ∈ E then μ y else 0) :=
      Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact hnn _; exact le_rfl])
        (fun y => by split_ifs <;> [exact le_rfl; exact hnn _]) hsum
    have hip : Summable (fun y : ℤ => if (y : ℝ) ∈ E then (1 / 2 : ℝ) * max (d2 μ y) 0 else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hs_pos
    have hin : Summable (fun y : ℤ => if (y : ℝ) ∈ E then (1 / 2 : ℝ) * max (-(d2 μ y)) 0 else 0) :=
      Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hs_neg
    rw [← (hi1.tsum_sub hi0), ← (hi2.tsum_sub hi0), ← tsum_mul_left, ← tsum_mul_left,
      ← ((hi1.sub hi0).mul_left _).tsum_add ((hi2.sub hi0).mul_left _),
      ← (hip.tsum_sub hin)]
    congr 1; ext y
    by_cases hy : (y : ℝ) ∈ E
    · simp only [hy, ↓reduceIte, sub_neg_eq_add]
      have := max_zero_sub_eq_self (d2 μ y)
      dsimp [d2] at this ⊢; linarith
    · simp [hy]
  have hsd2 : Summable (fun y : ℤ => |(y : ℝ)| * d2 μ y) :=
    (((summable_abs_shift_add hnn hsum habs).add
      (summable_abs_shift_sub hnn hsum habs)).sub (habs.mul_left 2)).congr
      fun y => by dsimp [d2]; ring
  have habs_pos_sum : Summable (fun y : ℤ => |(y : ℝ)| * ((1 / 2 : ℝ) * max (d2 μ y) 0)) :=
    ((Summable.of_nonneg_of_le (fun y => mul_nonneg (abs_nonneg _) (le_max_right _ _))
      (fun y => mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _))
      (by simpa [abs_mul] using hsd2.abs)).mul_left (1 / 2)).congr fun y => by ring
  have hpos_int : Integrable (fun n : ℝ => |n|) posM :=
    intMeasure_abs_int (fun _ => by positivity) habs_pos_sum
  have hle_m : (Dκ (fun x : 𝒳 => netP (intMeasure μ) x.1)
      (fun x : 𝒳 => netQ (intMeasure μ) x.1) κ).toJordanDecomposition.posPart ≤ posM := by
    rw [hDκ_eq]; exact posPart_le_of_eq_sub
  have hidx := shapeIndex_le (fun x : 𝒳 => netP (intMeasure μ) x.1)
    (fun x : 𝒳 => netQ (intMeasure μ) x.1) (netM_pos h0) (fun n => abs_nonneg n) κ
  rw [indexPos, hmκ_eq, div_one] at hidx
  calc netIndex (intMeasure μ) 𝒳
      ≤ ∫ n, |n| ∂posM := hidx.trans (integral_mono_measure hle_m
        (Eventually.of_forall fun _ => abs_nonneg _) hpos_int)
    _ = ∑' y : ℤ, ((1 / 2 : ℝ) * max (d2 μ y) 0) * |(y : ℝ)| :=
        intMeasure_integral (fun _ => by positivity) hpos_int
    _ = (1 / 2 : ℝ) * ∑' y : ℤ, |(y : ℝ)| * max (d2 μ y) 0 := by
        rw [← tsum_mul_left]; congr 1; ext y; ring

/-- **`S-prop:shape_index(iii)`**: For `u₀ ∈ ℤ` with `P(u₀ > 0) = P(u₀ < 0)` and `±1 ∈ 𝒳`,
`μ(0) ≤ ι(𝒳) ≤ (1/2) ∑' |y| (Δ²μ(y))_+ = μ(0) + (1/2) ∑' |y| (Δ²μ(y))_-`. -/
theorem prop_shape_index_iii {μ : ℤ → ℝ} (hnn : ∀ y, 0 ≤ μ y)
    (hsum : Summable μ) (habs : Summable (fun y : ℤ => |(y : ℝ)| * μ y))
    (hsym : (intMeasure μ).real (Ioi 0) = (intMeasure μ).real (Iio 0))
    {𝒳 : Set ℝ} (h0 : (0 : ℝ) ∉ 𝒳) (h1 : (1 : ℝ) ∈ 𝒳) (hm1 : (-1 : ℝ) ∈ 𝒳) :
    letI : IsFiniteMeasure (intMeasure μ) := intMeasure_isFinite hnn hsum
    μ 0 ≤ netIndex (intMeasure μ) 𝒳 ∧
      netIndex (intMeasure μ) 𝒳 ≤ (1 / 2 : ℝ) * ∑' y : ℤ, |(y : ℝ)| * max (d2 μ y) 0 ∧
      (1 / 2 : ℝ) * ∑' y : ℤ, |(y : ℝ)| * max (d2 μ y) 0 =
        μ 0 + (1 / 2 : ℝ) * ∑' y : ℤ, |(y : ℝ)| * max (-(d2 μ y)) 0 := by
  haveI : IsFiniteMeasure (intMeasure μ) := intMeasure_isFinite hnn hsum
  refine ⟨?_, prop_shape_index_iii_upper hnn hsum habs h0 h1 hm1,
    posPart_eq_atom_add_negPart hnn hsum habs⟩
  rw [← intMeasure_atom hnn]
  exact prop_shape_index_i (intMeasure_abs_int hnn habs) hsym ⟨1, h1⟩ h0

/-- Sufficiency: if `Δ²μ(y) ≥ 0` for all `y ≠ 0`, then `ι(𝒳) = μ(0)`. -/
theorem prop_shape_index_iii_convex {μ : ℤ → ℝ} (hnn : ∀ y, 0 ≤ μ y)
    (hsum : Summable μ) (habs : Summable (fun y : ℤ => |(y : ℝ)| * μ y))
    (hsym : (intMeasure μ).real (Ioi 0) = (intMeasure μ).real (Iio 0))
    (hconv : ∀ y : ℤ, y ≠ 0 → 0 ≤ d2 μ y)
    {𝒳 : Set ℝ} (h0 : (0 : ℝ) ∉ 𝒳) (h1 : (1 : ℝ) ∈ 𝒳) (hm1 : (-1 : ℝ) ∈ 𝒳) :
    letI : IsFiniteMeasure (intMeasure μ) := intMeasure_isFinite hnn hsum
    netIndex (intMeasure μ) 𝒳 = μ 0 := by
  haveI : IsFiniteMeasure (intMeasure μ) := intMeasure_isFinite hnn hsum
  obtain ⟨hl, hu, heq⟩ := prop_shape_index_iii hnn hsum habs hsym h0 h1 hm1
  have hneg0 : ∑' y : ℤ, |(y : ℝ)| * max (-(d2 μ y)) 0 = 0 := by
    have : (fun y : ℤ => |(y : ℝ)| * max (-(d2 μ y)) 0) = fun _ => 0 := by
      ext y; by_cases hy : y = 0
      · simp [hy]
      · simp [max_eq_right (neg_nonpos.2 (hconv y hy))]
    simp [this]
  linarith

set_option maxHeartbeats 400000 in
open Classical in
/-- Non-necessity counterexample from `S-prop:shape_index(iii)`:
`μ` proportional to `1, 3/5, 1/10` at `0, 1, 2` and `(7/17)^k` at `-k` (`k ≥ 1`) satisfies
`P(u₀ > 0) = P(u₀ < 0)`, `Δ²μ(1) < 0`, and `ι(𝒳) = μ(0)`. -/
theorem counterexample_not_necessary {𝒳 : Set ℝ} (h0 : (0 : ℝ) ∉ 𝒳)
    (h1 : (1 : ℝ) ∈ 𝒳) (hm1 : (-1 : ℝ) ∈ 𝒳) :
    let q : ℝ := 7 / 17
    let c : ℝ := 1 / (12 / 5)
    let μ : ℤ → ℝ := fun y =>
      if y = 0 then c
      else if y = 1 then c * (3 / 5)
      else if y = 2 then c * (1 / 10)
      else if y < 0 then c * q ^ (-y).toNat
      else 0
    ∃ (hnn : ∀ y, 0 ≤ μ y) (hsum : Summable μ),
      (∑' y, μ y = 1) ∧
      (intMeasure μ).real (Ioi 0) = (intMeasure μ).real (Iio 0) ∧
      d2 μ 1 < 0 ∧
      (letI : IsFiniteMeasure (intMeasure μ) := intMeasure_isFinite hnn hsum
       netIndex (intMeasure μ) 𝒳 = μ 0) := by
  intro q c μ
  have hc_pos : 0 < c := by norm_num [c]
  have hq0 : 0 ≤ q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hnn : ∀ y, 0 ≤ μ y := by intro y; dsimp [μ]; split_ifs <;> positivity
  have hgeom_neg : ∑' k : ℕ, q ^ (k + 1) = 7 / 10 := by
    have := tsum_geometric_of_lt_one hq0 hq1
    have hmul : ∑' k : ℕ, q ^ (k + 1) = q * ∑' k : ℕ, q ^ k := by
      rw [← tsum_mul_left]; exact tsum_congr fun k => by rw [pow_succ']
    rw [hmul, this]; norm_num [q]
  have hμ_neg : ∀ k : ℕ, μ (-(k + 1 : ℤ)) = c * q ^ (k + 1) := by
    intro k
    have hk : -(k + 1 : ℤ) < 0 := by omega
    have h0' : -(k + 1 : ℤ) ≠ 0 := by omega
    have h1' : -(k + 1 : ℤ) ≠ 1 := by omega
    have h2' : -(k + 1 : ℤ) ≠ 2 := by omega
    simp only [μ, h0', h1', h2', hk, ↓reduceIte]
    rw [show (- -(k + 1 : ℤ)).toNat = k + 1 by omega]
  have hsum_neg : Summable (fun k : ℕ => μ (-(k + 1 : ℤ))) := by
    simp_rw [hμ_neg]
    exact (((summable_geometric_of_lt_one hq0 hq1).mul_left q).mul_left c).congr
      fun k => by ring
  have hsum_pos : Summable (fun k : ℕ => μ (k : ℤ)) := by
    refine summable_of_ne_finset_zero (s := {0, 1, 2}) fun k hk => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h1' : (k : ℤ) ≠ 1 := by omega
    have h2' : (k : ℤ) ≠ 2 := by omega
    have hlt : ¬ ((k : ℤ) < 0) := by omega
    simp [μ, hk.1, h1', h2', hlt]
  have hsum : Summable μ := by
    refine summable_int_iff_summable_nat_and_neg.2 ⟨hsum_pos, ?_⟩
    exact (summable_nat_add_iff 1).1 (hsum_neg.congr fun k => by push_cast; rfl)
  have htsum_eq : ∑' y, μ y = 1 := by
    rw [tsum_of_nat_of_neg_add_one hsum_pos hsum_neg]
    have hp : ∑' k : ℕ, μ (k : ℤ) = c + c * (3 / 5) + c * (1 / 10) := by
      rw [tsum_eq_sum (s := {0, 1, 2}) (fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h1' : (k : ℤ) ≠ 1 := by omega
        have h2' : (k : ℤ) ≠ 2 := by omega
        have hlt : ¬ ((k : ℤ) < 0) := by omega
        simp [μ, hk.1, h1', h2', hlt])]
      simp [Finset.sum_insert, μ]; ring
    have hn : ∑' k : ℕ, μ (-(k + 1 : ℤ)) = c * (7 / 10) := by
      simp_rw [hμ_neg]; rw [tsum_mul_left, hgeom_neg]
    rw [hp, hn]; norm_num [c]
  have habs_neg : Summable (fun k : ℕ => |(-(k + 1 : ℤ) : ℝ)| * μ (-(k + 1 : ℤ))) := by
    have heq : (fun k : ℕ => |(-(k + 1 : ℤ) : ℝ)| * μ (-(k + 1 : ℤ))) =
        fun k : ℕ => c * (((k + 1 : ℕ) : ℝ) * q ^ (k + 1)) := by
      ext k
      rw [hμ_neg k]
      have ha : |(-(k + 1 : ℤ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := by
        push_cast; rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) k] : -((k : ℝ) + 1) < 0)]; ring
      rw [ha]; ring
    rw [heq]
    have hs : Summable (fun k : ℕ => (k : ℝ) * q ^ k) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one
        (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)).summable
    exact ((summable_nat_add_iff 1).2 hs).mul_left c
  have habs_pos : Summable (fun k : ℕ => |((k : ℤ) : ℝ)| * μ (k : ℤ)) := by
    refine summable_of_ne_finset_zero (s := {0, 1, 2}) fun k hk => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h1' : (k : ℤ) ≠ 1 := by omega
    have h2' : (k : ℤ) ≠ 2 := by omega
    have hlt : ¬ ((k : ℤ) < 0) := by omega
    simp [μ, hk.1, h1', h2', hlt]
  have habs : Summable (fun y : ℤ => |(y : ℝ)| * μ y) := by
    refine summable_int_iff_summable_nat_and_neg.2 ⟨habs_pos, ?_⟩
    exact (summable_nat_add_iff 1).1 (habs_neg.congr fun k => by push_cast; rfl)
  have hsym : (intMeasure μ).real (Ioi 0) = (intMeasure μ).real (Iio 0) := by
    rw [intMeasure_eval_real hnn hsum measurableSet_Ioi,
      intMeasure_eval_real hnn hsum measurableSet_Iio]
    have hp : ∑' y : ℤ, (if (y : ℝ) ∈ Ioi 0 then μ y else 0) = c * (7 / 10) := by
      rw [tsum_eq_sum (s := {1, 2}) (fun y hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        by_cases hpos : (0 : ℝ) < (y : ℝ)
        · have hpos_z : 0 < y := by exact_mod_cast hpos
          have h0' : y ≠ 0 := by omega
          have hlt : ¬ (y < 0) := by omega
          simp [Set.mem_Ioi, hpos, μ, h0', hy.1, hy.2, hlt]
        · simp [Set.mem_Ioi, hpos])]
      rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ 2)]
      simp [μ]; norm_num [c]
    have hn : ∑' y : ℤ, (if (y : ℝ) ∈ Iio 0 then μ y else 0) = c * (7 / 10) := by
      let g_neg : ℤ → ℝ := fun y => if (y : ℝ) ∈ Iio 0 then μ y else 0
      have hsp : Summable (fun k : ℕ => g_neg (k : ℤ)) :=
        summable_zero.congr fun k => by
          have : ¬ (((k : ℤ) : ℝ) < 0) := not_lt.2 (by exact_mod_cast (Int.natCast_nonneg k))
          simp [g_neg, Set.mem_Iio, this]
      have hsn : Summable (fun k : ℕ => g_neg (-(k + 1 : ℤ))) :=
        hsum_neg.congr fun k => by
          have : (-(k + 1 : ℤ) : ℝ) < 0 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
          dsimp [g_neg]
          rw [if_pos (by simpa [Set.mem_Iio] using this)]
      change ∑' y : ℤ, g_neg y = c * (7 / 10)
      rw [tsum_of_nat_of_neg_add_one hsp hsn]
      have hzero : ∑' k : ℕ, g_neg (k : ℤ) = 0 := by
        have : (fun k : ℕ => g_neg (k : ℤ)) = fun _ => 0 := by
          ext k
          simp [g_neg, Set.mem_Iio]
        simp [this]
      have hne_val : ∑' k : ℕ, g_neg (-(k + 1 : ℤ)) = c * (7 / 10) := by
        have heq : (fun k : ℕ => g_neg (-(k + 1 : ℤ))) = fun k : ℕ => c * q ^ (k + 1) := by
          ext k
          have hkr : (-(k + 1 : ℤ) : ℝ) < 0 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
          dsimp [g_neg]
          rw [if_pos (by simpa [Set.mem_Iio] using hkr)]
          exact hμ_neg k
        rw [heq, tsum_mul_left, hgeom_neg]
      rw [hzero, zero_add, hne_val]
    have hpos_eq : (∑' y : ℤ, @ite ℝ ((y : ℝ) ∈ Ioi 0) (Classical.propDecidable _) (μ y) 0) =
        ∑' y : ℤ, if (y : ℝ) ∈ Ioi 0 then μ y else 0 :=
      tsum_congr fun y => by by_cases h : (y : ℝ) ∈ Ioi 0 <;> simp [h]
    have hneg_eq : (∑' y : ℤ, @ite ℝ ((y : ℝ) ∈ Iio 0) (Classical.propDecidable _) (μ y) 0) =
        ∑' y : ℤ, if (y : ℝ) ∈ Iio 0 then μ y else 0 :=
      tsum_congr fun y => by by_cases h : (y : ℝ) ∈ Iio 0 <;> simp [h]
    rw [hpos_eq, hneg_eq, hp, hn]
  have hd2_neg : d2 μ 1 < 0 := by simp only [d2, μ]; norm_num [c]
  haveI : IsFiniteMeasure (intMeasure μ) := intMeasure_isFinite hnn hsum
  haveI : ∀ x : 𝒳, IsFiniteMeasure (netP (intMeasure μ) x.1) :=
    fun _ => inferInstanceAs (IsFiniteMeasure ((intMeasure μ).map _))
  have hup : netIndex (intMeasure μ) 𝒳 ≤ μ 0 := by
    have hne : (⟨(1 : ℝ), h1⟩ : 𝒳) ≠ ⟨(-1 : ℝ), hm1⟩ := by
      intro h; have := congrArg Subtype.val h; norm_num at this
    let κ : FiniteMix 𝒳 := {
      supp := {⟨(1 : ℝ), h1⟩, ⟨(-1 : ℝ), hm1⟩}
      w := fun x => if x.1 = 1 then 2 / 3 else 1 / 3
      nonneg := fun _ _ => by split_ifs <;> norm_num
      sum_one := by rw [Finset.sum_pair hne]; norm_num
    }
    have hmκ_eq : mκ netM κ = 1 := by simp [mκ, κ, netM, Finset.sum_pair hne]; norm_num
    let dκ_fn : ℤ → ℝ := fun y => (2 / 3 : ℝ) * μ (y - 1) + (1 / 3 : ℝ) * μ (y + 1) - μ y
    have hdκ_nn : ∀ y : ℤ, y ≠ 0 → 0 ≤ dκ_fn y := by
      intro y hy
      by_cases h1y : y = 1
      · subst h1y; dsimp [dκ_fn, μ]; norm_num [c]
      by_cases h2y : y = 2
      · subst h2y; dsimp [dκ_fn, μ]; norm_num [c]
      by_cases hgt : 2 < y
      · dsimp [dκ_fn, μ]
        split_ifs <;> try omega
        all_goals norm_num [c]
      · by_cases hmy1 : y = -1
        · subst hmy1; dsimp [dκ_fn, μ]; norm_num [c, q]
        · have hy_le : y ≤ -2 := by omega
          set k := (-y).toNat - 1 with hk_def
          have e_m1 : μ (y - 1) = c * q ^ (k + 2) := by
            have := hμ_neg (k + 1)
            rwa [show -((k + 1 : ℕ) + 1 : ℤ) = y - 1 by omega] at this
          have e_p1 : μ (y + 1) = c * q ^ k := by
            by_cases hk0 : k = 0
            · omega
            · have := hμ_neg (k - 1)
              rw [show -((k - 1 : ℕ) + 1 : ℤ) = y + 1 by omega] at this
              rw [this]; congr 2; omega
          have e_0 : μ y = c * q ^ (k + 1) := by
            have := hμ_neg k
            rwa [show -((k : ℕ) + 1 : ℤ) = y by omega] at this
          dsimp [dκ_fn]
          rw [e_m1, e_p1, e_0]
          have hpow : (2 / 3 : ℝ) * (c * q ^ (k + 2)) + (1 / 3 : ℝ) * (c * q ^ k) - c * q ^ (k + 1) =
              c * q ^ k * ((2 / 3 : ℝ) * q ^ 2 - q + 1 / 3) := by ring
          rw [hpow]
          have hquad : 0 ≤ (2 / 3 : ℝ) * q ^ 2 - q + 1 / 3 := by norm_num [q]
          positivity
    have hdκ_0 : dκ_fn 0 ≤ 0 := by dsimp [dκ_fn, μ]; norm_num [c, q]
    have hsdκ : Summable dκ_fn :=
      ((((Equiv.subRight (1 : ℤ)).summable_iff.2 hsum).mul_left (2 / 3)).add
        (((Equiv.addRight (1 : ℤ)).summable_iff.2 hsum).mul_left (1 / 3))).sub hsum
    have hs_pos : Summable (fun y : ℤ => if y = 0 then 0 else dκ_fn y) := by
      refine hsdκ.congr_cofinite ?_
      change {y : ℤ | ¬ dκ_fn y = if y = 0 then 0 else dκ_fn y}.Finite
      refine (Set.finite_singleton (0 : ℤ)).subset fun y hy => ?_
      simp only [Set.mem_setOf_eq] at hy
      by_contra hne0
      exact hy (by simp [Set.mem_singleton_iff.not.1 hne0])
    let posM : Measure ℝ := intMeasure (fun y : ℤ => if y = 0 then 0 else dκ_fn y)
    let negM : Measure ℝ := ENNReal.ofReal (-dκ_fn 0) • Measure.dirac (0 : ℝ)
    have hpos_nn : ∀ y : ℤ, 0 ≤ (if y = 0 then 0 else dκ_fn y) := by
      intro y; split_ifs with hy
      · exact le_rfl
      · exact hdκ_nn y hy
    haveI : IsFiniteMeasure posM := intMeasure_isFinite hpos_nn hs_pos
    haveI : IsFiniteMeasure negM := measure_smul_isFinite (-dκ_fn 0) (Measure.dirac 0)
    have hDκ_eq : Dκ (fun x : 𝒳 => netP (intMeasure μ) x.1)
        (fun x : 𝒳 => netQ (intMeasure μ) x.1) κ = posM.toSignedMeasure - negM.toSignedMeasure := by
      ext E hE
      simp only [Dκ, κ, Finset.sum_pair hne, add_apply, smul_apply, sub_apply,
        Measure.toSignedMeasure_apply_measurable hE, smul_eq_mul, ↓reduceIte]
      have hmul1 := intMeasure_map_eval_real hnn hsum 1 hE
      have hmul2 := intMeasure_map_eval_real hnn hsum (-1) hE
      rw [Int.cast_one] at hmul1
      rw [Int.cast_neg, Int.cast_one] at hmul2
      have hq1 := intMeasure_eval_real hnn hsum hE
      have hp1 := intMeasure_eval_real hpos_nn hs_pos hE
      have hw_m1 : (if (-1 : ℝ) = 1 then (2 / 3 : ℝ) else 1 / 3) = 1 / 3 := by norm_num
      have hQ1 : netQ (intMeasure μ) (1 : ℝ) = intMeasure μ := rfl
      have hQ2 : netQ (intMeasure μ) (-1 : ℝ) = intMeasure μ := rfl
      rw [hw_m1, hQ1, hQ2, hmul1, hmul2, hq1]
      change _ = (intMeasure (fun y : ℤ => if y = 0 then 0 else dκ_fn y)).real E - negM.real E
      rw [hp1]
      have hneg_ev : negM.real E = if (0 : ℝ) ∈ E then -dκ_fn 0 else 0 := by
        by_cases h0E : (0 : ℝ) ∈ E <;>
          simp [negM, Measure.real, Measure.dirac_apply' _ hE, Set.indicator, h0E,
            ENNReal.toReal_ofReal (by linarith : 0 ≤ -dκ_fn 0)]
      rw [hneg_ev]
      have hi1 : Summable (fun y : ℤ => if (y : ℝ) ∈ E then μ (y - 1) else 0) :=
        Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact hnn _; exact le_rfl])
          (fun y => by split_ifs <;> [exact le_rfl; exact hnn _])
          ((Equiv.subRight (1 : ℤ)).summable_iff.2 hsum)
      have hi2 : Summable (fun y : ℤ => if (y : ℝ) ∈ E then μ (y - -1) else 0) :=
        Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact hnn _; exact le_rfl])
          (fun y => by split_ifs <;> [exact le_rfl; exact hnn _])
          ((Equiv.subRight (-1 : ℤ)).summable_iff.2 hsum)
      have hi0 : Summable (fun y : ℤ => if (y : ℝ) ∈ E then μ y else 0) :=
        Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact hnn _; exact le_rfl])
          (fun y => by split_ifs <;> [exact le_rfl; exact hnn _]) hsum
      have hip : Summable (fun y : ℤ => if (y : ℝ) ∈ E then (if y = 0 then 0 else dκ_fn y) else 0) :=
        Summable.of_nonneg_of_le
          (fun y => by by_cases hyE : (y : ℝ) ∈ E <;> simp [hyE, hpos_nn y])
          (fun y => by by_cases hyE : (y : ℝ) ∈ E <;> simp [hyE, hpos_nn y])
          hs_pos
      rw [← (hi1.tsum_sub hi0), ← (hi2.tsum_sub hi0), ← tsum_mul_left, ← tsum_mul_left,
        ← ((hi1.sub hi0).mul_left _).tsum_add ((hi2.sub hi0).mul_left _)]
      have hneg_tsum : (if (0 : ℝ) ∈ E then -dκ_fn 0 else 0) =
          ∑' y : ℤ, if (y : ℝ) ∈ E then (if y = 0 then -dκ_fn 0 else 0) else 0 := by
        rw [tsum_eq_single 0 (fun y hy => by simp [hy])]; simp
      have hneg_sum : Summable (fun y : ℤ => if (y : ℝ) ∈ E then (if y = 0 then -dκ_fn 0 else 0) else 0) :=
        summable_of_ne_finset_zero (s := {0}) (fun y hy => by
          simp only [Finset.mem_singleton] at hy; simp [hy])
      rw [hneg_tsum, ← (hip.tsum_sub hneg_sum)]
      congr 1; ext y
      by_cases hyE : (y : ℝ) ∈ E
      · by_cases hy0 : y = 0
        · subst hy0
          have h0E : (0 : ℝ) ∈ E := by simpa using hyE
          simp only [Int.cast_zero, h0E, ↓reduceIte, sub_neg_eq_add, zero_add, zero_sub]
          dsimp [dκ_fn]; ring
        · simp [hyE, hy0, dκ_fn, sub_neg_eq_add]; ring
      · simp [hyE]
    have hsh_p := summable_abs_shift_add hnn hsum habs
    have hsh_m := summable_abs_shift_sub hnn hsum habs
    have habs_posM : Summable (fun y : ℤ => |(y : ℝ)| * (if y = 0 then 0 else dκ_fn y)) := by
      have hsd : Summable (fun y : ℤ => |(y : ℝ)| * dκ_fn y) :=
        (((hsh_m.mul_left (2 / 3)).add (hsh_p.mul_left (1 / 3))).sub habs).congr
          fun y => by dsimp [dκ_fn]; ring
      exact hsd.congr fun y => by by_cases hy : y = 0 <;> simp [hy]
    have hpos_int : Integrable (fun n : ℝ => |n|) posM := intMeasure_abs_int hpos_nn habs_posM
    have hle_m : (Dκ (fun x : 𝒳 => netP (intMeasure μ) x.1)
        (fun x : 𝒳 => netQ (intMeasure μ) x.1) κ).toJordanDecomposition.posPart ≤ posM := by
      rw [hDκ_eq]; exact posPart_le_of_eq_sub
    have hidx := shapeIndex_le (fun x : 𝒳 => netP (intMeasure μ) x.1)
      (fun x : 𝒳 => netQ (intMeasure μ) x.1) (netM_pos h0) (fun n => abs_nonneg n) κ
    rw [indexPos, hmκ_eq, div_one] at hidx
    have hval : ∑' y : ℤ, |(y : ℝ)| * dκ_fn y = μ 0 := by
      have h1_ev : ∑' y : ℤ, |(y : ℝ)| * μ (y - 1) = ∑' y : ℤ, |((y + 1 : ℤ) : ℝ)| * μ y := by
        simpa using (Equiv.subRight (1 : ℤ)).tsum_eq (fun y : ℤ => |((y + 1 : ℤ) : ℝ)| * μ y)
      have h2_ev : ∑' y : ℤ, |(y : ℝ)| * μ (y + 1) = ∑' y : ℤ, |((y - 1 : ℤ) : ℝ)| * μ y := by
        simpa using (Equiv.addRight (1 : ℤ)).tsum_eq (fun y : ℤ => |((y - 1 : ℤ) : ℝ)| * μ y)
      have hs1 : Summable (fun y : ℤ => |((y + 1 : ℤ) : ℝ)| * μ y) :=
        (Equiv.subRight (1 : ℤ)).summable_iff.1 (hsh_m.congr fun y => by
          change |(y : ℝ)| * μ (y - 1) = |((y - 1 + 1 : ℤ) : ℝ)| * μ (y - 1)
          simp [sub_add_cancel])
      have hs2 : Summable (fun y : ℤ => |((y - 1 : ℤ) : ℝ)| * μ y) :=
        (Equiv.addRight (1 : ℤ)).summable_iff.1 (hsh_p.congr fun y => by
          change |(y : ℝ)| * μ (y + 1) = |((y + 1 - 1 : ℤ) : ℝ)| * μ (y + 1)
          simp [add_sub_cancel_right])
      have heq_f : (fun y : ℤ => |(y : ℝ)| * dκ_fn y) = fun y : ℤ =>
          (2 / 3 : ℝ) * (|(y : ℝ)| * μ (y - 1)) + (1 / 3 : ℝ) * (|(y : ℝ)| * μ (y + 1)) -
            |(y : ℝ)| * μ y := by funext y; dsimp [dκ_fn]; ring
      rw [heq_f, ((hsh_m.mul_left _).add (hsh_p.mul_left _)).tsum_sub habs,
        (hsh_m.mul_left _).tsum_add (hsh_p.mul_left _), tsum_mul_left, tsum_mul_left, h1_ev, h2_ev,
        ← tsum_mul_left, ← tsum_mul_left, ← (hs1.mul_left _).tsum_add (hs2.mul_left _),
        ← ((hs1.mul_left _).add (hs2.mul_left _)).tsum_sub habs]
      have hdiff_eq : (fun y : ℤ => (2 / 3 : ℝ) * (|((y + 1 : ℤ) : ℝ)| * μ y) +
          (1 / 3 : ℝ) * (|((y - 1 : ℤ) : ℝ)| * μ y) - |(y : ℝ)| * μ y) =
          fun y => (if y = 0 then μ 0 else 0) +
            (1 / 3 : ℝ) * (if 0 < y then μ y else if y < 0 then -μ y else 0) := by
        ext y
        rcases lt_trichotomy y 0 with hy | rfl | hy
        · have hyr : (y : ℝ) < 0 := by exact_mod_cast hy
          have hm1r : ((y - 1 : ℤ) : ℝ) < 0 := by push_cast; linarith
          have hp1r : ((y + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : y + 1 ≤ 0)
          simp only [hy.ne, hy, not_lt.2 hy.le, ↓reduceIte, zero_add]
          rw [abs_of_neg hyr, abs_of_neg hm1r, abs_of_nonpos hp1r]; push_cast; ring
        · simp; ring
        · have hyr : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
          have hp1r : (0 : ℝ) < ((y + 1 : ℤ) : ℝ) := by push_cast; linarith
          have hm1r : (0 : ℝ) ≤ ((y - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ y - 1)
          simp only [hy.ne', hy, ↓reduceIte, zero_add]
          rw [abs_of_pos hyr, abs_of_pos hp1r, abs_of_nonneg hm1r]; push_cast; ring
      rw [hdiff_eq]
      have hs_sgn : Summable (fun y : ℤ => if 0 < y then μ y else if y < 0 then -μ y else 0) :=
        Summable.of_norm_bounded hsum fun y => by
          rw [Real.norm_eq_abs]; split_ifs <;> simp [abs_of_nonneg (hnn y), hnn y]
      have hs_zero : Summable (fun y : ℤ => if y = 0 then μ 0 else 0) :=
        summable_of_ne_finset_zero (s := {0}) (fun y hy => by
          simp only [Finset.mem_singleton] at hy; simp [hy])
      rw [hs_zero.tsum_add (hs_sgn.mul_left _), tsum_ite_eq, tsum_mul_left]
      have hsgn_zero : ∑' y : ℤ, (if 0 < y then μ y else if y < 0 then -μ y else 0) = 0 := by
        have hpos_part : ∑' y : ℤ, (if 0 < y then μ y else 0) =
            (intMeasure μ).real (Ioi 0) := by
          rw [intMeasure_eval_real hnn hsum measurableSet_Ioi]; congr 1; ext y; simp [Set.mem_Ioi]
        have hneg_part : ∑' y : ℤ, (if y < 0 then μ y else 0) =
            (intMeasure μ).real (Iio 0) := by
          rw [intMeasure_eval_real hnn hsum measurableSet_Iio]; congr 1; ext y; simp [Set.mem_Iio]
        have h1s : Summable (fun y : ℤ => if 0 < y then μ y else 0) :=
          Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact hnn y; exact le_rfl])
            (fun y => by split_ifs <;> [exact le_rfl; exact hnn y]) hsum
        have h2s : Summable (fun y : ℤ => if y < 0 then μ y else 0) :=
          Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact hnn y; exact le_rfl])
            (fun y => by split_ifs <;> [exact le_rfl; exact hnn y]) hsum
        have : (fun y : ℤ => if 0 < y then μ y else if y < 0 then -μ y else 0) =
            fun y => (if 0 < y then μ y else 0) - (if y < 0 then μ y else 0) := by
          ext y
          rcases lt_trichotomy y 0 with hy | rfl | hy
          · simp [hy, not_lt.2 hy.le]
          · simp
          · simp [hy, not_lt.2 hy.le]
        rw [this, h1s.tsum_sub h2s, hpos_part, hneg_part, hsym, sub_self]
      rw [hsgn_zero, mul_zero, add_zero]
    calc netIndex (intMeasure μ) 𝒳
        ≤ ∫ n, |n| ∂posM := hidx.trans (integral_mono_measure hle_m
          (Eventually.of_forall fun _ => abs_nonneg _) hpos_int)
      _ = ∑' y : ℤ, (if y = 0 then 0 else dκ_fn y) * |(y : ℝ)| :=
          intMeasure_integral hpos_nn hpos_int
      _ = ∑' y : ℤ, |(y : ℝ)| * dκ_fn y := tsum_congr fun y => by
          by_cases hy : y = 0 <;> simp [hy, mul_comm]
      _ = μ 0 := hval
  have hlow : μ 0 ≤ netIndex (intMeasure μ) 𝒳 := by
    rw [← intMeasure_atom hnn]
    exact prop_shape_index_i (intMeasure_abs_int hnn habs) hsym ⟨1, h1⟩ h0
  exact ⟨hnn, hsum, htsum_eq, hsym, hd2_neg, le_antisymm hup hlow⟩

/-- Uniform flow on `{-L, …, L}` with `𝒳 = ℤ \ {0}`:
`ι(𝒳) = (L + 1) * p = (L + 1) / (2 L + 1)`, and the threshold charge
`T(n) = τ |n| 1_{|n| > L}` locks `𝒳` at `τ = g (2L + 1) / (L + 1) < 2 g`. -/
theorem uniform_flow_exact (L : ℕ) :
    let c : ℝ := 1 / (2 * (L : ℝ) + 1)
    let μ : ℤ → ℝ := fun y => if |y| ≤ (L : ℤ) then c else 0
    let 𝒳 : Set ℝ := {x : ℝ | ∃ j : ℤ, j ≠ 0 ∧ x = (j : ℝ)}
    ∃ (hnn : ∀ y, 0 ≤ μ y) (hsum : Summable μ),
      (∑' y, μ y = 1) ∧
      (letI : IsFiniteMeasure (intMeasure μ) := intMeasure_isFinite hnn hsum
       netIndex (intMeasure μ) 𝒳 = ((L : ℝ) + 1) * μ 0) ∧
      (∀ g : ℝ, 0 < g →
        let τ : ℝ := g * (2 * (L : ℝ) + 1) / ((L : ℝ) + 1)
        τ < 2 * g ∧
        chargeUnder (fun n => |n|) τ (fun n => if (L : ℝ) < |n| then τ * |n| else 0) ∧
        netLocks (intMeasure μ) 𝒳 g (fun n => if (L : ℝ) < |n| then τ * |n| else 0)) := by
  intro c μ 𝒳
  have hc_pos : 0 < c := by positivity
  have hnn : ∀ y, 0 ≤ μ y := fun y => by dsimp [μ]; split_ifs <;> positivity
  have hsupp_eq : ∀ y : ℤ, y ∉ Finset.Icc (-(L : ℤ)) (L : ℤ) → μ y = 0 := by
    intro y hy
    simp only [Finset.mem_Icc, not_and, not_le] at hy
    have : ¬ (|y| ≤ (L : ℤ)) := by rw [abs_le]; omega
    simp [μ, this]
  have hsum : Summable μ := summable_of_ne_finset_zero hsupp_eq
  have hcard : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
    simp [Int.card_Icc]; omega
  have htsum_eq : ∑' y, μ y = 1 := by
    rw [tsum_eq_sum hsupp_eq]
    have : ∑ y ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), μ y =
        ∑ _y ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), c :=
      Finset.sum_congr rfl fun y hy => by
        simp only [Finset.mem_Icc] at hy; simp [μ, abs_le.2 hy]
    rw [this, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast; dsimp [c]; field_simp
  have habs : Summable (fun y : ℤ => |(y : ℝ)| * μ y) :=
    summable_of_ne_finset_zero (s := Finset.Icc (-(L : ℤ)) (L : ℤ)) fun y hy => by
      simp [hsupp_eq y hy]
  have h0 : (0 : ℝ) ∉ 𝒳 := by rintro ⟨j, hj, heq⟩; exact hj (by exact_mod_cast heq.symm)
  have h1 : (1 : ℝ) ∈ 𝒳 := ⟨1, by norm_num, by norm_num⟩
  have hm1 : (-1 : ℝ) ∈ 𝒳 := ⟨-1, by norm_num, by norm_num⟩
  haveI : IsFiniteMeasure (intMeasure μ) := intMeasure_isFinite hnn hsum
  haveI : ∀ x : 𝒳, IsFiniteMeasure (netP (intMeasure μ) x.1) :=
    fun _ => inferInstanceAs (IsFiniteMeasure ((intMeasure μ).map _))
  have hup : netIndex (intMeasure μ) 𝒳 ≤ ((L : ℝ) + 1) * μ 0 := by
    have hu := prop_shape_index_iii_upper hnn hsum habs h0 h1 hm1
    have htsum_pos : ∑' y : ℤ, |(y : ℝ)| * max (d2 μ y) 0 = 2 * ((L : ℝ) + 1) * c := by
      have hvan : ∀ y : ℤ, y ∉ ({((L : ℤ) + 1), -((L : ℤ) + 1)} : Finset ℤ) →
          |(y : ℝ)| * max (d2 μ y) 0 = 0 := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        have hle0 : d2 μ y ≤ 0 := by
          dsimp [d2, μ]
          by_cases hyL : |y| ≤ (L : ℤ)
          · have : (if |y + 1| ≤ (L : ℤ) then c else 0) ≤ c := by split_ifs <;> linarith
            have : (if |y - 1| ≤ (L : ℤ) then c else 0) ≤ c := by split_ifs <;> linarith
            simp only [hyL, ↓reduceIte]; linarith
          · have h1' : ¬ (|y + 1| ≤ (L : ℤ)) := by rw [abs_le] at hyL ⊢; omega
            have h2' : ¬ (|y - 1| ≤ (L : ℤ)) := by rw [abs_le] at hyL ⊢; omega
            simp [hyL, h1', h2']
        simp [max_eq_right hle0]
      rw [tsum_eq_sum hvan, Finset.sum_pair (by omega : ((L : ℤ) + 1) ≠ -((L : ℤ) + 1))]
      have hd_p : d2 μ ((L : ℤ) + 1) = c := by
        have ha : ¬ (|(L : ℤ) + 1 + 1| ≤ (L : ℤ)) := by rw [abs_le]; omega
        have hb : |(L : ℤ) + 1 - 1| ≤ (L : ℤ) := by rw [abs_le]; omega
        have hc' : ¬ (|(L : ℤ) + 1| ≤ (L : ℤ)) := by rw [abs_le]; omega
        dsimp [d2, μ]; rw [if_neg ha, if_pos hb, if_neg hc']; ring
      have hd_m : d2 μ (-((L : ℤ) + 1)) = c := by
        have ha : |-((L : ℤ) + 1) + 1| ≤ (L : ℤ) := by rw [abs_le]; omega
        have hb : ¬ (|-((L : ℤ) + 1) - 1| ≤ (L : ℤ)) := by rw [abs_le]; omega
        have hc' : ¬ (|-((L : ℤ) + 1)| ≤ (L : ℤ)) := by rw [abs_le]; omega
        dsimp [d2, μ]; rw [if_pos ha, if_neg hb, if_neg hc']; ring
      rw [hd_p, hd_m, max_eq_left hc_pos.le]
      have hposL : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      push_cast; rw [abs_of_pos hposL, abs_of_neg (by linarith : -((L : ℝ) + 1) < 0)]; ring
    have hμ0 : μ 0 = c := by simp [μ]
    rw [hμ0]; linarith
  have hlock_fn : ∀ g : ℝ, 0 < g →
      let τ : ℝ := g * (2 * (L : ℝ) + 1) / ((L : ℝ) + 1)
      τ < 2 * g ∧
      chargeUnder (fun n => |n|) τ (fun n => if (L : ℝ) < |n| then τ * |n| else 0) ∧
      netLocks (intMeasure μ) 𝒳 g (fun n => if (L : ℝ) < |n| then τ * |n| else 0) := by
    intro g hg τ
    have hτ_pos : 0 < τ := by positivity
    have hτ_lt : τ < 2 * g := by
      dsimp [τ]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 1)]; linarith
    have hcharge : chargeUnder (fun n => |n|) τ
        (fun n => if (L : ℝ) < |n| then τ * |n| else 0) := by
      refine ⟨Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
        (by fun_prop) measurable_const, fun n => ?_⟩
      dsimp only; split_ifs <;> exact ⟨by positivity, by first | exact le_rfl | positivity⟩
    have hlock : netLocks (intMeasure μ) 𝒳 g
        (fun n => if (L : ℝ) < |n| then τ * |n| else 0) := by
      intro ⟨x, j, hj, hx⟩
      subst hx
      have hT_int_Q : Integrable (fun n => if (L : ℝ) < |n| then τ * |n| else 0) (intMeasure μ) :=
        ((intMeasure_abs_int hnn habs).const_mul τ).mono' hcharge.1.aestronglyMeasurable
          (Eventually.of_forall fun n => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hcharge.2 n).1]; exact (hcharge.2 n).2)
      have hT_int_P : Integrable (fun n => if (L : ℝ) < |n| then τ * |n| else 0)
          (netP (intMeasure μ) (j : ℝ)) :=
        ((net_abs_int_P (intMeasure_abs_int hnn habs) (j : ℝ)).const_mul τ).mono'
          hcharge.1.aestronglyMeasurable
          (Eventually.of_forall fun n => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hcharge.2 n).1]; exact (hcharge.2 n).2)
      have hQ0 : ∫ n, (if (L : ℝ) < |n| then τ * |n| else 0) ∂(netQ (intMeasure μ) (j : ℝ)) = 0 := by
        rw [show netQ (intMeasure μ) (j : ℝ) = intMeasure μ from rfl,
          intMeasure_integral hnn hT_int_Q]
        have : ∀ y : ℤ, μ y * (if (L : ℝ) < |(y : ℝ)| then τ * |(y : ℝ)| else 0) = 0 := by
          intro y
          by_cases hy : |y| ≤ (L : ℤ)
          · have hle : |(y : ℝ)| ≤ (L : ℝ) := by
              rw [← Int.cast_abs]; exact_mod_cast hy
            simp [not_lt.2 hle]
          · simp [μ, hy]
        simp [this]
      have hP_eval : ∫ n, (if (L : ℝ) < |n| then τ * |n| else 0) ∂(netP (intMeasure μ) (j : ℝ)) =
          ∑ y ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            c * (if (L : ℝ) < |(y : ℝ) + (j : ℝ)| then τ * |(y : ℝ) + (j : ℝ)| else 0) := by
        rw [net_integral_P hcharge.1,
          intMeasure_integral hnn (T := fun u => if (L : ℝ) < |u + (j : ℝ)| then τ * |u + (j : ℝ)| else 0)
            ((integrable_map_measure (by fun_prop) (by fun_prop)).1 hT_int_P),
          tsum_eq_sum (s := Finset.Icc (-(L : ℤ)) (L : ℤ)) (fun y hy => by simp [hsupp_eq y hy])]
        refine Finset.sum_congr rfl fun y hy => ?_
        simp only [Finset.mem_Icc] at hy; simp [μ, abs_le.2 hy]
      rw [hQ0, sub_zero, hP_eval]
      change g * |(j : ℝ)| ≤ ∑ y ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        c * (if (L : ℝ) < |(y : ℝ) + (j : ℝ)| then τ * |(y : ℝ) + (j : ℝ)| else 0)
      suffices hpos_case : ∀ k : ℕ, 0 < k →
          g * (k : ℝ) ≤ ∑ y ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            c * (if (L : ℝ) < |(y : ℝ) + (k : ℝ)| then τ * |(y : ℝ) + (k : ℝ)| else 0) by
        rcases lt_or_gt_of_ne hj with hneg | hpos
        · have hk : 0 < (-j).toNat := by omega
          have hjk : (j : ℝ) = -((-j).toNat : ℝ) := by
            have : j = -((-j).toNat : ℤ) := by omega
            exact_mod_cast this
          rw [hjk, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
          refine (hpos_case (-j).toNat hk).trans_eq ?_
          refine Finset.sum_bij (fun y _ => -y) ?_ ?_ ?_ ?_
          · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
          · intro y₁ _ y₂ _ h; omega
          · intro y hy; exact ⟨-y, by simp only [Finset.mem_Icc] at hy ⊢; omega, by omega⟩
          · intro y _
            congr 1; push_cast
            have habs_eq : |((y : ℝ)) + ((-j).toNat : ℝ)| = |(-(y : ℝ)) + -((-j).toNat : ℝ)| := by
              rw [← abs_neg ((y : ℝ) + ((-j).toNat : ℝ))]; ring_nf
            simp only [habs_eq]
        · have hk : 0 < j.toNat := by omega
          have hjk : (j : ℝ) = (j.toNat : ℝ) := by
            have : j = (j.toNat : ℤ) := by omega
            exact_mod_cast this
          rw [hjk, abs_of_nonneg (Nat.cast_nonneg _)]
          exact hpos_case j.toNat hk
      intro k _hk
      have hτc : τ * c * ((L : ℝ) + 1) = g := by dsimp [τ, c]; field_simp
      by_cases hk_le : k ≤ 2 * L + 1
      · let S : Finset ℤ := Finset.Icc ((L : ℤ) - k + 1) (L : ℤ)
        have hS_sub : S ⊆ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
          intro y hy; simp only [S, Finset.mem_Icc] at hy ⊢; omega
        have hS_card : S.card = k := by simp [S, Int.card_Icc]
        calc g * (k : ℝ) = ∑ _y ∈ S, c * (τ * ((L : ℝ) + 1)) := by
              rw [Finset.sum_const, hS_card, nsmul_eq_mul, ← hτc]; ring
          _ ≤ ∑ y ∈ S, c * (if (L : ℝ) < |(y : ℝ) + (k : ℝ)| then τ * |(y : ℝ) + (k : ℝ)| else 0) := by
              refine Finset.sum_le_sum fun y hy => ?_
              simp only [S, Finset.mem_Icc] at hy
              have hge : (L : ℝ) + 1 ≤ (y : ℝ) + (k : ℝ) := by
                exact_mod_cast (by omega : (L : ℤ) + 1 ≤ y + (k : ℤ))
              have habs_eq : |(y : ℝ) + (k : ℝ)| = (y : ℝ) + (k : ℝ) :=
                abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) L])
              have hgt : (L : ℝ) < |(y : ℝ) + (k : ℝ)| := by linarith
              simp only [hgt, ↓reduceIte]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le) hc_pos.le
          _ ≤ ∑ y ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
                c * (if (L : ℝ) < |(y : ℝ) + (k : ℝ)| then τ * |(y : ℝ) + (k : ℝ)| else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => by split_ifs <;> positivity
      · have hall : ∑ y ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            c * (if (L : ℝ) < |(y : ℝ) + (k : ℝ)| then τ * |(y : ℝ) + (k : ℝ)| else 0) = τ * (k : ℝ) := by
          have : ∀ y ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              c * (if (L : ℝ) < |(y : ℝ) + (k : ℝ)| then τ * |(y : ℝ) + (k : ℝ)| else 0) =
                c * (τ * ((y : ℝ) + (k : ℝ))) := by
            intro y hy; simp only [Finset.mem_Icc] at hy
            have hge : (L : ℝ) + 1 ≤ (y : ℝ) + (k : ℝ) := by
              exact_mod_cast (by omega : (L : ℤ) + 1 ≤ y + (k : ℤ))
            have habs_eq : |(y : ℝ) + (k : ℝ)| = (y : ℝ) + (k : ℝ) :=
              abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) L])
            have hgt : (L : ℝ) < (y : ℝ) + (k : ℝ) := by linarith
            simp [habs_eq, hgt]
          rw [Finset.sum_congr rfl this]
          have hsum_y : ∑ y ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (y : ℝ) = 0 := by
            have hbij : ∑ y ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (y : ℝ) =
                ∑ y ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), -(y : ℝ) := by
              refine Finset.sum_bij (fun y _ => -y) ?_ ?_ ?_ ?_
              · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
              · intro y₁ _ y₂ _ h; omega
              · intro y hy; exact ⟨-y, by simp only [Finset.mem_Icc] at hy ⊢; omega, by omega⟩
              · intro y _; simp
            rw [Finset.sum_neg_distrib] at hbij; linarith
          have hsplit : ∑ y ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), c * (τ * ((y : ℝ) + (k : ℝ))) =
              c * τ * (∑ y ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (y : ℝ)) +
              c * τ * (k : ℝ) * ((Finset.Icc (-(L : ℤ)) (L : ℤ)).card : ℝ) := by
            have hre : ∀ y ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
                c * (τ * ((y : ℝ) + (k : ℝ))) = c * τ * (y : ℝ) + c * τ * (k : ℝ) := fun _ _ => by ring
            rw [Finset.sum_congr rfl hre, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_const, nsmul_eq_mul]
            ring
          rw [hsplit, hsum_y, mul_zero, zero_add, hcard]
          push_cast; dsimp [c]; field_simp
        rw [hall]
        have hg_le_τ : g ≤ τ := by
          dsimp [τ]; rw [le_div_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 1)]
          nlinarith [hg, Nat.cast_nonneg (α := ℝ) L]
        exact mul_le_mul_of_nonneg_right hg_le_τ (Nat.cast_nonneg k)
    exact ⟨hτ_lt, hcharge, hlock⟩
  have hlow : ((L : ℝ) + 1) * μ 0 ≤ netIndex (intMeasure μ) 𝒳 := by
    haveI : Nonempty 𝒳 := ⟨⟨1, h1⟩⟩
    obtain ⟨_, hcharge, hlock⟩ := hlock_fn 1 one_pos
    have hge := lem_lock_see_a (fun x : 𝒳 => netP (intMeasure μ) x.1)
      (fun x : 𝒳 => netQ (intMeasure μ) x.1) (netM_pos h0) (fun n => abs_nonneg n)
      (fun x => net_abs_int_P (intMeasure_abs_int hnn habs) x.1)
      (fun _ => intMeasure_abs_int hnn habs)
      (by positivity : 0 ≤ (1 : ℝ) * (2 * (L : ℝ) + 1) / ((L : ℝ) + 1)) hcharge hlock
    have hμ0 : μ 0 = c := by simp [μ]
    rw [hμ0]; dsimp [c]
    have hmul : (1 * (2 * (L : ℝ) + 1) / ((L : ℝ) + 1)) * (((L : ℝ) + 1) * (1 / (2 * (L : ℝ) + 1))) = 1 := by
      field_simp
    have hτpos : 0 < 1 * (2 * (L : ℝ) + 1) / ((L : ℝ) + 1) := by positivity
    have hge' : 1 ≤ (1 * (2 * (L : ℝ) + 1) / ((L : ℝ) + 1)) * netIndex (intMeasure μ) 𝒳 := hge
    nlinarith
  exact ⟨hnn, hsum, htsum_eq, le_antisymm hup hlow, hlock_fn⟩

/-! ## Section 6: Part (iv) — Exact Gaussian constants & large-lots bound -/

/-- Standard normal density `φ(z) = (1/√(2π)) exp(-z²/2)`. -/
noncomputable def stdNormalPDF (z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)

lemma stdNormalPDF_pos (z : ℝ) : 0 < stdNormalPDF z := by
  dsimp [stdNormalPDF]; positivity

lemma stdNormalPDF_zero : stdNormalPDF 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  simp [stdNormalPDF]

lemma stdNormalPDF_one : stdNormalPDF 1 = Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi) := by
  simp [stdNormalPDF, div_eq_mul_inv, mul_comm]

/-- The asymptotic shape-gain ratio `2 φ(1) / φ(0) = 2 e^{-1/2}`. -/
theorem shape_index_limit_ratio :
    2 * stdNormalPDF 1 / stdNormalPDF 0 = 2 * Real.exp (-(1 / 2 : ℝ)) := by
  have hpi : 0 < Real.sqrt (2 * Real.pi) := by positivity
  rw [stdNormalPDF_one, stdNormalPDF_zero]; field_simp

lemma stdNormalPDF_deriv (z : ℝ) :
    HasDerivAt stdNormalPDF (-z * stdNormalPDF z) z := by
  change HasDerivAt (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
    (-z * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2))) z
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-z) z := by
    convert (hasDerivAt_pow 2 z).neg.div_const 2 using 1; ring
  convert h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1; ring

/-- Second derivative identity `φ''(z) = (z² - 1) φ(z)`. -/
theorem stdNormalPDF_deriv2 (z : ℝ) :
    HasDerivAt (fun x => -x * stdNormalPDF x) ((z ^ 2 - 1) * stdNormalPDF z) z := by
  have h : HasDerivAt (fun x => (-x) * stdNormalPDF x)
      ((-1) * stdNormalPDF z + (-z) * (-z * stdNormalPDF z)) z :=
    (hasDerivAt_id z).neg.mul (stdNormalPDF_deriv z)
  convert h using 1; ring

/-- Exact Step 2 limit integral from `S-prop:shape_index(iv)`:
`(1/2) ∫ z : ℝ, |z| (φ''(z))_+ dz = 2 φ(1)`. -/
theorem integral_pos_part_phi_pp :
    (1 / 2 : ℝ) * ∫ z : ℝ, |z| * max ((z ^ 2 - 1) * stdNormalPDF z) 0 = 2 * stdNormalPDF 1 := by
  let F : ℝ → ℝ := fun z => -z ^ 2 * stdNormalPDF z - stdNormalPDF z
  have hF_deriv : ∀ z : ℝ, HasDerivAt F (z * (z ^ 2 - 1) * stdNormalPDF z) z := by
    intro z
    have h1 := ((hasDerivAt_pow 2 z).neg).mul (stdNormalPDF_deriv z)
    have h2 := stdNormalPDF_deriv z
    convert h1.sub h2 using 1
    dsimp [F]; ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ => z ^ 2 * Real.exp (-z ^ 2 / 2)) atTop (𝓝 0) := by
      have ht := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hcomp := ht.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const
        (by norm_num : (0 : ℝ) < 2))
      have h2 := hcomp.const_mul 2
      simp only [mul_zero] at h2
      refine h2.congr fun z => by simp [pow_one, neg_div]; ring
    have h2 : Tendsto (fun z : ℝ => Real.exp (-z ^ 2 / 2)) atTop (𝓝 0) := by
      have heq : (fun z : ℝ => Real.exp (-z ^ 2 / 2)) = fun z => Real.exp (-(z ^ 2 / 2)) := by
        ext z; congr 1; ring
      rw [heq]
      exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)))
    have h3 : Tendsto (fun z : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
        (-(z ^ 2 * Real.exp (-z ^ 2 / 2)) - Real.exp (-z ^ 2 / 2))) atTop (𝓝 0) := by
      simpa using (h1.neg.sub h2).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    refine h3.congr fun z => by dsimp [F, stdNormalPDF]; ring
  have hIoi : ∫ z in Ioi (1 : ℝ), z * (z ^ 2 - 1) * stdNormalPDF z = 2 * stdNormalPDF 1 := by
    have hnn : ∀ z ∈ Ioi (1 : ℝ), 0 ≤ z * (z ^ 2 - 1) * stdNormalPDF z := by
      intro z hz; simp only [mem_Ioi] at hz
      exact mul_nonneg (mul_nonneg (by linarith) (by nlinarith)) (stdNormalPDF_pos z).le
    have := integral_Ioi_of_hasDerivAt_of_nonneg' (fun z _ => hF_deriv z) hnn hF_lim
    rw [this]; dsimp [F]; ring
  have heven : ∀ z : ℝ, |-z| * max (((-z) ^ 2 - 1) * stdNormalPDF (-z)) 0 =
      |z| * max ((z ^ 2 - 1) * stdNormalPDF z) 0 := by intro z; simp [stdNormalPDF]
  have hzero_mid : ∀ z ∈ Icc (-1 : ℝ) 1, |z| * max ((z ^ 2 - 1) * stdNormalPDF z) 0 = 0 := by
    intro z hz; simp only [mem_Icc] at hz
    have hmul : (z ^ 2 - 1) * stdNormalPDF z ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (stdNormalPDF_pos z).le
    simp [max_eq_right hmul]
  have hIoi_eq : ∫ z in Ioi (1 : ℝ), |z| * max ((z ^ 2 - 1) * stdNormalPDF z) 0 =
      2 * stdNormalPDF 1 := by
    rw [← hIoi]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    simp only [mem_Ioi] at hz
    rw [abs_of_pos (by linarith), max_eq_left (mul_nonneg (by nlinarith) (stdNormalPDF_pos z).le)]
    ring
  have hIio_eq : ∫ z in Iio (-1 : ℝ), |z| * max ((z ^ 2 - 1) * stdNormalPDF z) 0 =
      2 * stdNormalPDF 1 := by
    rw [← hIoi_eq]
    have hneg_eq : ∫ z in Iio (-1 : ℝ), |z| * max ((z ^ 2 - 1) * stdNormalPDF z) 0 =
        ∫ z in Ioi (1 : ℝ), |-z| * max (((-z) ^ 2 - 1) * stdNormalPDF (-z)) 0 := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← integral_neg_eq_self]
      congr 1; ext z
      by_cases hz : 1 < z
      · have hmz : -z < -1 := by linarith
        simp [Set.indicator, hz, hmz]
      · have hmz : ¬ (-z < -1) := by linarith
        simp [Set.indicator, hz, hmz]
    calc ∫ z in Iio (-1 : ℝ), |z| * max ((z ^ 2 - 1) * stdNormalPDF z) 0
        = ∫ z in Ioi (1 : ℝ), |-z| * max (((-z) ^ 2 - 1) * stdNormalPDF (-z)) 0 := hneg_eq
      _ = ∫ z in Ioi (1 : ℝ), |z| * max ((z ^ 2 - 1) * stdNormalPDF z) 0 := by
          exact setIntegral_congr_fun measurableSet_Ioi fun z _ => heven z
  have hint_pos : IntegrableOn (fun z : ℝ => |z| * max ((z ^ 2 - 1) * stdNormalPDF z) 0) (Ioi 1) := by
    have hnn : ∀ z ∈ Ioi (1 : ℝ), 0 ≤ z * (z ^ 2 - 1) * stdNormalPDF z := by
      intro z hz; simp only [mem_Ioi] at hz
      exact mul_nonneg (mul_nonneg (by linarith) (by nlinarith)) (stdNormalPDF_pos z).le
    have hi := integrableOn_Ioi_deriv_of_nonneg' (fun z _ => hF_deriv z) hnn hF_lim
    refine hi.congr_fun (fun z hz => ?_) measurableSet_Ioi
    simp only [mem_Ioi] at hz
    rw [abs_of_pos (by linarith), max_eq_left (mul_nonneg (by nlinarith) (stdNormalPDF_pos z).le)]
    ring
  have hint_neg : IntegrableOn (fun z : ℝ => |z| * max ((z ^ 2 - 1) * stdNormalPDF z) 0) (Iio (-1)) := by
    have hset : -Ioi (1 : ℝ) = Iio (-1 : ℝ) := by ext z; simp [mem_Ioi, mem_Iio]
    have hc := hint_pos.comp_neg
    rw [hset] at hc
    exact hc.congr_fun (fun z _ => heven z) measurableSet_Iio
  have hsplit : (fun z : ℝ => |z| * max ((z ^ 2 - 1) * stdNormalPDF z) 0) =
      fun z => (Iio (-1 : ℝ)).indicator (fun z => |z| * max ((z ^ 2 - 1) * stdNormalPDF z) 0) z +
        (Ioi (1 : ℝ)).indicator (fun z => |z| * max ((z ^ 2 - 1) * stdNormalPDF z) 0) z := by
    ext z
    by_cases h1 : z < -1
    · have h2 : ¬ (1 < z) := by linarith
      simp [Set.indicator, h1, h2]
    · by_cases h2 : 1 < z
      · simp [Set.indicator, h1, h2]
      · simp [Set.indicator, h1, h2, hzero_mid z ⟨by linarith, by linarith⟩]
  rw [hsplit, integral_add (hint_neg.integrable_indicator measurableSet_Iio)
      (hint_pos.integrable_indicator measurableSet_Ioi),
    integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ioi,
    hIio_eq, hIoi_eq]
  ring

/-- Large-lots inequality from Step 3 of `S-prop:shape_index(iv)`:
if `E[U] = 0`, `E[U²] = σ²` with `σ > 0`, and `T(y) = |y| 1_{|y| ≥ σ}`, then for all `j ≥ 4 σ`,
`E[T(U + j)] - E[T(U)] ≥ j - 2 σ ≥ j / 2`. -/
theorem large_lots_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ} (hU : Measurable U) (hU_int : Integrable U P)
    (hU2_int : Integrable (fun ω => U ω ^ 2) P)
    (hmean : ∫ ω, U ω ∂P = 0)
    {σ j : ℝ} (hσ : 0 < σ) (hvar : ∫ ω, U ω ^ 2 ∂P = σ ^ 2) (hj : 4 * σ ≤ j) :
    let T : ℝ → ℝ := fun y => if σ ≤ |y| then |y| else 0
    j / 2 ≤ ∫ ω, T (U ω + j) ∂P - ∫ ω, T (U ω) ∂P := by
  intro T
  have hT_meas : Measurable T :=
    Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
      continuous_abs.measurable measurable_const
  have hT_lo : ∀ y : ℝ, |y| - σ ≤ T y := by
    intro y; dsimp [T]; split_ifs with h <;> linarith
  have hT_hi : ∀ y : ℝ, T y ≤ |y| := by
    intro y; dsimp [T]; split_ifs <;> [exact le_rfl; exact abs_nonneg y]
  have hT_nn : ∀ y : ℝ, 0 ≤ T y := by
    intro y; dsimp [T]; split_ifs <;> [exact abs_nonneg y; exact le_rfl]
  have hTU_int : Integrable (fun ω => T (U ω)) P :=
    hU_int.norm.mono' (hT_meas.comp hU).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hT_nn _)]; exact hT_hi _)
  have hTUj_int : Integrable (fun ω => T (U ω + j)) P :=
    (hU_int.add (integrable_const j)).norm.mono'
      (hT_meas.comp (hU.add measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hT_nn _)]; exact hT_hi _)
  have h1 : j - σ ≤ ∫ ω, T (U ω + j) ∂P := by
    calc j - σ = ∫ ω, ((U ω + j) - σ) ∂P := by
          rw [integral_sub (f := fun ω => U ω + j) (g := fun _ => σ)
              (hU_int.add (integrable_const j)) (integrable_const σ),
            integral_add (f := U) (g := fun _ => j) hU_int (integrable_const j), hmean]
          simp
      _ ≤ ∫ ω, (|U ω + j| - σ) ∂P :=
          integral_mono ((hU_int.add (integrable_const j)).sub (integrable_const σ))
            ((hU_int.add (integrable_const j)).norm.sub (integrable_const σ))
            (fun ω => by linarith [le_abs_self (U ω + j)])
      _ ≤ ∫ ω, T (U ω + j) ∂P :=
          integral_mono ((hU_int.add (integrable_const j)).norm.sub (integrable_const σ))
            hTUj_int (fun ω => hT_lo _)
  have h2 : ∫ ω, T (U ω) ∂P ≤ σ := by
    have hcs : ∫ ω, |U ω| ∂P ≤ σ := by
      set c := ∫ ω, |U ω| ∂P with hc_def
      have hc_nn : 0 ≤ c := integral_nonneg fun ω => abs_nonneg (U ω)
      have hsq_nn : 0 ≤ ∫ ω, (|U ω| - c) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
      have hexp : ∫ ω, (|U ω| - c) ^ 2 ∂P = ∫ ω, U ω ^ 2 ∂P - c ^ 2 := by
        have hfn : (fun ω => (|U ω| - c) ^ 2) = fun ω => (U ω ^ 2 - 2 * c * |U ω|) + c ^ 2 := by
          ext ω; rw [sub_sq, sq_abs]; ring
        rw [hfn,
          integral_add (f := fun ω => U ω ^ 2 - 2 * c * |U ω|) (g := fun _ => c ^ 2)
            (hU2_int.sub (hU_int.norm.const_mul (2 * c))) (integrable_const _),
          integral_sub (f := fun ω => U ω ^ 2) (g := fun ω => 2 * c * |U ω|)
            hU2_int (hU_int.norm.const_mul (2 * c)),
          integral_const_mul]
        simp only [integral_const, probReal_univ, one_smul]
        change ∫ ω, U ω ^ 2 ∂P - 2 * c * c + c ^ 2 = ∫ ω, U ω ^ 2 ∂P - c ^ 2
        ring
      rw [hexp, hvar] at hsq_nn
      nlinarith
    exact (integral_mono hTU_int hU_int.norm (fun ω => hT_hi _)).trans hcs
  linarith

end V77ShapeIndex
