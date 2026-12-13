import PublicationRevision39b
import PublicationRevision85

/-!
# Paper 1, Revision 92a: a general population of memory rates

A population is a finite positive Borel measure `M` on `[0, b]`, `b < 1`: `M` gives the merged weight `w` as a function
of the memory rate `r`. The finite populations of the earlier revisions are the atomic measures `∑ i, w i δ_{r i}`.

* `Population`, `moment`, `stieltjes`, `tilt`, `measureTap`, `measureAR`: the objects of the manuscript for `M`.
* `atoms`: the atomic measure of a finite population; `moment_atoms`, `stieltjes_atoms`, `tilt_moment_atoms`,
  `measureTap_atoms`, `measureAR_atoms`, `tilt_stieltjes_atoms`: on atomic measures the definitions are the finite
  formulas of Revisions 33 and 40.
* bounds on the moments, on the transform and on the taps; `moment_hasSum`: `∑ k_j = S_M(1)`;
  `stieltjes_hasDerivAt`: the derivative of the transform; `measureTap_tsum`: the effective budget is the sum of the
  taps; `measureTap_zero`: the first tap is `1 + a - D` at a root.
* `finite_quadrature`: for finitely many continuous functions on `[0, b]` there is a finite population with the same
  weight and the same integrals. `uniform_transform_net`: a finite list of functions controls the transform and its
  derivative uniformly on `[f, 1]`.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal

namespace Paper1Revision92

open Paper1Revision33 Paper1Revision40

/-! ## Definitions -/

/-- A population: a finite positive Borel measure concentrated on `[0, b]`. -/
structure Population (b : ℝ) (M : Measure ℝ) : Prop where
  finite : IsFiniteMeasure M
  support : M (Icc 0 b)ᶜ = 0

/-- The kernel `k_j = ∫ r^j dM(r)`. -/
noncomputable def moment (M : Measure ℝ) (j : ℕ) : ℝ := ∫ r, r^j ∂M

/-- The Stieltjes transform `S_M(z) = ∫ 1/(z - r) dM(r)`. -/
noncomputable def stieltjes (M : Measure ℝ) (z : ℝ) : ℝ := ∫ r, 1/(z-r) ∂M

/-- The effective measure of Theorem 5.3(i): `M` with density `(D - a)/(D - r)`. -/
noncomputable def tilt (M : Measure ℝ) (D a : ℝ) : Measure ℝ :=
  M.withDensity (fun r => ENNReal.ofReal ((D-a)/(D-r)))

/-- The autoregressive taps of the pricing error in the dealer equilibrium. -/
noncomputable def measureTap (M : Measure ℝ) (D a k : ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then a/D else 0)+(k/D)*moment (tilt M D a) j

/-- The autoregressive taps at fixed impact. -/
noncomputable def measureAR (M : Measure ℝ) (a κ : ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then a else 0)+κ*moment M j

/-- The atomic measure `∑ i, w i δ_{r i}` of a finite population. -/
noncomputable def atoms {ι : Type*} (s : Finset ι) (w r : ι → ℝ) : Measure ℝ :=
  ∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (r i)

/-! ## Integrals over a population -/

theorem Population.ae_mem {b : ℝ} {M : Measure ℝ} (h : Population b M) : ∀ᵐ r ∂M, r ∈ Icc 0 b := h.support

theorem Population.integrable {b : ℝ} {M : Measure ℝ} (h : Population b M) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 b)) :
    Integrable g M := by
  have := h.finite
  have h1 := hg.integrableOn_compact (μ := M) isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem h.ae_mem] at h1

theorem Population.integral_mono {b : ℝ} {M : Measure ℝ} (h : Population b M) {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 b)) (hg' : ContinuousOn g' (Icc 0 b)) (hle : ∀ r ∈ Icc 0 b, g r ≤ g' r) :
    (∫ r, g r ∂M) ≤ ∫ r, g' r ∂M :=
  integral_mono_ae (h.integrable hg) (h.integrable hg') (h.ae_mem.mono fun r hr => hle r hr)

theorem Population.integral_congr {b : ℝ} {M : Measure ℝ} (h : Population b M) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g g' : ℝ → E} (he : ∀ r ∈ Icc 0 b, g r = g' r) : (∫ r, g r ∂M) = ∫ r, g' r ∂M :=
  integral_congr_ae (h.ae_mem.mono fun r hr => he r hr)

theorem Population.integral_nonneg {b : ℝ} {M : Measure ℝ} (h : Population b M) {g : ℝ → ℝ}
    (hg : ∀ r ∈ Icc 0 b, 0 ≤ g r) : 0 ≤ ∫ r, g r ∂M :=
  integral_nonneg_of_ae (h.ae_mem.mono fun r hr => hg r hr)

/-- `|∫ g dM| ≤ C W` when `|g| ≤ C` on `[0, b]` and the weight of `M` is at most `W`. -/
theorem Population.abs_integral_le {b : ℝ} {M : Measure ℝ} (h : Population b M) {g : ℝ → ℝ} {C W : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ r ∈ Icc 0 b, |g r| ≤ C) (hW : M.real univ ≤ W) : |∫ r, g r ∂M| ≤ C*W := by
  have := h.finite
  have h1 := norm_integral_le_of_norm_le_const (μ := M) (f := g) (C := C) (h.ae_mem.mono fun r hr => hC r hr)
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hW hC0)

theorem continuousOn_kernel (b z : ℝ) (hz : b < z) : ContinuousOn (fun r : ℝ => 1/(z-r)) (Icc 0 b) := by
  refine continuousOn_const.div (by fun_prop) fun r hr => ?_
  have := hr.2; linarith

theorem continuousOn_kernel_sq (b z : ℝ) (hz : b < z) : ContinuousOn (fun r : ℝ => 1/(z-r)^2) (Icc 0 b) := by
  refine continuousOn_const.div (by fun_prop) fun r hr => ?_
  have : 0 < z-r := by linarith [hr.2]
  positivity

theorem integral_const_mass (M : Measure ℝ) (c : ℝ) : (∫ _ : ℝ, c ∂M) = c*M.real univ := by
  rw [integral_const, smul_eq_mul, mul_comm]

/-! ## The tilt -/

theorem tilt_population {b D a : ℝ} {M : Measure ℝ} (h : Population b M) (hD : b < D) (hDa : a ≤ D) :
    Population b (tilt M D a) := by
  have := h.finite
  refine ⟨?_, withDensity_absolutelyContinuous _ _ h.support⟩
  apply isFiniteMeasure_withDensity
  have hb : ∀ᵐ r ∂M, ENNReal.ofReal ((D-a)/(D-r)) ≤ ENNReal.ofReal ((D-a)/(D-b)) := h.ae_mem.mono fun r hr =>
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith [hr.2]))
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hb)
  rw [lintegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- Integrals against the effective measure. -/
theorem integral_tilt {b D a : ℝ} {M : Measure ℝ} (h : Population b M) (hD : b < D) (hDa : a ≤ D) (g : ℝ → ℝ) :
    (∫ r, g r ∂(tilt M D a)) = ∫ r, (D-a)/(D-r)*g r ∂M := by
  unfold tilt
  rw [integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine h.integral_congr fun r hr => ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith [hr.2])), smul_eq_mul]

/-! ## Atomic populations -/

theorem atoms_population {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (b : ℝ) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) :
    Population b (atoms s w r) := by
  constructor
  · refine ⟨?_⟩
    unfold atoms
    rw [Measure.finsetSum_apply]
    refine ENNReal.sum_lt_top.mpr fun i _ => ?_
    simp
  · unfold atoms
    rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have : r i ∉ (Icc 0 b)ᶜ := fun h => h (hr i hi)
    simp only [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem this,
      smul_zero]

/-- Integrals against an atomic population are weighted sums. -/
theorem integral_atoms {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : ℝ → E) :
    (∫ x, g x ∂(atoms s w r)) = ∑ i ∈ s, w i • g (r i) := by
  unfold atoms
  rw [integral_finsetSum_measure fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i hi)]

theorem mass_atoms {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (atoms s w r).real univ = ∑ i ∈ s, w i := by
  have h := integral_atoms s w r hw (fun _ => (1:ℝ))
  simpa using h

theorem moment_atoms {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (j : ℕ) :
    moment (atoms s w r) j = kernelTap s w r j := by
  unfold moment kernelTap
  rw [integral_atoms s w r hw]; rfl

theorem stieltjes_atoms {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (z : ℝ) :
    stieltjes (atoms s w r) z = finiteStieltjes s w r z := by
  unfold stieltjes finiteStieltjes
  rw [integral_atoms s w r hw]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_one_div]

theorem tilt_moment_atoms {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (b D a : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hr : ∀ i ∈ s, r i ∈ Icc 0 b) (hD : b < D) (hDa : a ≤ D) (j : ℕ) :
    moment (tilt (atoms s w r) D a) j = ∑ i ∈ s, effectiveMass w r D a i*(r i)^j := by
  unfold moment
  rw [integral_tilt (atoms_population s w r b hr) hD hDa, integral_atoms s w r hw]
  exact Finset.sum_congr rfl fun i _ => by unfold effectiveMass; rw [smul_eq_mul]; ring

theorem tilt_stieltjes_atoms {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (b D a z : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hr : ∀ i ∈ s, r i ∈ Icc 0 b) (hD : b < D) (hDa : a ≤ D) :
    stieltjes (tilt (atoms s w r) D a) z = finiteStieltjes s (effectiveMass w r D a) r z := by
  unfold stieltjes finiteStieltjes
  rw [integral_tilt (atoms_population s w r b hr) hD hDa, integral_atoms s w r hw]
  exact Finset.sum_congr rfl fun i _ => by unfold effectiveMass; rw [smul_eq_mul]; ring

/-- On atomic populations the taps are those of Revision 33. -/
theorem measureTap_atoms {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (b D a k : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hr : ∀ i ∈ s, r i ∈ Icc 0 b) (hD : b < D) (hDa : a ≤ D) :
    measureTap (atoms s w r) D a k = populationTap s w r D a k := by
  funext j
  unfold measureTap populationTap
  rw [tilt_moment_atoms s w r b D a hw hr hD hDa]

/-- On atomic populations the taps at fixed impact are those of Revision 40. -/
theorem measureAR_atoms {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    measureAR (atoms s w r) a κ = passiveAR s w r a κ := by
  funext j
  unfold measureAR passiveAR
  rw [moment_atoms s w r hw]

/-- Groups of weight zero do not matter. -/
theorem atoms_filter_ne_zero {ι : Type*} (s : Finset ι) (w r : ι → ℝ) :
    atoms (s.filter fun i => w i ≠ 0) w r = atoms s w r := by
  unfold atoms
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [not_not.mp h, ENNReal.ofReal_zero, zero_smul]

/-- Groups with the same memory rate merge: the population depends on the total weight of each group of equal rates. -/
theorem atoms_merge {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (w r : ι → ℝ) (g : ι → κ) (ρ : κ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hg : ∀ i ∈ s, r i = ρ (g i)) :
    atoms (s.image g) (fun k => ∑ i ∈ s with g i = k, w i) ρ = atoms s w r := by
  unfold atoms
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := s.image g) (fun i hi => Finset.mem_image_of_mem g hi)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i hi => hw i (Finset.mem_filter.mp hi).1, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hi, hk⟩ := Finset.mem_filter.mp hi
  rw [hg i hi, hk]

/-! ## Bounds -/

theorem moment_nonneg {b : ℝ} {M : Measure ℝ} (h : Population b M) (j : ℕ) : 0 ≤ moment M j :=
  h.integral_nonneg fun _ hr => pow_nonneg hr.1 _

/-- `k_j ≤ W b^j`. -/
theorem moment_le {b W : ℝ} {M : Measure ℝ} (h : Population b M) (hb : 0 ≤ b) (hW : M.real univ ≤ W) (j : ℕ) :
    moment M j ≤ W*b^j := by
  have h1 := h.abs_integral_le (g := fun r => r^j) (pow_nonneg hb j) (fun r hr => by
    rw [abs_of_nonneg (pow_nonneg hr.1 _)]; exact pow_le_pow_left₀ hr.1 hr.2 _) hW
  rw [mul_comm]
  exact (le_abs_self _).trans h1

theorem moment_zero (M : Measure ℝ) : moment M 0 = M.real univ := by
  unfold moment; simp

/-- The transform is the generating function of the moments: `∑ k_j z^{-(j+1)} = S_M(z)` for `z > b`. -/
theorem moment_hasSum {b z : ℝ} {M : Measure ℝ} (h : Population b M) (hb : 0 ≤ b) (hz : b < z) :
    HasSum (fun j => moment M j/z^(j+1)) (stieltjes M z) := by
  have := h.finite
  have hz0 : 0 < z := hb.trans_lt hz
  have hq : b/z < 1 := (div_lt_one hz0).mpr hz
  have hcont (j : ℕ) : ContinuousOn (fun r : ℝ => r^j/z^(j+1)) (Icc 0 b) := by fun_prop
  have h1 : HasSum (fun j => ∫ r, r^j/z^(j+1) ∂M) (∫ r, ∑' j : ℕ, r^j/z^(j+1) ∂M) := by
    refine hasSum_integral_of_summable_integral_norm (fun j => h.integrable (hcont j)) ?_
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_)
      (((summable_geometric_of_lt_one (div_nonneg hb hz0.le) hq).mul_left (1/z)).mul_right (M.real univ))
    have h2 := h.abs_integral_le (g := fun r => ‖r^j/z^(j+1)‖) (C := 1/z*(b/z)^j) (by positivity) (fun r hr => by
      rw [abs_norm, Real.norm_of_nonneg (div_nonneg (pow_nonneg hr.1 _) (pow_nonneg hz0.le _)),
        show 1/z*(b/z)^j = b^j/z^(j+1) by rw [div_pow, pow_succ]; field_simp]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.1 hr.2 _) (pow_nonneg hz0.le _)) le_rfl
    exact (le_abs_self _).trans h2
  convert h1 using 1
  · funext j; unfold moment; rw [integral_div]
  · unfold stieltjes
    refine h.integral_congr fun r hr => ?_
    have hr1 : r/z < 1 := (div_lt_one hz0).mpr (hr.2.trans_lt hz)
    have h3 (j : ℕ) : r^j/z^(j+1) = (1/z)*(r/z)^j := by rw [div_pow, pow_succ]; field_simp
    simp_rw [h3]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg hr.1 hz0.le) hr1]
    have h4 : z-r ≠ 0 := by have := hr.2; intro h; linarith
    have h5 : 1-r/z ≠ 0 := by intro h; linarith
    field_simp

/-- `∑ k_j = S_M(1)`. -/
theorem moment_hasSum_one {b : ℝ} {M : Measure ℝ} (h : Population b M) (hb : 0 ≤ b) (hb1 : b < 1) :
    HasSum (moment M) (stieltjes M 1) := by
  simpa using moment_hasSum h hb hb1

/-- `∑_{j ≥ L} k_j ≤ W b^L/(1 - b)`. -/
theorem moment_tail {b W : ℝ} {M : Measure ℝ} (h : Population b M) (hb : 0 ≤ b) (hb1 : b < 1) (hW : M.real univ ≤ W)
    (L : ℕ) : (∑' j, moment M (L+j)) ≤ W*b^L/(1-b) := by
  have hg : Summable (fun j : ℕ => W*b^L*b^j) := (summable_geometric_of_lt_one hb hb1).mul_left _
  have hle (j : ℕ) : moment M (L+j) ≤ W*b^L*b^j :=
    (moment_le h hb hW (L+j)).trans_eq (by rw [pow_add]; ring)
  refine ((hg.of_nonneg_of_le (fun _ => moment_nonneg h _) hle).tsum_le_tsum hle hg).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hb hb1]; ring

/-- `W ≤ S_M(z) ≤ W/μ` on `[b + μ, 1]`. -/
theorem stieltjes_mass_bounds {b μ z : ℝ} {M : Measure ℝ} (h : Population b M) (hμ : 0 < μ) (hz : b+μ ≤ z)
    (hz1 : z ≤ 1) :
    M.real univ ≤ stieltjes M z ∧ stieltjes M z ≤ M.real univ/μ := by
  have := h.finite
  have hc := continuousOn_kernel b z (by linarith)
  constructor
  · have h1 := h.integral_mono (g := fun _ => 1) continuousOn_const hc fun r hr => by
      have : 0 < z-r := by linarith [hr.2]
      rw [le_div_iff₀ this]; linarith [hr.1]
    rw [integral_const_mass, one_mul] at h1
    exact h1
  · have h1 := h.integral_mono (g' := fun _ => 1/μ) hc continuousOn_const fun r hr =>
      div_le_div_of_nonneg_left zero_le_one hμ (by linarith [hr.2])
    rw [integral_const_mass] at h1
    exact h1.trans_eq (by ring)

/-- Differentiation under the integral: `S_M'(z) = -∫ 1/(z - r)² dM(r)` for `z > b`. -/
theorem stieltjes_hasDerivAt {b z : ℝ} {M : Measure ℝ} (h : Population b M) (hz : b < z) :
    HasDerivAt (stieltjes M) (∫ r, -(1/(z-r)^2) ∂M) z := by
  have := h.finite
  let e := (z-b)/2
  have he : 0 < e := by simp only [e]; linarith
  have hnhds : Ioi (b+e) ∈ 𝓝 z := Ioi_mem_nhds (by simp only [e]; linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => 1/e^2)
    (F := fun z r => 1/(z-r)) (F' := fun z r => -(1/(z-r)^2)) hnhds ?_ (h.integrable (continuousOn_kernel b z hz)) ?_ ?_
    (integrable_const _) ?_).2
  · exact Eventually.of_forall fun x => (Measurable.aestronglyMeasurable (by fun_prop))
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [h.ae_mem] with r hr x hx
    have h1 : e ≤ x-r := by have := hr.2; have : b+e < x := hx; linarith
    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ he.le h1 2)
  · filter_upwards [h.ae_mem] with r hr x hx
    have h1 : x-r ≠ 0 := by have := hr.2; have : b+e < x := hx; intro h; linarith
    have h2 := ((hasDerivAt_id' x).sub_const r).inv h1
    rw [neg_div] at h2
    have h3 : (fun x : ℝ => 1/(x-r)) = (fun x => x-r)⁻¹ := by funext y; rw [Pi.inv_apply, one_div]
    rw [h3]; exact h2

/-! ## The taps -/

theorem measureTap_nonneg {b D a k : ℝ} {M : Measure ℝ} (h : Population b M) (hb : 0 ≤ b) (hD : b < D) (ha : 0 ≤ a)
    (hDa : a ≤ D) (hk : 0 ≤ k) (j : ℕ) : 0 ≤ measureTap M D a k j := by
  have hD0 : 0 < D := hb.trans_lt hD
  unfold measureTap
  exact add_nonneg (by split <;> positivity)
    (mul_nonneg (div_nonneg hk hD0.le) (moment_nonneg (tilt_population h hD hDa) j))

/-- The effective budget is the sum of the taps. -/
theorem measureTap_hasSum {b D a k : ℝ} {M : Measure ℝ} (h : Population b M) (hb : 0 ≤ b) (hb1 : b < 1) (hD : b < D)
    (hDa : a ≤ D) : HasSum (measureTap M D a k) (a/D+(k/D)*stieltjes (tilt M D a) 1) :=
  (hasSum_ite_eq 0 (a/D)).add ((moment_hasSum_one (tilt_population h hD hDa) hb hb1).mul_left (k/D))

theorem measureTap_tsum {b D a k : ℝ} {M : Measure ℝ} (h : Population b M) (hb : 0 ≤ b) (hb1 : b < 1) (hD : b < D)
    (ha : 0 ≤ a) (hDa : a ≤ D) (hk : 0 ≤ k) :
    Summable (fun j => ‖measureTap M D a k j‖) ∧
      (∑' j, ‖measureTap M D a k j‖) = a/D+(k/D)*stieltjes (tilt M D a) 1 := by
  have h1 := measureTap_hasSum (k := k) h hb hb1 hD hDa
  simp only [Real.norm_of_nonneg (measureTap_nonneg h hb hD ha hDa hk _)]
  exact ⟨h1.summable, h1.tsum_eq⟩

theorem measureAR_nonneg {b a κ : ℝ} {M : Measure ℝ} (h : Population b M) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (j : ℕ) :
    0 ≤ measureAR M a κ j := by
  unfold measureAR
  exact add_nonneg (by split <;> positivity) (mul_nonneg hκ (moment_nonneg h j))

/-- The budget at fixed impact, `S = a + κ ∑ k_j`, is the sum of the taps. -/
theorem measureAR_tsum {b a κ : ℝ} {M : Measure ℝ} (h : Population b M) (hb : 0 ≤ b) (hb1 : b < 1) (ha : 0 ≤ a)
    (hκ : 0 ≤ κ) : Summable (fun j => ‖measureAR M a κ j‖) ∧ (∑' j, ‖measureAR M a κ j‖) = a+κ*stieltjes M 1 := by
  have h1 : HasSum (measureAR M a κ) (a+κ*stieltjes M 1) :=
    (hasSum_ite_eq 0 a).add ((moment_hasSum_one h hb hb1).mul_left κ)
  simp only [Real.norm_of_nonneg (measureAR_nonneg h ha hκ _)]
  exact ⟨h1.summable, h1.tsum_eq⟩

/-- **The first autoregressive coefficient** of the pre-cut equilibrium is `φ₀ = 1 + a - D` (Theorem 7.3(iv)). -/
theorem measureTap_zero {b D a k : ℝ} {M : Measure ℝ} (h : Population b M) (hb : 0 ≤ b) (hD : b < D) (hDa : a ≤ D)
    (hroot : D-1+k*stieltjes M D = 0) : measureTap M D a k 0 = 1+a-D := by
  have hD0 : D ≠ 0 := (hb.trans_lt hD).ne'
  have h1 : moment (tilt M D a) 0 = (D-a)*stieltjes M D := by
    unfold moment stieltjes
    rw [integral_tilt h hD hDa, ← integral_const_mul]
    refine h.integral_congr fun r _ => ?_
    rw [pow_zero]; ring
  unfold measureTap
  rw [h1, show k/D*((D-a)*stieltjes M D) = (D-a)/D*(k*stieltjes M D) by ring,
    show k*stieltjes M D = 1-D by linarith]
  simp only [ite_true]
  field_simp
  ring

/-! ## Finite populations with prescribed integrals -/

/-- In a finite-dimensional space the convex hull of a compact set is compact. -/
theorem isCompact_convexHull_of_finiteDimensional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨k0, hk0⟩
  · simp
  let d := Module.finrank ℝ E + 1
  let Δ : Set (Fin d → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hΔ : IsCompact Δ := by
    have h1 : Δ = Icc (0 : Fin d → ℝ) 1 ∩ {w | ∑ i, w i = 1} := by
      ext w
      refine ⟨fun h => ⟨⟨h.1, fun i => ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      exact (Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ i)).trans_eq h.2
    rw [h1]
    exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  let F : (Fin d → ℝ) × (Fin d → E) → E := fun p => ∑ i, p.1 i • p.2 i
  have hF : Continuous F := by fun_prop
  have hc : IsCompact (Δ ×ˢ Set.pi univ (fun _ : Fin d => K)) := hΔ.prod (isCompact_univ_pi fun _ => hK)
  have himg : convexHull ℝ K = F '' (Δ ×ˢ Set.pi univ (fun _ : Fin d => K)) := by
    apply Subset.antisymm
    · intro x hx
      rw [convexHull_eq_union] at hx
      simp only [mem_iUnion] at hx
      obtain ⟨t, htK, hta, hxt⟩ := hx
      have hcard : Fintype.card t ≤ d := hta.card_le_finrank_succ.trans (by
        have := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → E)))
        omega)
      rw [Finset.mem_convexHull'] at hxt
      obtain ⟨w, hw0, hw1, hwx⟩ := hxt
      obtain ⟨e⟩ : Nonempty (t ↪ Fin d) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
      let W : Fin d → ℝ := fun i => if h : ∃ y : t, e y = i then w h.choose else 0
      let Z : Fin d → E := fun i => if h : ∃ y : t, e y = i then h.choose else k0
      have hWe (y : t) : W (e y) = w y := by
        have h : ∃ z : t, e z = e y := ⟨y, rfl⟩
        have h2 : h.choose = y := e.injective h.choose_spec
        simp only [W, dite_eq_left h, h2]
      have hZe (y : t) : Z (e y) = y := by
        have h : ∃ z : t, e z = e y := ⟨y, rfl⟩
        have h2 : h.choose = y := e.injective h.choose_spec
        simp only [Z, dite_eq_left h, h2]
      have hW0 (i : Fin d) (h : i ∉ Set.range e) : W i = 0 := by
        have h' : ¬ ∃ z : t, e z = i := h
        simp only [W, dite_eq_right h']
      refine ⟨(W, Z), ⟨⟨fun i => ?_, ?_⟩, fun i _ => ?_⟩, ?_⟩
      · by_cases h : i ∈ Set.range e
        · obtain ⟨y, rfl⟩ := h; simp only [hWe]; exact hw0 _ y.2
        · simp only [hW0 i h, le_refl]
      · change (∑ i, W i) = 1
        rw [← hw1, ← Finset.sum_coe_sort t w]
        refine (Finset.sum_of_injOn e e.injective.injOn (by simp) (fun i _ h => hW0 i (by simpa using h))
          (fun y _ => (hWe y).symm)).symm
      · by_cases h : i ∈ Set.range e
        · obtain ⟨y, rfl⟩ := h; simp only [hZe]; exact htK y.2
        · have h' : ¬ ∃ z : t, e z = i := h
          simp only [Z, dite_eq_right h']; exact hk0
      · change (∑ i, W i • Z i) = x
        rw [← hwx, ← Finset.sum_coe_sort t (fun y => w y • y)]
        refine (Finset.sum_of_injOn e e.injective.injOn (by simp)
          (fun i _ h => by rw [hW0 i (by simpa using h), zero_smul])
          (fun y _ => by rw [hWe, hZe])).symm
    · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ K (hz i (mem_univ i)))
  rw [himg]
  exact hc.image hF

/-- **Exact finite quadrature.** For finitely many continuous functions on `[0, b]` there is a finite population in
`[0, b]` with nonnegative weights, the same total weight and the same integrals. -/
theorem finite_quadrature {b : ℝ} {M : Measure ℝ} (hM : Population b M) (G : Set (ℝ → ℝ)) (hG : G.Finite)
    (hc : ∀ g ∈ G, ContinuousOn g (Icc 0 b)) :
    ∃ (ι : Type) (_ : Fintype ι) (w r : ι → ℝ), (∀ i, 0 ≤ w i) ∧ (∀ i, r i ∈ Icc 0 b) ∧
      (∑ i, w i) = M.real univ ∧ ∀ g ∈ G, (∑ i, w i*g (r i)) = ∫ r, g r ∂M := by
  classical
  have := hM.finite
  by_cases h0 : M = 0
  · subst h0
    exact ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, by simp, by simp, by simp, by simp⟩
  have : NeZero M := ⟨h0⟩
  have : Fintype G := hG.fintype
  have hint (g : ℝ → ℝ) (hg : g ∈ G) : Integrable g M := hM.integrable (hc g hg)
  let f : ℝ → (G → ℝ) := fun r g => g.1 r
  have hf : ContinuousOn f (Icc 0 b) := continuousOn_pi.mpr fun g => hc g.1 g.2
  have hK := isCompact_convexHull_of_finiteDimensional (isCompact_Icc.image_of_continuousOn hf)
  have hfi : Integrable f M := Integrable.of_eval fun g => hint g.1 g.2
  have hmem := (convex_convexHull ℝ (f '' Icc 0 b)).average_mem hK.isClosed (f := f) (μ := M)
    (hM.ae_mem.mono fun r hr => subset_convexHull ℝ _ (mem_image_of_mem f hr)) hfi
  rw [mem_convexHull_iff_exists_fintype] at hmem
  obtain ⟨ι, hι, w, z, hw0, hw1, hz, hsum⟩ := hmem
  choose r hr hrz using hz
  have hm : M.real univ ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]
    exact ⟨by simpa using h0, measure_ne_top _ _⟩
  refine ⟨ι, hι, fun i => M.real univ*w i, r, fun i => mul_nonneg measureReal_nonneg (hw0 i), hr, ?_, ?_⟩
  · rw [← Finset.mul_sum, hw1, mul_one]
  · intro g hg
    have h1 := congrFun hsum ⟨g, hg⟩
    rw [average_eq, Pi.smul_apply, eval_integral (fun g => hint g.1 g.2), Finset.sum_apply] at h1
    simp only [Pi.smul_apply, smul_eq_mul, ← hrz] at h1
    simp only [f] at h1
    calc (∑ i, M.real univ*w i*g (r i)) = M.real univ*∑ i, w i*g (r i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [h1, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]

/-- The kernels `1/(z - r)` and `1/(z - r)²` are Lipschitz in `z`, uniformly in `r ∈ [0, b]`. -/
theorem kernel_lipschitz {b μ z y r : ℝ} (hμ : 0 < μ) (hz : b+μ ≤ z) (hz1 : z ≤ 1) (hy : b+μ ≤ y) (hy1 : y ≤ 1)
    (hr : r ∈ Icc 0 b) :
    |1/(z-r)-1/(y-r)| ≤ 2/μ^4*|z-y| ∧ |1/(z-r)^2-1/(y-r)^2| ≤ 2/μ^4*|z-y| := by
  have h1 : μ ≤ z-r := by linarith [hr.2]
  have h2 : μ ≤ y-r := by linarith [hr.2]
  have p1 := hμ.trans_le h1
  have p2 := hμ.trans_le h2
  have hb0 := hr.1.trans hr.2
  have hμ1 : μ ≤ 1 := by linarith
  have u1 : z-r ≤ 1 := by linarith [hr.1]
  have u2 : y-r ≤ 1 := by linarith [hr.1]
  have hprod : μ^2 ≤ (z-r)*(y-r) := by nlinarith
  have hp : 0 < (z-r)*(y-r) := mul_pos p1 p2
  constructor
  · rw [show 1/(z-r)-1/(y-r) = (y-z)/((z-r)*(y-r)) by field_simp; ring, abs_div, abs_of_pos hp, abs_sub_comm y z,
      div_mul_eq_mul_div, mul_comm 2]
    have h3 : μ^4 ≤ (z-r)*(y-r) := by
      have : μ^4 ≤ μ^2 := pow_le_pow_of_le_one hμ.le hμ1 (by norm_num)
      linarith
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) h3).trans
      (div_le_div_of_nonneg_right (by linarith [abs_nonneg (z-y)]) (by positivity))
  · rw [show 1/(z-r)^2-1/(y-r)^2 = (y-z)*((z-r)+(y-r))/((z-r)*(y-r))^2 by field_simp; ring, abs_div,
      abs_of_pos (pow_pos hp 2), abs_mul, abs_sub_comm y z, abs_of_pos (add_pos p1 p2), div_mul_eq_mul_div, mul_comm 2]
    have h3 : μ^4 ≤ ((z-r)*(y-r))^2 := by
      calc μ^4 = (μ^2)^2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hprod 2
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) (by positivity) h3

/-- **A finite list of functions controls the transform and its derivative on `[b + μ, 1]`.** Two populations with
weight at most `W` and the same integrals of the functions in the list have transforms and derivatives of the transform
within `ε` of each other at every `z ∈ [b + μ, 1]`. -/
theorem uniform_transform_net (b μ W ε : ℝ) (hμ : 0 < μ) (hW : 0 ≤ W) (hε : 0 < ε) :
    ∃ G : Set (ℝ → ℝ), G.Finite ∧ (∀ g ∈ G, ContinuousOn g (Icc 0 b)) ∧
      ∀ M N : Measure ℝ, Population b M → Population b N → M.real univ ≤ W → N.real univ ≤ W →
        (∀ g ∈ G, (∫ r, g r ∂M) = ∫ r, g r ∂N) →
        ∀ z ∈ Icc (b+μ) 1, |stieltjes M z-stieltjes N z| ≤ ε ∧
          |(∫ r, 1/(z-r)^2 ∂M)-∫ r, 1/(z-r)^2 ∂N| ≤ ε := by
  let η := ε*μ^4/(4*(W+1))
  have hη : 0 < η := by positivity
  obtain ⟨t, htK, htf, hcov⟩ := (isCompact_Icc (a := b+μ) (b := (1:ℝ))).finite_cover_balls hη
  let G : Set (ℝ → ℝ) := (fun y : ℝ => fun r : ℝ => 1/(y-r)) '' t ∪ (fun y : ℝ => fun r : ℝ => 1/(y-r)^2) '' t
  refine ⟨G, (htf.image _).union (htf.image _), ?_, ?_⟩
  · rintro g (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact continuousOn_kernel b y (by linarith [(htK hy).1])
    · exact continuousOn_kernel_sq b y (by linarith [(htK hy).1])
  · intro M N hM hN hMW hNW hG z hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (hcov hz)
    rw [Metric.mem_ball, Real.dist_eq] at hzy
    have hyK := htK hy
    have hL : 2/μ^4*|z-y| ≤ 2/μ^4*η := mul_le_mul_of_nonneg_left hzy.le (by positivity)
    have hfin : 2/μ^4*η*W ≤ ε/2 := by
      have : 2/μ^4*η*W = ε/2*(W/(W+1)) := by simp only [η]; field_simp; ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    have key (q : ℝ → ℝ → ℝ) (hq : ∀ x ∈ Icc (b+μ) 1, ContinuousOn (q x) (Icc 0 b))
        (hlip : ∀ r ∈ Icc 0 b, |q z r-q y r| ≤ 2/μ^4*|z-y|) (heq : (∫ r, q y r ∂M) = ∫ r, q y r ∂N) :
        |(∫ r, q z r ∂M)-∫ r, q z r ∂N| ≤ ε := by
      have hb (Q : Measure ℝ) (hQ : Population b Q) (hQW : Q.real univ ≤ W) :
          |(∫ r, q z r ∂Q)-∫ r, q y r ∂Q| ≤ ε/2 := by
        rw [← integral_sub (hQ.integrable (hq z hz)) (hQ.integrable (hq y hyK))]
        exact (hQ.abs_integral_le (by positivity) (fun r hr => (hlip r hr).trans hL) hQW).trans hfin
      have h1 := hb M hM hMW
      have h2 := hb N hN hNW
      rw [heq] at h1
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    constructor
    · exact key (fun x r => 1/(x-r)) (fun x hx => continuousOn_kernel b x (by linarith [hx.1]))
        (fun r hr => (kernel_lipschitz hμ hz.1 hz.2 hyK.1 hyK.2 hr).1) (hG _ (Or.inl ⟨y, hy, rfl⟩))
    · exact key (fun x r => 1/(x-r)^2) (fun x hx => continuousOn_kernel_sq b x (by linarith [hx.1]))
        (fun r hr => (kernel_lipschitz hμ hz.1 hz.2 hyK.1 hyK.2 hr).2) (hG _ (Or.inr ⟨y, hy, rfl⟩))

end Paper1Revision92
