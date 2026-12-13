import PublicationRevision95g1

/-!
# Paper 1, Revision 95G, part 2: the law of the pricing error of a dealer equilibrium

For Proposition T21.1(iii). An economy has the dealer primitives `(ā, A, σ_F, σ_ξ)`, positive groups with memory rates
in `(0, 1)` and possibly a group of memory zero.

* `Economy`, `Economy.Admissible`, `Economy.IsPrincipal θ z`: the largest root of `F(·; θ)`; `Economy.tap`,
  `Economy.innov`: the autoregressive coefficients and the innovation standard deviation of the pricing error;
  `Economy.massZero`, `Economy.atom`: the mass at memory zero and the atoms; `Economy.budget`: the effective budget.
* `varrho_facts`: `ϱ = σ_F/σ_e > 1` and `d + √(d² - s) = 2 d ϱ²/(1 + ϱ²)`.
* `dealer_eq_cutGap`: the dealer equation at any cut as the equation of part 1; `cutData`.
* `isPrincipal_iff_cutRoot`, `principal_iff_slope`, `budget_eq_shortfall`.
-/

open Set Filter
open scoped BigOperators Topology

namespace Paper1Revision95G

open CurrentMM (p1KappaMinus p1SM p1PostBudgetFn p1_kappaMinus_pos)
open Paper1Revision88 (Primitives kappaLow loopBudget)
open Paper1Revision90 (postCutF LargestRoot dealerFloor budget_at_root)
open Paper1Revision33 (effectiveMass populationTap)

/-- Dealer primitives `(ā, A, σ_F, σ_ξ)`, the weight `w₀` of memory zero, and groups `(w_i, r_i)`. -/
structure Economy (K : ℕ) where
  a : ℝ
  A : ℝ
  sF : ℝ
  sX : ℝ
  w0 : ℝ
  w : Fin K → ℝ
  r : Fin K → ℝ

namespace Economy

variable {K : ℕ} (E : Economy K)

/-- All weights, memory zero first. -/
def weights : Fin (K+1) → ℝ := Fin.cons E.w0 E.w

/-- All memory rates, memory zero first. -/
def rates : Fin (K+1) → ℝ := Fin.cons 0 E.r

/-- The transform `S_M`. -/
noncomputable def S (z : ℝ) : ℝ := p1SM Finset.univ E.weights E.rates z

/-- `max(D_min, max r_i)`. -/
noncomputable def low : ℝ := max (dealerFloor E.a E.A E.sF E.sX) (⨆ i, E.r i)

/-- Admissible dealer primitives (Revision 88), at least one group with positive memory, weights positive there and
nonnegative at memory zero, rates below one. -/
structure Admissible : Prop where
  prim : Primitives E.a E.A E.sF E.sX
  K0 : 0 < K
  w0 : 0 ≤ E.w0
  wpos : ∀ i, 0 < E.w i
  r0 : ∀ i, 0 < E.r i
  r1 : ∀ i, E.r i < 1

/-- The dealer equation `F(z; θ) = z - 1 + θ κ_-(z) S_M(z)`. -/
noncomputable def F (θ z : ℝ) : ℝ := postCutF E.a E.A E.sF E.sX θ E.S z

/-- `z` is a root of `F(·; θ)` on `(max(D_min, max r_i), 1]`. -/
def IsRoot (θ z : ℝ) : Prop := E.low < z ∧ z ≤ 1 ∧ E.F θ z = 0

/-- `z` is the principal root: the largest one. -/
def IsPrincipal (θ z : ℝ) : Prop := LargestRoot E.a E.A E.sF E.sX θ E.low E.S z

/-- The impact at `D`. -/
noncomputable def impact (D : ℝ) : ℝ := kappaLow E.a E.A E.sF E.sX D

/-- The autoregressive coefficients `φ_j` of the pricing error in the equilibrium with root `D` (Revision 33). -/
noncomputable def tap (D : ℝ) (j : ℕ) : ℝ := populationTap Finset.univ E.weights E.rates D E.a (E.impact D) j

/-- The innovation standard deviation `σ_e = (κ/D) σ_ξ`. -/
noncomputable def innov (D : ℝ) : ℝ := E.impact D/D*E.sX

/-- The mass at memory zero, `a' = ā/D + (κ/D) w₀ (D - ā)/D`. -/
noncomputable def massZero (D : ℝ) : ℝ := E.a/D+E.impact D/D*(E.w0*(D-E.a)/D)

/-- The atoms `c_i = (κ/D) w_i (D - ā)/(D - r_i)`. -/
noncomputable def atom (D : ℝ) (i : Fin K) : ℝ := E.impact D/D*(E.w i*(D-E.a)/(D-E.r i))

/-- The budget of the reduced form of the post-cut equilibrium with root `z`: weights `θ w`, impact `κ_-(z)`. -/
noncomputable def budget (θ z : ℝ) : ℝ :=
  loopBudget (E.a/z) (kappaLow E.a E.A E.sF E.sX z/z) (effectiveMass (fun i => θ*E.weights i) E.rates z E.a) E.rates

theorem S_eq (z : ℝ) : E.S z = E.w0/z+∑ i, E.w i/(z-E.r i) := by
  unfold S p1SM weights rates
  rw [Fin.sum_univ_succ]
  simp

/-- The coefficients are the mass at zero at lag zero plus `∑ c_i r_i^j`. -/
theorem tap_eq (D : ℝ) (j : ℕ) :
    E.tap D j = (if j = 0 then E.massZero D else 0)+∑ i, E.atom D i*E.r i^j := by
  unfold tap populationTap massZero atom weights rates effectiveMass
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, sub_zero]
  rw [mul_add, Finset.mul_sum]
  have h1 : ∀ i, E.impact D/D*(E.w i*(D-E.a)/(D-E.r i)*E.r i^j) = E.impact D/D*(E.w i*(D-E.a)/(D-E.r i))*E.r i^j :=
    fun i => by ring
  simp only [h1]
  by_cases hj : j = 0
  · subst hj; simp only [ite_true, pow_zero, mul_one]; ring
  · simp only [hj, ite_false, zero_pow hj, mul_zero, zero_add]

end Economy

/-! ## The pair `(d, ϱ)` -/

/-- `e = 2 d ϱ²/(1 + ϱ²)`. -/
noncomputable def eOf (d ϱ : ℝ) : ℝ := 2*d*ϱ^2/(1+ϱ^2)

theorem eOf_mem {d ϱ : ℝ} (hd : 0 < d) (h : 1 < ϱ) : eOf d ϱ ∈ Ioo d (2*d) := by
  unfold eOf
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    have h1 : 1 < ϱ^2 := by nlinarith
    linarith [mul_lt_mul_of_pos_left h1 hd]
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem eOf_strictMono {d ϱ ϱ' : ℝ} (hd : 0 < d) (h : 1 < ϱ) (hh : ϱ < ϱ') : eOf d ϱ < eOf d ϱ' := by
  unfold eOf
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : ϱ^2 < ϱ'^2 := by nlinarith
  nlinarith

theorem eOf_tendsto {d : ℝ} (hd : 0 < d) : Tendsto (eOf d) atTop (𝓝[<] (2*d)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h1 : Tendsto (fun ϱ : ℝ => 1+ϱ^2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    have h2 : Tendsto (fun ϱ : ℝ => 2*d-2*d*(1+ϱ^2)⁻¹) atTop (𝓝 (2*d-2*d*0)) :=
      tendsto_const_nhds.sub (h1.inv_tendsto_atTop.const_mul _)
    rw [mul_zero, sub_zero] at h2
    refine h2.congr fun ϱ => ?_
    unfold eOf
    have : 1+ϱ^2 ≠ 0 := by positivity
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop 1] with ϱ h using (eOf_mem hd h).2

/-- The slope of part 1 is the printed left side of (eq:rootslope). -/
theorem slopeAt_eq {K : ℕ} (c r : Fin K → ℝ) {φ0 a ϱ : ℝ} (hφ : φ0 < 1) (h : 1 < ϱ) :
    slopeAt c r (1-φ0) (eOf (1-φ0) ϱ) (1-φ0+a) = Paper1Revision95D.rootSlope φ0 c r a ϱ := by
  have hd : 1-φ0 ≠ 0 := by linarith
  have h1 : ϱ^2-1 ≠ 0 := by nlinarith
  have h2 : 1+ϱ^2 ≠ 0 := by positivity
  have h3 : eOf (1-φ0) ϱ-(1-φ0) = (1-φ0)*(ϱ^2-1)/(1+ϱ^2) := by unfold eOf; field_simp; ring
  unfold slopeAt Paper1Revision95D.rootSlope feedX
  rw [h3, div_div_eq_mul_div, div_eq_inv_mul (∑ i, _), ← one_div]

/-! ## The equilibrium -/

section Equilibrium

variable {K : ℕ} {E : Economy K} {D : ℝ}

/-- `e` for the economy: `d + √(d² - s)` with `d = D - ā`, `s = 4 A² σ_F² σ_ξ²`. -/
noncomputable def Economy.eVal (E : Economy K) (D : ℝ) : ℝ :=
  (D-E.a)+Real.sqrt ((D-E.a)^2-4*E.A^2*E.sF^2*E.sX^2)

theorem root_basic (h : E.Admissible) (hD : E.low < D) :
    0 < D-E.a ∧ 0 < D ∧ (∀ i, E.r i < D) ∧ D-E.a < E.eVal D ∧ E.eVal D < 2*(D-E.a) ∧
      E.eVal D*(2*(D-E.a)-E.eVal D) = 4*E.A^2*E.sF^2*E.sX^2 ∧ 0 < E.impact D/D := by
  have hp := h.prim
  have h1 : E.a+2*E.A*E.sF*E.sX < D := (le_max_left _ _).trans_lt hD
  have hA := hp.A0
  have hF := hp.F0
  have hX := hp.X0
  have hpos : 0 < 2*E.A*E.sF*E.sX := by positivity
  have hd : 0 < D-E.a := by linarith
  have hD0 : 0 < D := by linarith [hp.a0]
  have hs : 0 < 4*E.A^2*E.sF^2*E.sX^2 := by positivity
  have hlt : 4*E.A^2*E.sF^2*E.sX^2 < (D-E.a)^2 := by
    have : 4*E.A^2*E.sF^2*E.sX^2 = (2*E.A*E.sF*E.sX)^2 := by ring
    rw [this]; exact pow_lt_pow_left₀ (by linarith) hpos.le two_ne_zero
  have hq := Real.sq_sqrt (by linarith : 0 ≤ (D-E.a)^2-4*E.A^2*E.sF^2*E.sX^2)
  have hq0 : 0 < Real.sqrt ((D-E.a)^2-4*E.A^2*E.sF^2*E.sX^2) := Real.sqrt_pos.mpr (by linarith)
  have hq1 : Real.sqrt ((D-E.a)^2-4*E.A^2*E.sF^2*E.sX^2) < D-E.a := by
    rw [Real.sqrt_lt' hd]; linarith
  refine ⟨hd, hD0, fun i => ?_, ?_, ?_, ?_, div_pos ?_ hD0⟩
  · exact (le_ciSup (Set.finite_range E.r).bddAbove i).trans_lt ((le_max_right _ _).trans_lt hD)
  · unfold Economy.eVal; linarith
  · unfold Economy.eVal; linarith
  · unfold Economy.eVal; linear_combination (-1:ℝ)*hq
  · exact p1_kappaMinus_pos E.a E.A _ _ D hA (pow_pos hF 2) (pow_pos hX 2) hD0 (by linarith)

/-- The impact at `z ≥ D` in terms of the impact at `D`. -/
theorem impact_ratio (h : E.Admissible) (hD : E.low < D) {z : ℝ} (hz : D ≤ z) :
    E.impact z = z*(E.impact D/D)/invRatio (D-E.a) (E.eVal D) (z-D) := by
  obtain ⟨hd, hD0, -, he1, he2, hs, -⟩ := root_basic h hD
  have hX := h.prim.X0
  have hA := h.prim.A0
  have key (z : ℝ) (hz : D ≤ z) : E.impact z =
      z*(2*E.A*E.sF^2)/((z-E.a)+Real.sqrt ((z-E.a)^2-4*E.A^2*E.sF^2*E.sX^2)) := by
    have hrad : 0 ≤ (z-E.a)^2-4*E.A^2*E.sF^2*E.sX^2 := by
      rw [← hs]
      have := rad_lower (e := E.eVal D) hd (by linarith : 0 ≤ z-D)
      rw [show D-E.a+(z-D) = z-E.a by ring] at this
      exact (sq_nonneg _).trans this
    have hq := Real.sq_sqrt hrad
    have hq0 := Real.sqrt_nonneg ((z-E.a)^2-4*E.A^2*E.sF^2*E.sX^2)
    have hden : 0 < (z-E.a)+Real.sqrt ((z-E.a)^2-4*E.A^2*E.sF^2*E.sX^2) := by linarith
    unfold Economy.impact kappaLow p1KappaMinus
    rw [div_eq_div_iff (by positivity) hden.ne']
    set q := Real.sqrt ((z-E.a)^2-4*E.A^2*E.sF^2*E.sX^2)
    linear_combination (-z)*hq
  rw [key z hz, key D le_rfl]
  unfold invRatio
  rw [hs, show D-E.a+(z-D) = z-E.a by ring]
  change _ = z*(D*(2*E.A*E.sF^2)/E.eVal D/D)/(_/E.eVal D)
  have he0 : E.eVal D ≠ 0 := by linarith
  have hden : (z-E.a)+Real.sqrt ((z-E.a)^2-4*E.A^2*E.sF^2*E.sX^2) ≠ 0 := by
    have := Real.sqrt_nonneg ((z-E.a)^2-4*E.A^2*E.sF^2*E.sX^2); linarith
  field_simp

/-- **The second primitive.** `ϱ = σ_F/σ_e` exceeds one, and `e = 2 d ϱ²/(1 + ϱ²)`. -/
theorem varrho_facts (h : E.Admissible) (hD : E.low < D) :
    0 < E.innov D ∧ 1 < E.sF/E.innov D ∧ E.eVal D = eOf (D-E.a) (E.sF/E.innov D) := by
  obtain ⟨hd, hD0, -, he1, he2, hs, hk⟩ := root_basic h hD
  have hX := h.prim.X0
  have hA := h.prim.A0
  have hF := h.prim.F0
  have hi : 0 < E.innov D := mul_pos hk hX
  have hinv : E.innov D*(2*E.A*E.sX) = 2*(D-E.a)-E.eVal D := by
    unfold Economy.innov Economy.impact kappaLow p1KappaMinus Economy.eVal
    field_simp
    ring
  have h2 : (E.innov D)^2*E.eVal D = E.sF^2*(2*(D-E.a)-E.eVal D) := by
    have hAX : (2*E.A*E.sX)^2 ≠ 0 := by positivity
    have h3 : (E.innov D)^2*(2*E.A*E.sX)^2 = (2*(D-E.a)-E.eVal D)^2 := by rw [← hinv]; ring
    have h4 : (2*E.A*E.sX)^2*((E.innov D)^2*E.eVal D-E.sF^2*(2*(D-E.a)-E.eVal D)) = 0 := by
      linear_combination E.eVal D*h3+(2*(D-E.a)-E.eVal D)*hs
    linarith [(mul_eq_zero.mp h4).resolve_left hAX]
  refine ⟨hi, ?_, ?_⟩
  · rw [one_lt_div hi]
    refine lt_of_pow_lt_pow_left₀ 2 hF.le ?_
    nlinarith [pow_pos hi 2, pow_pos hF 2]
  · unfold eOf
    rw [eq_div_iff (by positivity)]
    field_simp
    linear_combination h2

/-- The atoms and the mass at zero at a root of the pre-cut dealer equation. -/
theorem atoms_facts (h : E.Admissible) (hD : E.IsRoot 1 D) :
    (∀ i, 0 < E.atom D i) ∧ E.a ≤ E.massZero D*D ∧ D < 1 ∧ E.massZero D+∑ i, E.atom D i = 1-(D-E.a) ∧
      E.tap D 0 = 1-(D-E.a) := by
  obtain ⟨hlo, hD1, hroot⟩ := hD
  obtain ⟨hd, hD0, hr, -, -, -, hk⟩ := root_basic h hlo
  have hc (i : Fin K) : 0 < E.atom D i :=
    mul_pos hk (div_pos (mul_pos (h.wpos i) hd) (by linarith [hr i]))
  have hm : E.a ≤ E.massZero D*D := by
    have : E.massZero D*D = E.a+E.impact D/D*(E.w0*(D-E.a)) := by unfold Economy.massZero; field_simp
    rw [this]
    have := mul_nonneg hk.le (mul_nonneg h.w0 hd.le)
    linarith
  have hS : 0 < E.S D := by
    rw [E.S_eq]
    have : 0 < ∑ i, E.w i/(D-E.r i) :=
      Finset.sum_pos (fun i _ => div_pos (h.wpos i) (by linarith [hr i])) ⟨⟨0, h.K0⟩, Finset.mem_univ _⟩
    have := div_nonneg h.w0 hD0.le
    linarith
  have hroot' : D-1+E.impact D*E.S D = 0 := by
    have : E.F 1 D = D-1+E.impact D*E.S D := by unfold Economy.F postCutF Economy.impact; ring
    rwa [this] at hroot
  have hk' : 0 < E.impact D := by
    have := mul_pos hk hD0; rwa [div_mul_cancel₀ _ hD0.ne'] at this
  have hD2 : D < 1 := by linarith [mul_pos hk' hS]
  have hsum : E.massZero D+∑ i, E.atom D i = E.a/D+(D-E.a)/D*(E.impact D*E.S D) := by
    rw [E.S_eq]
    unfold Economy.massZero Economy.atom
    rw [← Finset.mul_sum]
    have : ∑ i, E.w i*(D-E.a)/(D-E.r i) = (D-E.a)*∑ i, E.w i/(D-E.r i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; field_simp; ring
  have hsum2 : E.massZero D+∑ i, E.atom D i = 1-(D-E.a) := by
    rw [hsum, show E.impact D*E.S D = 1-D by linarith]
    field_simp
    ring
  refine ⟨hc, hm, hD2, hsum2, ?_⟩
  rw [E.tap_eq]
  simpa using hsum2

/-- The transform on the right of `D` in terms of the law: `(κ/D) z S_M(z) = 1 - D - (z - D) X(z)/d`. -/
theorem transform_identity (h : E.Admissible) (hD : E.IsRoot 1 D) {z : ℝ} (hz : D ≤ z) :
    E.impact D/D*(z*E.S z) = (1-D)-(z-D)/(D-E.a)*feedX (E.atom D) E.r z := by
  obtain ⟨hd, hD0, hr, -, -, -, hk⟩ := root_basic h hD.1
  obtain ⟨-, -, -, hsum, -⟩ := atoms_facts h hD
  have hz0 : 0 < z := by linarith
  set k := E.impact D/D
  set d := D-E.a with hddef
  have h0 : k*E.w0 = (E.massZero D*D-E.a)/d := by
    have e0 : E.massZero D = E.a/D+k*(E.w0*d/D) := rfl
    rw [e0, eq_div_iff hd.ne']
    field_simp
    ring
  have hi (i : Fin K) : k*(E.w i/(z-E.r i))*z = E.atom D i*D/d-(z-D)/d*(E.atom D i*E.r i/(z-E.r i)) := by
    have e1 : D-E.r i ≠ 0 := by have := hr i; linarith
    have e2 : z-E.r i ≠ 0 := by have := hr i; linarith
    have e3 : k*E.w i = E.atom D i*(D-E.r i)/d := by
      have e0 : E.atom D i = k*(E.w i*d/(D-E.r i)) := rfl
      rw [e0]; field_simp
    rw [show k*(E.w i/(z-E.r i))*z = (k*E.w i)*z/(z-E.r i) by ring, e3]
    field_simp
    ring
  rw [E.S_eq]
  have e4 : k*(z*(E.w0/z+∑ i, E.w i/(z-E.r i))) = k*E.w0+∑ i, k*(E.w i/(z-E.r i))*z := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]; field_simp
  rw [e4, h0, Finset.sum_congr rfl fun i _ => hi i, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    ← Finset.sum_mul, show ∑ i, E.atom D i = 1-d-E.massZero D by linarith]
  unfold feedX
  have hDa : E.a = D-d := by rw [hddef]; ring
  rw [hDa]
  field_simp
  ring

/-- **The dealer equation at a cut `θ`, in terms of the law.** -/
theorem dealer_eq_cutGap (h : E.Admissible) (hD : E.IsRoot 1 D) (θ : ℝ) {z : ℝ} (hz : D ≤ z) :
    E.F θ z = cutGap (E.atom D) E.r (D-E.a) (E.eVal D) D θ (z-D)/invRatio (D-E.a) (E.eVal D) (z-D) := by
  obtain ⟨hd, hD0, -, he1, -, -, -⟩ := root_basic h hD.1
  have hk := invRatio_ge hd he1 (by linarith : 0 ≤ z-D)
  have h1 : E.F θ z = z-1+θ*E.impact z*E.S z := rfl
  rw [h1, impact_ratio h hD.1 hz]
  have h2 := transform_identity h hD hz
  unfold cutGap
  rw [show D+(z-D) = z by ring]
  have hk0 : invRatio (D-E.a) (E.eVal D) (z-D) ≠ 0 := by linarith
  set k := invRatio (D-E.a) (E.eVal D) (z-D)
  rw [eq_div_iff hk0]
  field_simp
  field_simp at h2
  linear_combination θ*h2

/-- The standing conditions of part 1 hold. -/
theorem cutData (h : E.Admissible) (hD : E.IsRoot 1 D) : CutData (E.atom D) E.r (D-E.a) D := by
  obtain ⟨hd, hD0, hr, -, -, -, hk⟩ := root_basic h hD.1
  obtain ⟨hc, -, hD1, -, -⟩ := atoms_facts h hD
  refine ⟨hd, hc, h.r0, hr, hD1, ?_⟩
  have h1 := transform_identity h hD hD1.le
  have h2 : 0 < E.S 1 := by
    rw [E.S_eq]
    have : 0 < ∑ i, E.w i/(1-E.r i) :=
      Finset.sum_pos (fun i _ => div_pos (h.wpos i) (by linarith [h.r1 i])) ⟨⟨0, h.K0⟩, Finset.mem_univ _⟩
    have := div_nonneg h.w0 zero_le_one
    linarith
  rw [one_mul] at h1
  have h3 := mul_pos hk h2
  rw [h1, show 1-D-(1-D)/(D-E.a)*feedX (E.atom D) E.r 1 = (1-D)*(1-feedX (E.atom D) E.r 1/(D-E.a)) by ring] at h3
  have h4 := (mul_pos_iff_of_pos_left (by linarith : 0 < 1-D)).mp h3
  exact (div_lt_one hd).mp (by linarith)

/-- **The post-cut principal root**, `0 < θ < 1`: `z` is the largest root of `F(·; θ)` exactly when `z - D` solves the
equation of part 1. -/
theorem isPrincipal_iff_cutRoot (h : E.Admissible) (hD : E.IsRoot 1 D) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (z : ℝ) :
    E.IsPrincipal θ z ↔ IsCutRoot (E.atom D) E.r (D-E.a) (E.eVal D) D θ (z-D) := by
  obtain ⟨hd, hD0, -, he1, he2, -, -⟩ := root_basic h hD.1
  have hdat := cutData h hD
  have hroot (z : ℝ) (hz : D < z) (hz1 : z ≤ 1) (h0 : E.F θ z = 0) :
      IsCutRoot (E.atom D) E.r (D-E.a) (E.eVal D) D θ (z-D) := by
    rw [dealer_eq_cutGap h hD θ hz.le] at h0
    have hk := invRatio_ge hd he1 (by linarith : 0 ≤ z-D)
    have h1 := (div_eq_zero_iff.mp h0).resolve_right (by linarith)
    refine ⟨⟨by linarith, lt_of_le_of_ne (by linarith) fun hh => ?_⟩, h1⟩
    rw [hh] at h1
    exact absurd h1 (hdat.cutGap_end hθ).ne'
  have hback (y : ℝ) (hy : IsCutRoot (E.atom D) E.r (D-E.a) (E.eVal D) D θ y) :
      E.low < D+y ∧ D+y ≤ 1 ∧ E.F θ (D+y) = 0 := by
    refine ⟨by linarith [hD.1, hy.1.1], by linarith [hy.1.2], ?_⟩
    rw [dealer_eq_cutGap h hD θ (by linarith [hy.1.1]), show D+y-D = y by ring, hy.2, zero_div]
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := hdat.cutRoot_exists he1 hθ hθ1
    have h1 : D+y ≤ z := hz.2 (hback y hy)
    exact hroot z (by linarith [hy.1.1]) hz.1.2.1 hz.1.2.2
  · intro hz
    have h1 := hback _ hz
    rw [show D+(z-D) = z by ring] at h1
    refine ⟨h1, fun x hx => ?_⟩
    rcases le_or_gt x D with hxD | hxD
    · linarith [hz.1.1]
    · have := cutRoot_unique hdat he1 he2.le hθ hθ1 (hroot x hxD hx.2.1 hx.2.2) hz
      linarith

/-- **The pre-cut principal root.** A root `D` of `F(·; 1)` is the largest one exactly when the slope is nonnegative. -/
theorem principal_iff_slope (h : E.Admissible) (hD : E.IsRoot 1 D) :
    E.IsPrincipal 1 D ↔ 0 ≤ slopeAt (E.atom D) E.r (D-E.a) (E.eVal D) D := by
  obtain ⟨hd, hD0, -, he1, he2, -, -⟩ := root_basic h hD.1
  have hdat := cutData h hD
  constructor
  · intro hp
    by_contra hcon
    obtain ⟨y, hy, hy0⟩ := root_of_slope_neg hdat he1 (not_le.mp hcon)
    have h1 : E.low < D+y ∧ D+y ≤ 1 ∧ E.F 1 (D+y) = 0 := by
      refine ⟨by linarith [hD.1, hy.1], by linarith [hy.2], ?_⟩
      rw [dealer_eq_cutGap h hD 1 (by linarith [hy.1]), show D+y-D = y by ring, hy0, zero_div]
    have := hp.2 h1
    linarith [hy.1]
  · intro hs
    refine ⟨hD, fun x hx => ?_⟩
    by_contra hcon
    rw [not_le] at hcon
    have h1 := hx.2.2
    change E.F 1 x = 0 at h1
    rw [dealer_eq_cutGap h hD 1 hcon.le] at h1
    have hk := invRatio_ge hd he1 (by linarith : 0 ≤ x-D)
    have h2 := noRoot_of_slope hdat he1 he2 hs (by linarith : 0 < x-D) (by linarith [hx.2.1])
    exact absurd h1 (div_pos h2 (by linarith)).ne'

/-- The slope is the derivative of the dealer equation at `D`. -/
theorem dealer_hasDerivAt (h : E.Admissible) (hD : E.IsRoot 1 D) :
    HasDerivWithinAt (E.F 1) (slopeAt (E.atom D) E.r (D-E.a) (E.eVal D) D) (Ici D) D := by
  obtain ⟨hd, hD0, -, he1, he2, -, -⟩ := root_basic h hD.1
  have hdat := cutData h hD
  have h1 := cutGap_hasDerivAt_zero hdat he1
  have h2 := invRatio_hasDerivAt_zero hd he1
  have hz := invRatio_zero hd he1
  have h3 := h1.div h2 (by rw [hz]; exact one_ne_zero)
  have h0 : cutGap (E.atom D) E.r (D-E.a) (E.eVal D) D 1 0 = 0 := by unfold cutGap; rw [hz]; ring
  rw [hz, h0] at h3
  have h4 : HasDerivAt (fun z => (cutGap (E.atom D) E.r (D-E.a) (E.eVal D) D 1/invRatio (D-E.a) (E.eVal D)) (z-D))
      (slopeAt (E.atom D) E.r (D-E.a) (E.eVal D) D) D := by
    have h5 := HasDerivAt.comp_sub_const D D (by rw [sub_self]; exact h3)
    refine h5.congr_deriv ?_
    ring
  refine h4.hasDerivWithinAt.congr (fun z hz => ?_) ?_
  · rw [dealer_eq_cutGap h hD 1 hz]; rfl
  · rw [dealer_eq_cutGap h hD 1 le_rfl]; rfl

/-- **The post-cut budget in terms of the law.** At the principal root `z` of `F(·; θ)`, `0 < θ < 1`. -/
theorem budget_eq_shortfall (h : E.Admissible) (hD : E.IsRoot 1 D) {θ z : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hz : E.IsPrincipal θ z) : E.budget θ z = 1-shortfall (E.atom D) E.r (D-E.a) D (z-D) := by
  obtain ⟨hd, hD0, hr, -, -, -, hk⟩ := root_basic h hD.1
  have hdat := cutData h hD
  have hcut := (isPrincipal_iff_cutRoot h hD hθ hθ1 z).mp hz
  have hzD : D < z := by linarith [hcut.1.1]
  have hz0 : 0 < z := by linarith
  have t1 := transform_identity h hD hzD.le
  have t2 := transform_identity h hD hdat.D1.le
  have hden := shortfall_den_pos hdat ⟨hcut.1.1.le, hcut.1.2.le⟩
  rw [show D+(z-D) = z by ring] at hden
  have hpos : 0 < E.impact D/D*(z*E.S z) := by
    rw [t1, show 1-D-(z-D)/(D-E.a)*feedX (E.atom D) E.r z =
      ((D-E.a)*(1-D)-(z-D)*feedX (E.atom D) E.r z)/(D-E.a) by field_simp]
    exact div_pos hden hd
  have hS : E.S z ≠ 0 := by
    intro h0; rw [h0] at hpos; simp at hpos
  have hb := budget_at_root h.prim (K := K+1) (w := E.weights) (r := E.rates) (θ := θ) (D := z) (by linarith)
    (fun i => by
      unfold Economy.rates
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hz0.ne
      · simpa using ((hr j).trans hzD).ne)
    (fun i => by
      unfold Economy.rates
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using (h.r1 j).ne) hS hz.1.2.2
  change E.budget θ z = _ at hb
  rw [hb]
  change 1-(1-E.a/z)*E.S 1/E.S z = _
  congr 1
  unfold shortfall
  rw [show D+(z-D) = z by ring, show D-E.a+(z-D) = z-E.a by ring]
  have hkS : E.impact D/D*E.S z ≠ 0 := mul_ne_zero hk.ne' hS
  rw [one_mul] at t2
  have e1 : (1-E.a/z)*E.S 1/E.S z = (z-E.a)*(E.impact D/D*E.S 1)/(E.impact D/D*(z*E.S z)) := by
    have hk0 := hk.ne'
    set q := E.impact D/D
    field_simp
  rw [e1, t1, t2]
  have hd0 := hd.ne'
  have hden' : (1-D)-(z-D)/(D-E.a)*feedX (E.atom D) E.r z ≠ 0 := by rw [← t1]; exact hpos.ne'
  rw [div_eq_div_iff hden' hden.ne']
  field_simp

end Equilibrium

end Paper1Revision95G
