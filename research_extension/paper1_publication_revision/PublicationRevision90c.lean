import PublicationRevision90b

/-!
# Paper 1, Revision 90c: Main Theorem 7.3(i), (ii), and finite populations in (iii)

* `main_7_3_i`: the post-cut budget at every root, `θ ∈ [0, 1]`, including the full cut.
* `main_7_3_ii`: direction of the budget, with the existence of the largest root after the smaller cut.
* `main_7_3_iii_finite`, `hardPair_form`: part (iii) for finite populations, and the pairs of Theorem 5.3(iv).
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Nat NNReal

namespace Paper1Revision90

universe u v

open CurrentMM (p1KappaMinus p1PostBudgetFn p1PostBudget p1Fcut p1SM p1ReducedBudget)
open Paper1Revision88 (Primitives kappaLow loopBudget InventoryEq HardPair)
open Paper1Revision33 (effectiveMass dealerImpact finiteStieltjes)

theorem floor_gt {a A sF sX : ℝ} (hp : Primitives a A sF sX) : a < dealerFloor a A sF sX := by
  have := hp.A0; have := hp.F0; have := hp.X0
  unfold dealerFloor
  have : 0 < 2*A*sF*sX := by positivity
  linarith

/-- The budget formula at a root, for nonnegative weights with a nonzero transform at the root and at `1`. -/
theorem budget_at_root {a A sF sX : ℝ} (hp : Primitives a A sF sX) {K : ℕ} {w r : Fin K → ℝ} {θ D : ℝ} (hDa : a < D)
    (hrD : ∀ i, r i ≠ D) (hr1 : ∀ i, r i ≠ 1) (hS : p1SM Finset.univ w r D ≠ 0)
    (hroot : postCutF a A sF sX θ (p1SM Finset.univ w r) D = 0) :
    loopBudget (a/D) (kappaLow a A sF sX D/D) (effectiveMass (fun i => θ*w i) r D a) r =
      p1PostBudgetFn (p1SM Finset.univ w r) a D := by
  have hD0 : 0 < D := hp.a0.trans_lt hDa
  have e : loopBudget (a/D) (kappaLow a A sF sX D/D) (effectiveMass (fun i => θ*w i) r D a) r =
      p1ReducedBudget Finset.univ w r a (kappaLow a A sF sX D) θ D := rfl
  rw [e]
  unfold postCutF at hroot
  by_cases h1 : D = 1
  · subst h1
    have hk : kappaLow a A sF sX 1 ≠ 0 := (CurrentMM.p1_kappaMinus_pos a A (sF^2) (sX^2) 1 hp.A0 (pow_pos hp.F0 2)
      (pow_pos hp.X0 2) one_pos hDa).ne'
    have hθ : θ = 0 := by
      rw [sub_self, zero_add] at hroot
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hroot).resolve_right hS)).resolve_right hk
    subst hθ
    unfold p1ReducedBudget p1PostBudgetFn
    rw [mul_div_assoc, div_self hS]
    simp
  · exact CurrentMM.p1_eqcut_budget Finset.univ w r a (kappaLow a A sF sX D) θ D hD0.ne' h1 (fun i _ => hrD i)
      (fun i _ => hr1 i) hS (by linarith)

/-- **Main Theorem 7.3(i).** A positive population with at least one group and memory rates in `[0, 1)`; `θ ∈ [0, 1]`;
`D` any root of `F(·; θ)` on `(max(D_min, max r_i), 1]`. The budget of the reduced form of the post-cut equilibrium
(weights `θ w_i`, impact `κ_-(D)`) is `1 - (1 - ā/D) S_M(1)/S_M(D)`; it is below one. The right side contains neither
`θ` nor the weights except through `D` and `S_M`. -/
theorem main_7_3_i {a A sF sX : ℝ} (hp : Primitives a A sF sX) {K : ℕ} (hK : 0 < K) {w r : Fin K → ℝ}
    (hw : ∀ i, 0 < w i) (hr1 : ∀ i, r i < 1) {θ D : ℝ}
    (hD : dealerFloor a A sF sX < D) (hrD : ∀ i, r i < D)
    (hroot : D-1+θ*kappaLow a A sF sX D*∑ i, w i/(D-r i) = 0) :
    loopBudget (a/D) (kappaLow a A sF sX D/D) (effectiveMass (fun i => θ*w i) r D a) r =
      1-(1-a/D)*(∑ i, w i/(1-r i))/(∑ i, w i/(D-r i)) ∧
    loopBudget (a/D) (kappaLow a A sF sX D/D) (effectiveMass (fun i => θ*w i) r D a) r < 1 := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hDa : a < D := (floor_gt hp).trans hD
  have hSD : 0 < ∑ i, w i/(D-r i) := Finset.sum_pos (fun i _ => div_pos (hw i) (sub_pos.mpr (hrD i))) hne
  have hS1 : 0 < ∑ i, w i/(1-r i) := Finset.sum_pos (fun i _ => div_pos (hw i) (sub_pos.mpr (hr1 i))) hne
  have h := budget_at_root hp hDa (fun i => (hrD i).ne) (fun i => (hr1 i).ne) hSD.ne' hroot
  have h2 : 1-(1-a/D)*(∑ i, w i/(1-r i))/(∑ i, w i/(D-r i)) < 1 := by
    have : 0 < 1-a/D := by rw [sub_pos, div_lt_one (hp.a0.trans_lt hDa)]; exact hDa
    linarith [div_pos (mul_pos this hS1) hSD]
  exact ⟨h, by rw [h]; exact h2⟩

/-- The roots of `F(·; θ)` are the post-cut low-impact equilibria: for `θ > 0` the population with weights `θ w_i`,
impact `κ_-(D)` and this `D` satisfies Main Theorem 5.1(i) (with stable dynamics). At `θ = 0` the root is `1`. -/
theorem post_cut_equilibrium {a A sF sX : ℝ} (hp : Primitives a A sF sX) {K : ℕ} {w r : Fin K → ℝ}
    (hw : ∀ i, 0 < w i) (hr0 : ∀ i, 0 ≤ r i) {θ D : ℝ} (hθ : 0 < θ)
    (hD : dealerFloor a A sF sX < D) (hrD : ∀ i, r i < D) (hroot : postCutF a A sF sX θ (p1SM Finset.univ w r) D = 0) :
    InventoryEq a A sF sX (kappaLow a A sF sX D) D (sF^2+(kappaLow a A sF sX D)^2*sX^2/D^2) (fun i => θ*w i) r := by
  refine Paper1Revision88.equilibrium_of_root hp (fun i => mul_pos hθ (hw i)) hr0 hD hrD ?_
  have : p1SM Finset.univ (fun i => θ*w i) r D = θ*p1SM Finset.univ w r D := by
    unfold p1SM; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  unfold p1Fcut
  rw [this]
  unfold postCutF kappaLow at hroot
  linarith

/-- **Main Theorem 7.3(ii).** A positive population with at least one group; `lo ≥ D_min` and `lo ≥ r_i` (in the paper
`lo = max(D_min, max r_i)`), `S = S_M`, `B(D) = 1 - (1 - ā/D) S_M(1)/S_M(D)`.

1. `B` is strictly decreasing on `(lo, 1]`.
2. For `0 ≤ θ' < θ` and any root `D` of `F(·; θ)`, `F(·; θ')` has a largest root, it lies strictly above `D`, and the
   budget there is strictly lower. With `D` the largest root at `θ` this is the claim on the principal equilibrium.
3. Near a root with `∂_D F < 0` every small enough cut leaves a root just below it with a higher budget.
4. Near a root with `∂_D F > 0` every small enough cut leaves a root just above it with a lower budget. -/
theorem main_7_3_ii {a A sF sX : ℝ} (hp : Primitives a A sF sX) {K : ℕ} (hK : 0 < K) {w r : Fin K → ℝ}
    (hw : ∀ i, 0 < w i) (hr1 : ∀ i, r i < 1) {lo : ℝ} (hlo : dealerFloor a A sF sX ≤ lo) (hrlo : ∀ i, r i ≤ lo) :
    let S := p1SM Finset.univ w r
    let B := p1PostBudgetFn S a
    StrictAntiOn B (Ioc lo 1) ∧
    (∀ θ θ' D : ℝ, 0 ≤ θ' → θ' < θ → lo < D → D ≤ 1 → postCutF a A sF sX θ S D = 0 →
      ∃ D', LargestRoot a A sF sX θ' lo S D' ∧ D < D' ∧ B D' < B D) ∧
    (∀ θ D : ℝ, lo < D → D ≤ 1 → postCutF a A sF sX θ S D = 0 → deriv (postCutF a A sF sX θ S) D < 0 →
      ∀ ε > 0, ∃ ζ > 0, ∀ θ', θ-ζ < θ' → θ' < θ →
        ∃ D', D-ε < D' ∧ D' < D ∧ postCutF a A sF sX θ' S D' = 0 ∧ B D < B D') ∧
    (∀ θ D : ℝ, lo < D → D ≤ 1 → postCutF a A sF sX θ S D = 0 → 0 < deriv (postCutF a A sF sX θ S) D →
      ∀ ε > 0, ∃ ζ > 0, ∀ θ', θ-ζ < θ' → θ' < θ →
        ∃ D', D < D' ∧ D' < D+ε ∧ postCutF a A sF sX θ' S D' = 0 ∧ B D' < B D) := by
  intro S B
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hF : 0 < sF^2 := pow_pos hp.F0 2
  have hX : 0 < sX^2 := pow_pos hp.X0 2
  have halo : a < lo := (floor_gt hp).trans_le hlo
  have hanti := CurrentMM.p1_postBudget_strictAntiOn Finset.univ hne w r (fun i _ => hw i) a lo hp.a0 halo
    (fun i _ => hrlo i) (fun i _ => hr1 i)
  have hder {θ D : ℝ} (h : deriv (postCutF a A sF sX θ S) D ≠ 0) :
      HasDerivAt (postCutF a A sF sX θ S) (deriv (postCutF a A sF sX θ S) D) D := by
    refine DifferentiableAt.hasDerivAt ?_
    by_contra hcon
    exact h (deriv_zero_of_not_differentiableAt hcon)
  refine ⟨hanti.mono Ioc_subset_Ioi_self, fun θ θ' D hθ' hlt hD hD1 hroot => ?_, fun θ D hD hD1 hroot hd => ?_,
    fun θ D hD hD1 hroot hd => ?_⟩
  · have hG (x : ℝ) (hx : x ∈ Icc D 1) : 0 < kappaLow a A sF sX x*S x := by
      have hx0 : lo < x := hD.trans_le hx.1
      refine mul_pos (CurrentMM.p1_kappaMinus_pos a A _ _ x hp.A0 hF hX (by linarith [hp.a0]) (by linarith)) ?_
      exact CurrentMM.p1_SM_pos Finset.univ hne w r (fun i _ => hw i) x fun i _ => (hrlo i).trans_lt hx0
    have hcont : ContinuousOn (postCutF a A sF sX θ' S) (Icc D 1) :=
      (continuousOn_id.sub continuousOn_const).add ((continuousOn_const.mul
        (CurrentMM.p1_kappaMinus_continuous a A (sF^2) (sX^2)).continuousOn).mul
        ((CurrentMM.p1_SM_continuousOn Finset.univ w r lo fun i _ => hrlo i).mono
          fun x hx => hD.trans_le hx.1))
    have hneg : postCutF a A sF sX θ' S D < 0 := by
      have h1 := hG D ⟨le_rfl, hD1⟩
      have e : postCutF a A sF sX θ' S D = postCutF a A sF sX θ S D-(θ-θ')*(kappaLow a A sF sX D*S D) := by
        unfold postCutF; ring
      rw [e, hroot]
      have := mul_pos (sub_pos.mpr hlt) h1
      linarith
    have hex : ∃ D', LargestRoot a A sF sX θ' lo S D' := by
      rcases hθ'.eq_or_lt with h0 | h0
      · subst h0; exact ⟨1, full_cut_exists (hD.trans_le hD1)⟩
      · have h1 : 0 < postCutF a A sF sX θ' S 1 := by
          have := mul_pos h0 (hG 1 ⟨hD1, le_rfl⟩)
          unfold postCutF; rw [sub_self, zero_add, mul_assoc]; exact this
        obtain ⟨D', hD', hz, hmax⟩ := exists_largest_root hD1 hcont hneg h1
        refine ⟨D', ⟨hD.trans hD'.1, hD'.2.le, hz⟩, fun x hx => ?_⟩
        by_contra hcon
        exact hmax x ⟨not_le.mp hcon, hx.2.1⟩ hx.2.2
    obtain ⟨D', hD'⟩ := hex
    have hno (x : ℝ) (hx : x ∈ Ioc D' 1) : p1Fcut Finset.univ w r a A (sF^2) (sX^2) θ' x ≠ 0 := fun h =>
      absurd (hD'.2 ⟨hD'.1.1.trans hx.1, hx.2, h⟩) (not_le.mpr hx.1)
    obtain ⟨h1, h2⟩ := CurrentMM.p1_eqcut_principal_cut_lowers_budget Finset.univ hne w r (fun i _ => hw i) a A (sF^2)
      (sX^2) lo θ θ' D D' hp.a0 hp.A0 hF hX halo (fun i _ => hrlo i) hθ' hlt hD hD1 hroot hno
    exact ⟨D', hD', h1, h2⟩
  · exact CurrentMM.p1_eqcut_negslope_cut_raises_budget Finset.univ hne w r (fun i _ => hw i) a A (sF^2) (sX^2) lo θ D _
      hp.a0 hp.A0 hF hX halo (fun i _ => hrlo i) hD hD1 hroot (hder hd.ne) hd
  · exact CurrentMM.p1_eqcut_posslope_cut_lowers_budget Finset.univ hne w r (fun i _ => hw i) a A (sF^2) (sX^2) lo θ D _
      hp.a0 hp.A0 hF hX halo (fun i _ => hrlo i) hD hD1 hroot (hder hd.ne') hd

/-! ### Finite populations in part (iii) -/

/-- The measure `∑ q_i δ_{x_i}`. -/
noncomputable def atoms {K : ℕ} (q x : Fin K → ℝ) : Measure ℝ := ∑ i, ENNReal.ofReal (q i) • Measure.dirac (x i)

instance {K : ℕ} (q x : Fin K → ℝ) : IsFiniteMeasure (atoms q x) := by
  refine ⟨?_⟩
  simp only [atoms, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.ofReal_lt_top

theorem integral_atoms {K : ℕ} {q x : Fin K → ℝ} (hq : ∀ i, 0 ≤ q i) (f : ℝ → ℝ) :
    ∫ r, f r ∂(atoms q x) = ∑ i, q i*f (x i) := by
  unfold atoms
  rw [integral_finsetSum_measure fun i _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hq i), smul_eq_mul]

theorem atoms_window {K : ℕ} {q x : Fin K → ℝ} {I : Set ℝ} (hI : MeasurableSet I) (hx : ∀ i, x i ∈ I) :
    atoms q x Iᶜ = 0 := by
  unfold atoms
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.dirac_apply' _ hI.compl, indicator_of_notMem (by simpa using hx i), mul_zero]

theorem atoms_mass {K : ℕ} {q x : Fin K → ℝ} (hq : ∀ i, 0 ≤ q i) : (atoms q x).real univ = ∑ i, q i := by
  have h := integral_atoms (x := x) hq (fun _ => (1:ℝ))
  simpa using h

theorem atoms_matched {K K' n : ℕ} {q x : Fin K → ℝ} {q' x' : Fin K' → ℝ} (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, 0 ≤ q' i)
    (h : ∀ m ≤ n, ∑ i, q i*x i^m = ∑ i, q' i*x' i^m) : MatchedTo n (atoms q x) (atoms q' x') := by
  intro p hp
  rw [integral_atoms hq, integral_atoms hq']
  simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin K'))]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := h m (by have := Finset.mem_range.mp hm; omega)
  calc ∑ i, q i*(p.coeff m*x i^m) = p.coeff m*∑ i, q i*x i^m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [this, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

theorem transform_atoms {K : ℕ} {q x : Fin K → ℝ} (hq : ∀ i, 0 ≤ q i) (g : ℝ → ℝ) :
    transformOf g (atoms q x) = p1SM Finset.univ (fun i => g (x i)*q i) x := by
  funext z
  unfold transformOf p1SM
  rw [integral_atoms hq]
  exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]; ring

/-- **Main Theorem 7.3(iii) for finite populations**, with the budget of the reduced form in place of the formula of
part (i). The populations are `w_i = g(r_i) q_i`, `w'_j = g(r'_j) q'_j`. The largest roots are sought on `(lo, 1]` and
`(lo', 1]`, where `lo`, `lo'` are at least `D_min` and the population's own memory rates and at most `max(D_min, r̄)`;
in the paper `lo = max(D_min, max r_i)`. -/
theorem main_7_3_iii_finite {K : ℕ} (hK : 1 ≤ K) {a A sF sX : ℝ} (hp : Primitives a A sF sX) {g : ℝ → ℝ} {α β : ℝ}
    (hαβ : α ≤ β) (hg : AnalyticOnNhd ℝ g (Icc α β)) (hgpos : ∀ u ∈ Icc α β, 0 < g u)
    {ν δ1 μ Wmin Wbar : ℝ} (hν : 0 < ν) (hδ : 0 < δ1) (hμ : 0 < μ) (hWmin : 0 < Wmin) :
    ∃ Δ₀ > 0, ∃ C > 0, ∀ rbar < 1, ∀ rc Δ : ℝ, 0 < Δ → Δ ≤ Δ₀ → Icc (rc-Δ) (rc+Δ) ⊆ Icc α β →
      Icc (rc-Δ) (rc+Δ) ⊆ Icc 0 rbar →
      ∀ {N N' : ℕ} (q r : Fin N → ℝ) (q' r' : Fin N' → ℝ), (∀ i, 0 ≤ q i) → (∀ i, 0 ≤ q' i) →
        (∀ i, r i ∈ Icc (rc-Δ) (rc+Δ)) → (∀ i, r' i ∈ Icc (rc-Δ) (rc+Δ)) →
        ∑ i, q i ∈ Icc Wmin Wbar → ∑ i, q' i ∈ Icc Wmin Wbar →
        (∀ m ≤ 2*K-2, ∑ i, q i*r i^m = ∑ i, q' i*r' i^m) →
      ∀ θ ∈ Icc (0:ℝ) 1, ∀ lo lo' Dθ : ℝ, dealerFloor a A sF sX ≤ lo → (∀ i, r i ≤ lo) →
        lo ≤ max (dealerFloor a A sF sX) rbar → dealerFloor a A sF sX ≤ lo' → (∀ i, r' i ≤ lo') →
        lo' ≤ max (dealerFloor a A sF sX) rbar →
        LargestRoot a A sF sX θ lo (p1SM Finset.univ (fun i => g (r i)*q i) r) Dθ →
        max (dealerFloor a A sF sX) rbar+μ ≤ Dθ-δ1 →
        (∀ z ∈ Icc (Dθ-δ1) 1, ν ≤ deriv (postCutF a A sF sX θ (p1SM Finset.univ (fun i => g (r i)*q i) r)) z) →
      ∃ DB, LargestRoot a A sF sX θ lo' (p1SM Finset.univ (fun i => g (r' i)*q' i) r') DB ∧
        DB ∈ Icc (Dθ-δ1) 1 ∧ |Dθ-DB| ≤ C*Δ^(2*K-1) ∧
        |loopBudget (a/Dθ) (kappaLow a A sF sX Dθ/Dθ) (effectiveMass (fun i => θ*(g (r i)*q i)) r Dθ a) r-
          loopBudget (a/DB) (kappaLow a A sF sX DB/DB) (effectiveMass (fun i => θ*(g (r' i)*q' i)) r' DB a) r'| ≤
            C*Δ^(2*K-1) := by
  obtain ⟨Δ₀, hΔ₀, C, hC, h⟩ := main_7_3_iii hK hp hαβ hg hgpos hν hδ hμ hWmin (Wbar := Wbar)
  refine ⟨Δ₀, hΔ₀, C, hC, ?_⟩
  intro rbar hrbar rc Δ hΔ hΔ0 hsub hsub0 N N' q r q' r' hq hq' hr hr' hm hm' hmom θ hθ lo lo' Dθ hl1 hl2 hl3
    hl1' hl2' hl3' hroot hgap hslope
  have h1 := h rbar hrbar rc Δ hΔ hΔ0 hsub hsub0 (atoms q r) (atoms q' r') (atoms_window measurableSet_Icc hr)
    (atoms_window measurableSet_Icc hr') (by rwa [atoms_mass hq]) (by rwa [atoms_mass hq']) (atoms_matched hq hq' hmom)
    θ hθ lo lo' Dθ hl3 hl3' (by rwa [transform_atoms hq]) hgap (by rwa [transform_atoms hq])
  rw [transform_atoms hq, transform_atoms hq'] at h1
  obtain ⟨DB, hDB, hDBm, hb1, hb2⟩ := h1
  have budget {M : ℕ} (p s : Fin M → ℝ) (l D : ℝ) (hl : dealerFloor a A sF sX ≤ l) (hsl : ∀ i, s i ≤ l)
      (hp0 : ∀ i, 0 ≤ p i) (hs : ∀ i, s i ∈ Icc (rc-Δ) (rc+Δ))
      (hmass : Wmin ≤ ∑ i, p i)
      (hD : LargestRoot a A sF sX θ l (p1SM Finset.univ (fun i => g (s i)*p i) s) D) :
      loopBudget (a/D) (kappaLow a A sF sX D/D) (effectiveMass (fun i => θ*(g (s i)*p i)) s D a) s =
        p1PostBudgetFn (p1SM Finset.univ (fun i => g (s i)*p i) s) a D := by
    have hlt := hl.trans_lt hD.1.1
    have hsD (i : Fin M) : s i < D := (hsl i).trans_lt hD.1.1
    refine budget_at_root hp ((floor_gt hp).trans hlt) (fun i => (hsD i).ne)
      (fun i => ((hsub0 (hs i)).2.trans_lt hrbar).ne) ?_ hD.1.2.2
    have hex : ∃ i, 0 < p i := by
      by_contra hcon
      push Not at hcon
      linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hcon i]
    obtain ⟨i, hi⟩ := hex
    refine (Finset.sum_pos' (fun j _ => div_nonneg (mul_nonneg (hgpos _ (hsub (hs j))).le (hp0 j))
      (sub_pos.mpr (hsD j)).le) ⟨i, Finset.mem_univ _, div_pos (mul_pos (hgpos _ (hsub (hs i))) hi)
      (sub_pos.mpr (hsD i))⟩).ne'
  refine ⟨DB, hDB, hDBm, hb1, ?_⟩
  rw [budget q r lo Dθ hl1 hl2 hq hr hm.1 hroot, budget q' r' lo' DB hl1' hl2' hq' hr' hm'.1 hDB]
  exact hb2

/-- **The pairs of Main Theorem 5.3(iv) are of the form required in (iii).** With the common `D` and `ā`,
`g(r) = (D-r)/(D-ā)` is analytic and positive on `r < D`, the primitive weights are `g(r_i)` times the effective ones,
and the effective measures have mass `W̃` and agree on polynomials of degree at most `2K-2`. -/
theorem hardPair_form {K : ℕ} {as ks W rc Δ sF sX : ℝ} {E E' : Paper1Revision55c.PosEq K}
    (h : HardPair as ks W rc Δ sF sX E E') :
    let g := fun r => (E.D-r)/(E.D-E.ab)
    (∀ r, AnalyticAt ℝ g r) ∧ (∀ r < E.D, 0 < g r) ∧ (∀ i, E.w i = g (E.r i)*E.wt i) ∧
      (∀ i, E'.w i = g (E'.r i)*E'.wt i) ∧ (∀ i, 0 < E.wt i) ∧ (∀ i, 0 < E'.wt i) ∧
      (atoms E.wt E.r).real univ = W ∧ (atoms E'.wt E'.r).real univ = W ∧
      MatchedTo (2*K-2) (atoms E.wt E.r) (atoms E'.wt E'.r) := by
  intro g
  obtain ⟨-, -, -, hab, -, hD⟩ := h.same
  have key (E : Paper1Revision55c.PosEq K) (i : Fin K) : E.w i = (E.D-E.r i)/(E.D-E.ab)*E.wt i := by
    have h1 := (sub_pos.mpr (E.hDr i)).ne'
    have h2 := (sub_pos.mpr E.D_gt_ab).ne'
    unfold Paper1Revision55c.PosEq.wt; field_simp
  refine ⟨fun r => by fun_prop, fun r hr => div_pos (sub_pos.mpr hr) (sub_pos.mpr E.D_gt_ab), key E, fun i => ?_,
    E.wt_pos, E'.wt_pos, (atoms_mass fun i => (E.wt_pos i).le).trans h.mass.1,
    (atoms_mass fun i => (E'.wt_pos i).le).trans h.mass.2,
    atoms_matched (fun i => (E.wt_pos i).le) (fun i => (E'.wt_pos i).le) fun m hm => ?_⟩
  · simp only [g]; rw [hab, hD]; exact key E' i
  · rcases Nat.eq_zero_or_pos K with h0 | h0
    · subst h0; simp
    · exact h.moments m (by omega)

/-- **The pairs of Main Theorem 6.1 are of the form required in (iii)**, with `g = 1`: weights `W ω_i` at the rates
`r_c + Δη s_i`, where the two rules `(s, ω)`, `(s', ω')` have nodes in `[-1, 1]`, positive weights of mass one and equal
moments of order `0, …, 2K-2` (the Gauss and Gauss-Radau rules, `CurrentMM.p1_gauss_radau_general_K_exists`). -/
theorem costPair_form {K : ℕ} {rc Δ W : ℝ} (hΔ : 0 ≤ Δ) (hW : 0 < W) {s ω s' ω' : Fin K → ℝ} (hs : ∀ i, |s i| ≤ 1)
    (hs' : ∀ i, |s' i| ≤ 1) (hω : ∀ i, 0 < ω i) (hω' : ∀ i, 0 < ω' i) (h1 : ∑ i, ω i = 1) (h1' : ∑ i, ω' i = 1)
    (hm : ∀ j < 2*K-1, ∑ i, ω i*s i^j = ∑ i, ω' i*s' i^j) :
    (atoms (fun i => W*ω i) fun i => rc+Δ*s i) (Icc (rc-Δ) (rc+Δ))ᶜ = 0 ∧
      (atoms (fun i => W*ω' i) fun i => rc+Δ*s' i) (Icc (rc-Δ) (rc+Δ))ᶜ = 0 ∧
      (atoms (fun i => W*ω i) fun i => rc+Δ*s i).real univ = W ∧
      (atoms (fun i => W*ω' i) fun i => rc+Δ*s' i).real univ = W ∧
      MatchedTo (2*K-2) (atoms (fun i => W*ω i) fun i => rc+Δ*s i) (atoms (fun i => W*ω' i) fun i => rc+Δ*s' i) ∧
      (∀ z, transformOf (fun _ => 1) (atoms (fun i => W*ω i) fun i => rc+Δ*s i) z =
        ∑ i, W*ω i/(z-(rc+Δ*s i))) := by
  have hb (t : Fin K → ℝ) (ht : ∀ i, |t i| ≤ 1) (i : Fin K) : rc+Δ*t i ∈ Icc (rc-Δ) (rc+Δ) := by
    have := abs_le.mp (ht i); constructor <;> nlinarith
  have hp (v : Fin K → ℝ) (hv : ∀ i, 0 < v i) (i : Fin K) : 0 ≤ W*v i := (mul_pos hW (hv i)).le
  refine ⟨atoms_window measurableSet_Icc (hb s hs), atoms_window measurableSet_Icc (hb s' hs'), ?_, ?_, ?_, fun z => ?_⟩
  · rw [atoms_mass (hp ω hω), ← Finset.mul_sum, h1, mul_one]
  · rw [atoms_mass (hp ω' hω'), ← Finset.mul_sum, h1', mul_one]
  · refine atoms_matched (hp ω hω) (hp ω' hω') fun m hm' => ?_
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · subst h0; simp
    · refine (Paper1Revision88.shifted_moment (fun i => W*ω i) s (fun i => W*ω' i) s' rc Δ (2*K-1)
        fun j hj => ?_).1 m (by omega)
      simp_rw [mul_assoc, ← Finset.mul_sum]; rw [hm j hj]
  · rw [transform_atoms (hp ω hω)]; simp [p1SM]

end Paper1Revision90
