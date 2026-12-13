import PublicationRevision94d5

/-!
# Paper 1, Revision 94d6: chains with Gaussian steps and planar Brownian motion

`chain_bound`: the discrete mean value estimate at the first exit from a set. `IsPlanarBrownian W z P`: the coordinates
of `W - z` are independent Brownian motions in the sense of Mathlib's `IsBrownianReal`. `IsPlanarBrownian.increment`:
the steps over a grid have the law `planeGauss` and are independent of the past.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal

namespace Paper1Revision94D

/-! ## A sequence stopped at its first exit from a set -/

/-- The sequence is in `V` at all indices up to `k`. -/
def StaysIn (V : Set ℂ) (x : ℕ → ℂ) (k : ℕ) : Prop := ∀ j ≤ k, x j ∈ V

open Classical in
/-- The value at the first index outside `V`, or at index `n` if there is none before. -/
noncomputable def stopAt (V : Set ℂ) (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => x 0
  | k + 1 => if StaysIn V x k then x (k + 1) else stopAt V x k

theorem stopAt_of_staysIn {V : Set ℂ} {x : ℕ → ℂ} {k : ℕ} (h : StaysIn V x k) : stopAt V x k = x k := by
  cases k with
  | zero => rfl
  | succ k =>
    have hk : StaysIn V x k := fun j hj => h j (by omega)
    simp [stopAt, hk]

theorem stopAt_spec (V : Set ℂ) (x : ℕ → ℂ) (n : ℕ) :
    ∃ m ≤ n, stopAt V x n = x m ∧ (∀ j < m, x j ∈ V) ∧ (m < n → x m ∉ V) := by
  induction n with
  | zero => exact ⟨0, le_rfl, rfl, by simp, by simp⟩
  | succ n ih =>
    by_cases h : StaysIn V x n
    · exact ⟨n + 1, le_rfl, by simp [stopAt, h], fun j hj => h j (by omega), by simp⟩
    · obtain ⟨m, hm, he, h1, h2⟩ := ih
      refine ⟨m, by omega, by simp [stopAt, h, he], h1, fun _ => ?_⟩
      rcases hm.lt_or_eq with hlt | rfl
      · exact h2 hlt
      · exact fun hV => h fun j hj => (Nat.lt_or_eq_of_le hj).elim (h1 j) fun e => e ▸ hV

theorem measurableSet_staysIn {V : Set ℂ} (hV : MeasurableSet V) (k : ℕ) :
    MeasurableSet {x : ℕ → ℂ | StaysIn V x k} := by
  have : {x : ℕ → ℂ | StaysIn V x k} = ⋂ j ∈ Iic k, (fun x : ℕ → ℂ => x j) ⁻¹' V := by
    ext x; simp [StaysIn]
  rw [this]
  exact MeasurableSet.biInter (to_countable _) fun j _ => measurable_pi_apply j hV

theorem measurable_stopAt {V : Set ℂ} (hV : MeasurableSet V) (k : ℕ) :
    Measurable fun x : ℕ → ℂ => stopAt V x k := by
  classical
  induction k with
  | zero => exact measurable_pi_apply 0
  | succ k ih => exact Measurable.ite (measurableSet_staysIn hV k) (measurable_pi_apply (k + 1)) ih

/-! ## A chain with independent isotropic Gaussian steps -/

/-- **Discrete mean value estimate.** Let `x` be a chain from `z` whose steps have the law `planeGauss v` and are
independent of the past. If the circle averages of `φ` of radius below `r` are exact at every point of `V` and
`|φ| ≤ M`, the mean of `φ` at the first exit from `V`, or at time `n`, differs from `φ z` by at most
`2 M n P(|ξ| ≥ r)`. -/
theorem chain_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {x : ℕ → Ω → ℂ}
    (hx : ∀ k, AEMeasurable (x k) P) {v : ℝ≥0}
    (hlaw : ∀ k, P.map (fun ω => x (k + 1) ω - x k ω) = planeGauss v)
    (hind : ∀ k, IndepFun (fun ω (j : Iic k) => x j ω) (fun ω => x (k + 1) ω - x k ω) P) {z : ℂ}
    (h0 : ∀ᵐ ω ∂P, x 0 ω = z) {V : Set ℂ} (hV : MeasurableSet V) {φ : ℂ → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ w, |φ w| ≤ M) {r : ℝ}
    (hmean : ∀ w ∈ V, ∀ ρ : ℝ, 0 ≤ ρ → ρ < r → Real.circleAverage φ w ρ = φ w) (n : ℕ) :
    |∫ ω, φ (stopAt V (fun k => x k ω) n) ∂P - φ z| ≤ n * (2 * M * (planeGauss v).real {ξ | r ≤ ‖ξ‖}) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set c := 2 * M * (planeGauss v).real {ξ | r ≤ ‖ξ‖} with hc
  have hc0 : 0 ≤ c := by positivity
  have hxs : AEMeasurable (fun ω k => x k ω) P := AEMeasurable.of_eval hx
  have hstop : ∀ k, AEMeasurable (fun ω => φ (stopAt V (fun k => x k ω) k)) P := fun k =>
    (hφ.comp (measurable_stopAt hV k)).comp_aemeasurable hxs
  have hsi : ∀ k, Integrable (fun ω => φ (stopAt V (fun k => x k ω) k)) P := fun k =>
    Integrable.of_bound (hstop k).aestronglyMeasurable M (Eventually.of_forall fun ω => hM _)
  induction n with
  | zero =>
    have : ∫ ω, φ (stopAt V (fun k => x k ω) 0) ∂P = φ z := by
      rw [integral_congr_ae (g := fun _ => φ z) (h0.mono fun ω h => by simp [stopAt, h])]
      simp
    simp [this]
  | succ n ih =>
    classical
    set F : (Iic n → ℂ) × ℂ → ℝ := fun p =>
      if ∀ j, p.1 j ∈ V then φ (p.1 ⟨n, mem_Iic.2 le_rfl⟩ + p.2) - φ (p.1 ⟨n, mem_Iic.2 le_rfl⟩) else 0 with hF
    have hset : MeasurableSet {p : (Iic n → ℂ) × ℂ | ∀ j, p.1 j ∈ V} := by
      have : {p : (Iic n → ℂ) × ℂ | ∀ j, p.1 j ∈ V} = ⋂ j, (fun p : (Iic n → ℂ) × ℂ => p.1 j) ⁻¹' V := by
        ext p; simp
      rw [this]
      exact MeasurableSet.iInter fun j => (by fun_prop : Measurable fun p : (Iic n → ℂ) × ℂ => p.1 j) hV
    have hFm : Measurable F := Measurable.ite hset (by fun_prop) measurable_const
    have hFb : ∀ p, ‖F p‖ ≤ 2 * M := fun p => by
      simp only [hF]
      split_ifs
      · exact (abs_sub _ _).trans (by linarith [hM (p.1 ⟨n, mem_Iic.2 le_rfl⟩ + p.2), hM (p.1 ⟨n, mem_Iic.2 le_rfl⟩)])
      · simpa using hM0
    have hpast : AEMeasurable (fun ω (j : Iic n) => x j ω) P := AEMeasurable.of_eval fun j => hx j
    have hinc : AEMeasurable (fun ω => x (n + 1) ω - x n ω) P := (hx _).sub (hx _)
    have hdiff : ∀ ω, φ (stopAt V (fun k => x k ω) (n + 1)) - φ (stopAt V (fun k => x k ω) n) =
        F (fun j : Iic n => x j ω, x (n + 1) ω - x n ω) := by
      intro ω
      by_cases h : StaysIn V (fun k => x k ω) n
      · have h' : ∀ j : Iic n, x j ω ∈ V := fun j => h j j.2
        have e1 : stopAt V (fun k => x k ω) (n + 1) = x (n + 1) ω := by simp [stopAt, h]
        have e2 : F (fun j : Iic n => x j ω, x (n + 1) ω - x n ω) =
            φ (x n ω + (x (n + 1) ω - x n ω)) - φ (x n ω) := ite_eq_left h'
        rw [stopAt_of_staysIn h, e1, e2, add_sub_cancel]
      · have h' : ¬ ∀ j : Iic n, x j ω ∈ V := fun hc => h fun j hj => hc ⟨j, hj⟩
        simp only [hF, stopAt, h, h', ite_false, sub_self]
    have hstep : |∫ ω, F (fun j : Iic n => x j ω, x (n + 1) ω - x n ω) ∂P| ≤ c := by
      have hprod := (indepFun_iff_map_prod_eq_prod_map_map hpast hinc).1 (hind n)
      have e1 : ∫ ω, F (fun j : Iic n => x j ω, x (n + 1) ω - x n ω) ∂P =
          ∫ p, F p ∂((P.map fun ω (j : Iic n) => x j ω).prod (planeGauss v)) := by
        rw [← hlaw n, ← hprod, integral_map (hpast.prodMk hinc) hFm.aestronglyMeasurable]
      have hPm : IsProbabilityMeasure (P.map fun ω (j : Iic n) => x j ω) := isProb_map hpast
      rw [e1, integral_prod _ (Integrable.of_bound hFm.aestronglyMeasurable (2 * M) (Eventually.of_forall hFb)),
        ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := c) (Eventually.of_forall fun p => ?_)).trans (by simp)
      by_cases h : ∀ j, p j ∈ V
      · have := gaussian_step v hφ hM (hmean _ (h ⟨n, mem_Iic.2 le_rfl⟩))
        simp only [hF, h, implies_true, ite_true]
        have hi : Integrable (fun ξ => φ (p ⟨n, mem_Iic.2 le_rfl⟩ + ξ)) (planeGauss v) :=
          Integrable.of_bound (hφ.comp (measurable_const_add _)).aestronglyMeasurable M
            (Eventually.of_forall fun ξ => hM _)
        rw [integral_sub hi (integrable_const _)]
        simpa using this
      · simp only [hF, h, ite_false, integral_zero, norm_zero]
        exact hc0
    have hsum : ∫ ω, φ (stopAt V (fun k => x k ω) (n + 1)) ∂P - ∫ ω, φ (stopAt V (fun k => x k ω) n) ∂P =
        ∫ ω, F (fun j : Iic n => x j ω, x (n + 1) ω - x n ω) ∂P := by
      rw [← integral_sub (hsi _) (hsi _)]
      exact integral_congr_ae (Eventually.of_forall hdiff)
    rw [← hsum] at hstep
    have h3 := abs_add_le (∫ ω, φ (stopAt V (fun k => x k ω) (n + 1)) ∂P -
      ∫ ω, φ (stopAt V (fun k => x k ω) n) ∂P) (∫ ω, φ (stopAt V (fun k => x k ω) n) ∂P - φ z)
    rw [sub_add_sub_cancel] at h3
    push_cast
    linarith

/-! ## Planar Brownian motion -/

/-- `W` is a planar Brownian motion started at `z`: the coordinates of `W - z` are independent real Brownian motions
(Mathlib's `IsBrownianReal`: the finite-dimensional laws of Brownian motion and almost surely continuous paths). -/
structure IsPlanarBrownian {Ω : Type*} [MeasurableSpace Ω] (W : ℝ≥0 → Ω → ℂ) (z : ℂ) (P : Measure Ω) : Prop where
  re : IsBrownianReal (fun t ω => (W t ω - z).re) P
  im : IsBrownianReal (fun t ω => (W t ω - z).im) P
  indep : IndepFun (fun ω t => (W t ω - z).re) (fun ω t => (W t ω - z).im) P

theorem indep_rearrange {Ω α β γ δ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → α} {B : Ω → β}
    {C : Ω → γ} {D : Ω → δ} (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hD : AEMeasurable D P) (h1 : IndepFun A B P) (h2 : IndepFun C D P)
    (h3 : IndepFun (fun ω => (A ω, B ω)) (fun ω => (C ω, D ω)) P) :
    IndepFun (fun ω => (A ω, C ω)) (fun ω => (B ω, D ω)) P := by
  have hAC : IndepFun A C P := h3.comp measurable_fst measurable_fst
  have hBD : IndepFun B D P := h3.comp measurable_snd measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)] at h1 h2 h3 hAC hBD ⊢
  have i1 := isProb_map hA
  have i2 := isProb_map hB
  have i3 := isProb_map hC
  have i4 := isProb_map hD
  rw [h1, h2] at h3
  rw [hAC, hBD]
  set α' := P.map A
  set β' := P.map B
  set γ' := P.map C
  set δ' := P.map D
  have m1 := measurePreserving_prodAssoc α' β' (γ'.prod δ')
  have m2 := (measurePreserving_prodAssoc β' γ' δ').symm
  have m3 := (Measure.measurePreserving_swap (μ := β') (ν := γ')).prod (MeasurePreserving.id δ')
  have m4 := measurePreserving_prodAssoc γ' β' δ'
  have m5 := (MeasurePreserving.id α').prod (m4.comp (m3.comp m2))
  have m6 := (measurePreserving_prodAssoc α' γ' (β'.prod δ')).symm
  have m := m6.comp (m5.comp m1)
  rw [← m.map_eq, ← h3, AEMeasurable.map_map_of_aemeasurable m.measurable.aemeasurable (by fun_prop)]
  rfl

section grid

variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℂ} {z : ℂ} {P : Measure Ω}

theorem IsPlanarBrownian.isProbabilityMeasure (h : IsPlanarBrownian W z P) : IsProbabilityMeasure P :=
  h.re.isGaussianProcess.isProbabilityMeasure

omit [MeasurableSpace Ω] in
theorem IsPlanarBrownian.eq_add (W : ℝ≥0 → Ω → ℂ) (z : ℂ) (t : ℝ≥0) (ω : Ω) :
    W t ω = z + (((W t ω - z).re : ℂ) + (W t ω - z).im * Complex.I) := by
  rw [Complex.re_add_im]; ring

theorem IsPlanarBrownian.aemeasurable (h : IsPlanarBrownian W z P) (t : ℝ≥0) : AEMeasurable (W t) P := by
  have h1 := h.re.aemeasurable t
  have h2 := h.im.aemeasurable t
  rw [show W t = fun ω => z + (((W t ω - z).re : ℂ) + (W t ω - z).im * Complex.I) from
    funext fun ω => IsPlanarBrownian.eq_add W z t ω]
  fun_prop

theorem IsPlanarBrownian.ae_zero (h : IsPlanarBrownian W z P) : ∀ᵐ ω ∂P, W 0 ω = z := by
  filter_upwards [h.re.eval_zero_ae_eq_zero, h.im.eval_zero_ae_eq_zero] with ω h1 h2
  rw [IsPlanarBrownian.eq_add W z 0 ω, h1, h2]; simp

theorem IsPlanarBrownian.ae_continuous (h : IsPlanarBrownian W z P) : ∀ᵐ ω ∂P, Continuous fun t => W t ω := by
  filter_upwards [h.re.cont, h.im.cont] with ω h1 h2
  have : (fun t => W t ω) = fun t => z + (((W t ω - z).re : ℂ) + (W t ω - z).im * Complex.I) :=
    funext fun t => IsPlanarBrownian.eq_add W z t ω
  rw [this]
  fun_prop

/-- One coordinate: the increment over `[s, s + d]` is `N(0, d)` and independent of the values before `s`. -/
theorem coord_increment {X : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal X P) (d : ℝ≥0) (k : ℕ) :
    P.map (fun ω => X ((k + 1 : ℕ) * d) ω - X (k * d) ω) = gaussianReal 0 d ∧
      IndepFun (fun ω => X ((k + 1 : ℕ) * d) ω - X (k * d) ω) (fun ω (j : Iic k) => X ((j : ℕ) * d) ω) P := by
  have e : ((k + 1 : ℕ) : ℝ≥0) * d = k * d + d := by push_cast; ring
  constructor
  · have h1 := (h.shift (k * d)).hasLaw_eval d
    rw [e]
    exact h1.map_eq
  · have h2 := h.indepFun_shift (k * d)
    rw [e]
    exact h2.comp (φ := fun f : ℝ≥0 → ℝ => f d)
      (ψ := fun (f : Set.Iic ((k : ℝ≥0) * d) → ℝ) (j : Iic k) => f ⟨(j : ℕ) * d, by
        have : ((j : ℕ) : ℝ≥0) ≤ k := by exact_mod_cast j.2
        exact mul_le_mul_left this d⟩) (by fun_prop) (by fun_prop)

theorem IsPlanarBrownian.increment (h : IsPlanarBrownian W z P) (d : ℝ≥0) (k : ℕ) :
    P.map (fun ω => W ((k + 1 : ℕ) * d) ω - W (k * d) ω) = planeGauss d ∧
      IndepFun (fun ω (j : Iic k) => W ((j : ℕ) * d) ω) (fun ω => W ((k + 1 : ℕ) * d) ω - W (k * d) ω) P := by
  have := h.isProbabilityMeasure
  obtain ⟨lx, ix⟩ := coord_increment h.re d k
  obtain ⟨ly, iy⟩ := coord_increment h.im d k
  set X : ℝ≥0 → Ω → ℝ := fun t ω => (W t ω - z).re with hX
  set Y : ℝ≥0 → Ω → ℝ := fun t ω => (W t ω - z).im with hY
  have mX : ∀ t, AEMeasurable (X t) P := h.re.aemeasurable
  have mY : ∀ t, AEMeasurable (Y t) P := h.im.aemeasurable
  have h3 : IndepFun (fun ω => (X ((k + 1 : ℕ) * d) ω - X (k * d) ω, fun j : Iic k => X ((j : ℕ) * d) ω))
      (fun ω => (Y ((k + 1 : ℕ) * d) ω - Y (k * d) ω, fun j : Iic k => Y ((j : ℕ) * d) ω)) P :=
    h.indep.comp
      (φ := fun f : ℝ≥0 → ℝ => (f ((k + 1 : ℕ) * d) - f (k * d), fun j : Iic k => f ((j : ℕ) * d)))
      (ψ := fun f : ℝ≥0 → ℝ => (f ((k + 1 : ℕ) * d) - f (k * d), fun j : Iic k => f ((j : ℕ) * d)))
      (by fun_prop) (by fun_prop)
  have m1 : AEMeasurable (fun ω => X ((k + 1 : ℕ) * d) ω - X (k * d) ω) P := (mX _).sub (mX _)
  have m2 : AEMeasurable (fun ω => Y ((k + 1 : ℕ) * d) ω - Y (k * d) ω) P := (mY _).sub (mY _)
  have m3 : AEMeasurable (fun ω (j : Iic k) => X ((j : ℕ) * d) ω) P := AEMeasurable.of_eval fun j => mX _
  have m4 : AEMeasurable (fun ω (j : Iic k) => Y ((j : ℕ) * d) ω) P := AEMeasurable.of_eval fun j => mY _
  have hr := indep_rearrange m1 m3 m2 m4 ix iy h3
  have hxy : IndepFun (fun ω => X ((k + 1 : ℕ) * d) ω - X (k * d) ω)
      (fun ω => Y ((k + 1 : ℕ) * d) ω - Y (k * d) ω) P := h3.comp measurable_fst measurable_fst
  have hinc : (fun ω => W ((k + 1 : ℕ) * d) ω - W (k * d) ω) =
      (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) ∘
        fun ω => (X ((k + 1 : ℕ) * d) ω - X (k * d) ω, Y ((k + 1 : ℕ) * d) ω - Y (k * d) ω) := by
    funext ω
    apply Complex.ext <;> simp [hX, hY]
  constructor
  · rw [hinc, ← AEMeasurable.map_map_of_aemeasurable measurable_planeMap.aemeasurable (m1.prodMk m2),
      (indepFun_iff_map_prod_eq_prod_map_map m1 m2).1 hxy, lx, ly, planeGauss]
  · rw [hinc]
    have hp : (fun ω (j : Iic k) => W ((j : ℕ) * d) ω) =
        (fun (p : (Iic k → ℝ) × (Iic k → ℝ)) (j : Iic k) => z + ((p.1 j : ℂ) + p.2 j * Complex.I)) ∘
          fun ω => (fun j : Iic k => X ((j : ℕ) * d) ω, fun j : Iic k => Y ((j : ℕ) * d) ω) := by
      funext ω j
      exact IsPlanarBrownian.eq_add W z _ ω
    rw [hp]
    exact hr.symm.comp (by fun_prop) measurable_planeMap

end grid

end Paper1Revision94D
