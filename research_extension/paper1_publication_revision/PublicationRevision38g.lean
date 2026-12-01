import PublicationRevision38

/-!
# Paper 1, Revision 38g: Main Theorem 7.4(ii) is not vacuous

A concrete one-group reference population and dealer primitives satisfying every hypothesis of
`main_theorem_7_4_ii` other than the certificate:
`ā = 0`, `t = 2/5`, `c = 1`, `θ = 19/45`, `r̄ = 1/5`, one group of weight `18/85` and memory
`1/10`, pre-cut root `D = 17/20`, post-cut root `D_θ = 17/18`.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory
open Paper1Revision27 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision35

namespace Paper1Revision38

/-- Weight of the single group of the example population. -/
noncomputable def exW : Unit → ℝ := fun _ => 18 / 85

/-- Memory of the single group of the example population. -/
noncomputable def exR : Unit → ℝ := fun _ => 1 / 10

theorem ex_impact_formula (x : ℝ) :
    dealerImpact 0 (2/5) 1 x = x / (x + Real.sqrt (x ^ 2 - (2/5) ^ 2)) := by
  unfold dealerImpact dealerDen
  rw [sub_zero]; ring

theorem ex_stieltjes_formula (x : ℝ) :
    finiteStieltjes Finset.univ exW exR x = 18 / 85 / (x - 1 / 10) := by
  simp [finiteStieltjes, exW, exR]

theorem ex_sqrt_bounds (x : ℝ) (hx : x ∈ Icc (3/4 : ℝ) 1) :
    3/5 ≤ Real.sqrt (x ^ 2 - (2/5) ^ 2) ∧ Real.sqrt (x ^ 2 - (2/5) ^ 2) ≤ x ∧
      Real.sqrt (x ^ 2 - (2/5) ^ 2) ^ 2 = x ^ 2 - (2/5) ^ 2 := by
  have h0 : (0:ℝ) ≤ x ^ 2 - (2/5) ^ 2 := by nlinarith [hx.1]
  refine ⟨?_, ?_, Real.sq_sqrt h0⟩
  · apply Real.le_sqrt_of_sq_le; nlinarith [hx.1]
  · apply Real.sqrt_le_iff.2; exact ⟨by linarith [hx.1], by nlinarith⟩

theorem ex_impact_bounds (x : ℝ) (hx : x ∈ Icc (3/4 : ℝ) 1) :
    1/2 ≤ dealerImpact 0 (2/5) 1 x ∧ dealerImpact 0 (2/5) 1 x ≤ 5/8 := by
  obtain ⟨h1, h2, _⟩ := ex_sqrt_bounds x hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hd : 0 < x + Real.sqrt (x ^ 2 - (2/5) ^ 2) := by linarith
  rw [ex_impact_formula]
  constructor
  · rw [le_div_iff₀ hd]; linarith
  · rw [div_le_iff₀ hd]; linarith [hx.2]

/-- The impact function of the example is `1/5`-Lipschitz on `[3/4, 1]`. -/
theorem ex_impact_lipschitz (x y : ℝ) (hx : x ∈ Icc (3/4 : ℝ) 1) (hy : y ∈ Icc (3/4 : ℝ) 1) :
    |dealerImpact 0 (2/5) 1 x - dealerImpact 0 (2/5) 1 y| ≤ 1/5 * |x - y| := by
  obtain ⟨hsx1, hsx2, hsxq⟩ := ex_sqrt_bounds x hx
  obtain ⟨hsy1, hsy2, hsyq⟩ := ex_sqrt_bounds y hy
  rw [ex_impact_formula, ex_impact_formula]
  generalize Real.sqrt (x ^ 2 - (2/5) ^ 2) = sx at *
  generalize Real.sqrt (y ^ 2 - (2/5) ^ 2) = sy at *
  have hdx : 27/20 ≤ x + sx := by linarith [hx.1]
  have hdy : 27/20 ≤ y + sy := by linarith [hy.1]
  have hNM : (x * sy - y * sx) * (x * sy + y * sx) = (2/5) ^ 2 * (y ^ 2 - x ^ 2) := by
    linear_combination x ^ 2 * hsyq - y ^ 2 * hsxq
  have hM : 9/10 ≤ x * sy + y * sx := by nlinarith [hx.1, hy.1]
  have hN : |x * sy - y * sx| ≤ 16/45 * |x - y| := by
    have h1 : |x * sy - y * sx| * (x * sy + y * sx) = (2/5) ^ 2 * (|y - x| * (y + x)) := by
      have := congrArg abs hNM
      rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < x * sy + y * sx), abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < (2/5) ^ 2),
        show y ^ 2 - x ^ 2 = (y - x) * (y + x) by ring, abs_mul,
        abs_of_pos (by linarith [hx.1, hy.1] : (0:ℝ) < y + x)] at this
      exact this
    have h2 : |y - x| * (y + x) ≤ |x - y| * 2 := by
      rw [abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [hx.2, hy.2]) (abs_nonneg _)
    have h3 : |x * sy - y * sx| * (9/10) ≤ |x * sy - y * sx| * (x * sy + y * sx) :=
      mul_le_mul_of_nonneg_left hM (abs_nonneg _)
    nlinarith [abs_nonneg (x - y)]
  have hden : 729/400 ≤ (x + sx) * (y + sy) := by nlinarith
  have heq : x / (x + sx) - y / (y + sy) = (x * sy - y * sx) / ((x + sx) * (y + sy)) := by
    have : x + sx ≠ 0 := by linarith
    have : y + sy ≠ 0 := by linarith
    field_simp; ring
  rw [heq, abs_div, abs_of_pos (by linarith : (0:ℝ) < (x + sx) * (y + sy)),
    div_le_iff₀ (by linarith : (0:ℝ) < (x + sx) * (y + sy))]
  nlinarith [abs_nonneg (x - y)]

/-- The product `κ₋ S_M` of the example is `2/5`-Lipschitz on `[3/4, 1]`. -/
theorem ex_product_lipschitz (x y : ℝ) (hx : x ∈ Icc (3/4 : ℝ) 1) (hy : y ∈ Icc (3/4 : ℝ) 1) :
    |dealerImpact 0 (2/5) 1 x * finiteStieltjes Finset.univ exW exR x -
      dealerImpact 0 (2/5) 1 y * finiteStieltjes Finset.univ exW exR y| ≤ 2/5 * |x - y| := by
  have hI := ex_impact_lipschitz x y hx hy
  obtain ⟨hIx0, hIx1⟩ := ex_impact_bounds x hx
  rw [ex_stieltjes_formula, ex_stieltjes_formula]
  generalize dealerImpact 0 (2/5) 1 x = Ix at *
  generalize dealerImpact 0 (2/5) 1 y = Iy at *
  have hxr : 13/20 ≤ x - 1/10 := by linarith [hx.1]
  have hyr : 13/20 ≤ y - 1/10 := by linarith [hy.1]
  have hSy : |18 / 85 / (y - 1 / 10)| ≤ 72/221 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ (by linarith)]; linarith
  have hSd : |18 / 85 / (x - 1 / 10) - 18 / 85 / (y - 1 / 10)| ≤ 1440/2873 * |x - y| := by
    have h0 : (0:ℝ) < (x - 1/10) * (y - 1/10) := by nlinarith
    have hp : 169/400 ≤ (x - 1/10) * (y - 1/10) := by nlinarith
    have hrew : ∀ u v : ℝ, u ≠ 0 → v ≠ 0 →
        18 / 85 / u - 18 / 85 / v = 18/85 * (v - u) / (u * v) := by
      intro u v hu hv; field_simp
    rw [hrew _ _ (by linarith) (by linarith),
      show (y - 1/10) - (x - 1/10) = y - x by ring,
      abs_div, abs_mul, abs_of_pos h0, abs_of_pos (by norm_num : (0:ℝ) < 18/85),
      abs_sub_comm y x, div_le_iff₀ h0]
    nlinarith [abs_nonneg (x - y)]
  have hsplit : Ix * (18 / 85 / (x - 1 / 10)) - Iy * (18 / 85 / (y - 1 / 10)) =
      Ix * (18 / 85 / (x - 1 / 10) - 18 / 85 / (y - 1 / 10)) +
        (Ix - Iy) * (18 / 85 / (y - 1 / 10)) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ Ix)]
  have h1 : Ix * |18 / 85 / (x - 1 / 10) - 18 / 85 / (y - 1 / 10)| ≤
      5/8 * (1440/2873 * |x - y|) := mul_le_mul hIx1 hSd (abs_nonneg _) (by norm_num)
  have h2 : |Ix - Iy| * |18 / 85 / (y - 1 / 10)| ≤ 1/5 * |x - y| * (72/221) :=
    mul_le_mul hI hSy (abs_nonneg _) (by positivity)
  nlinarith [abs_nonneg (x - y)]

theorem ex_sqrt_pre : Real.sqrt ((17/20 : ℝ) ^ 2 - (2/5) ^ 2) = 3/4 := by
  rw [show ((17/20 : ℝ) ^ 2 - (2/5) ^ 2) = (3/4) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem ex_sqrt_post : Real.sqrt ((17/18 : ℝ) ^ 2 - (2/5) ^ 2) = 77/90 := by
  rw [show ((17/18 : ℝ) ^ 2 - (2/5) ^ 2) = (77/90) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem ex_pre_root :
    (17/20 : ℝ) - 1 + dealerImpact 0 (2/5) 1 (17/20) *
      finiteStieltjes Finset.univ exW exR (17/20) = 0 := by
  rw [ex_impact_formula, ex_stieltjes_formula, ex_sqrt_pre]; norm_num

theorem ex_post_root :
    (17/18 : ℝ) - 1 + 19/45 * dealerImpact 0 (2/5) 1 (17/18) *
      finiteStieltjes Finset.univ exW exR (17/18) = 0 := by
  rw [ex_impact_formula, ex_stieltjes_formula, ex_sqrt_post]; norm_num

/-- The example population lies in the class of Theorem 7.4 with positive margins. -/
theorem ex_class :
    InCutClass 0 (2/5) 1 (19/45) (1/5) (3/4) (Finset.univ : Finset Unit) exW exR
      (17/20) (17/18) (7/36) (3/4) (1/2) (1/2) := by
  refine ⟨fun k _ => by simp only [exW]; norm_num, fun k _ => by simp only [exR]; constructor <;> norm_num,
    ⟨by norm_num, by norm_num⟩, ex_pre_root, ?_, ⟨by norm_num, by norm_num⟩, by norm_num,
    ex_post_root, ?_, ?_, ?_⟩
  · intro x hx
    have hxI : x ∈ Icc (3/4 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hL := ex_product_lipschitz x (17/20) hxI ⟨by norm_num, by norm_num⟩
    have h0 := ex_pre_root
    rw [abs_of_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x - 17/20)] at hL
    have := (abs_le.1 hL).1
    linarith [hx.1]
  · intro x hx
    have hx1 : (3/4 : ℝ) < x := by have := hx.1; norm_num at this; exact this
    have hxI : x ∈ Ioo (3/4 : ℝ) 1 := ⟨hx1, hx.2⟩
    have hd1 : DifferentiableAt ℝ (fun u : ℝ => u - 1) x := by fun_prop
    have hS : DifferentiableAt ℝ (finiteStieltjes Finset.univ exW exR) x :=
      (signed_stieltjes_bounds Finset.univ exW exR (1/5) 1 (∑ k, |exW k|) one_pos
        (fun k _ => by simp only [exR]; norm_num) le_rfl).2.2 x (by linarith)
    have hdP : DifferentiableAt ℝ (fun u => 19/45 * dealerImpact 0 (2/5) 1 u *
        finiteStieltjes Finset.univ exW exR u) x :=
      ((differentiableAt_const _).mul
        (dealerImpact_differentiableAt 0 (2/5) 1 x (by norm_num) (by linarith))).mul hS
    rw [deriv_fun_add hd1 hdP]
    have hone : deriv (fun u : ℝ => u - 1) x = 1 := by simp
    have hlip : LipschitzOnWith (Real.toNNReal (38/225))
        (fun u => 19/45 * dealerImpact 0 (2/5) 1 u * finiteStieltjes Finset.univ exW exR u)
        (Ioo (3/4 : ℝ) 1) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu v hv
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by norm_num)]
      have := ex_product_lipschitz u v ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩
      rw [show 19/45 * dealerImpact 0 (2/5) 1 u * finiteStieltjes Finset.univ exW exR u -
        19/45 * dealerImpact 0 (2/5) 1 v * finiteStieltjes Finset.univ exW exR v =
        19/45 * (dealerImpact 0 (2/5) 1 u * finiteStieltjes Finset.univ exW exR u -
          dealerImpact 0 (2/5) 1 v * finiteStieltjes Finset.univ exW exR v) by ring,
        abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 19/45)]
      linarith
    have hder := norm_deriv_le_of_lipschitzOn (Ioo_mem_nhds hxI.1 hxI.2) hlip
    rw [Real.norm_eq_abs, Real.coe_toNNReal _ (by norm_num)] at hder
    have := (abs_le.1 hder).1
    rw [hone]; linarith
  · intro x hx
    have hxI : x ∈ Icc (3/4 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hL := ex_product_lipschitz x (17/18) hxI ⟨by norm_num, by norm_num⟩
    have h0 := ex_post_root
    rw [abs_of_pos (by linarith [hx.1] : (0:ℝ) < x - 17/18)] at hL
    have := (abs_le.1 hL).1
    nlinarith [hx.1]
  · rw [ex_impact_formula, ex_sqrt_pre]
    simp only [finiteStieltjes, effectiveMass, exW, exR, Finset.univ_unique,
      Finset.sum_singleton]
    norm_num

/-- `Q'(D_θ) ≠ 0` for the example: `Q` increases at rate at least `3/10` at `17/18`. -/
theorem ex_cutQ_deriv : deriv (cutQ 0 (2/5) 1) (17/18) ≠ 0 := by
  have hd := (cutQ_hasStrictDerivAt 0 (2/5) 1 (17/18) (by norm_num) le_rfl (by norm_num)
    (by norm_num)).hasDerivAt
  have hsec : ∀ y ∈ Ioo (17/18 : ℝ) 1,
      3/10 ≤ slope (cutQ 0 (2/5) 1) (17/18) y := by
    intro y hy
    have hyI : y ∈ Icc (3/4 : ℝ) 1 := ⟨by linarith [hy.1], hy.2.le⟩
    have hzI : (17/18 : ℝ) ∈ Icc (3/4 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hL := ex_impact_lipschitz y (17/18) hyI hzI
    obtain ⟨hIy, _⟩ := ex_impact_bounds y hyI
    rw [abs_of_pos (by linarith [hy.1] : (0:ℝ) < y - 17/18)] at hL
    have hLl := (abs_le.1 hL).1
    rw [slope_def_field, le_div_iff₀ (by linarith [hy.1])]
    simp only [cutQ, zero_div, sub_zero, one_mul]
    generalize dealerImpact 0 (2/5) 1 y = Iy at *
    generalize dealerImpact 0 (2/5) 1 (17/18) = Iz at *
    have h1y : 0 < 1 - y := by linarith [hy.2]
    have hy18 : 1 - y < 1/18 := by linarith [hy.1]
    rw [show Iy / (1 - y) - Iz / (1 - 17/18) =
      (Iy * (y - 17/18) + (Iy - Iz) * (1 - y)) / ((1 - y) * (1/18)) by
        field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hlim := hd.tendsto_slope.mono_left
    (nhdsWithin_mono _ (fun y (hy : y ∈ Ioi (17/18 : ℝ)) => ne_of_gt hy))
  have hev : ∀ᶠ y in 𝓝[>] (17/18 : ℝ), 3/10 ≤ slope (cutQ 0 (2/5) 1) (17/18) y := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (17/18 : ℝ) < 1)] with y hy using hsec y hy
  have hge : (3/10 : ℝ) ≤ deriv (cutQ 0 (2/5) 1) (17/18) := ge_of_tendsto hlim hev
  linarith

/-- **Non-vacuity of Main Theorem 7.4(ii).** There are dealer primitives, a cut, margins and a
finite reference population satisfying every hypothesis of `main_theorem_7_4_ii` other than the
slit-annulus certificate. -/
theorem main_theorem_7_4_ii_nonvacuous :
    ∃ (b a t c θ μ f D z0 δ1 ν κp m σ : ℝ) (s0 : Finset Unit) (w0 r0 : Unit → ℝ) (i1 : Unit),
      0 < b ∧ b < 1 ∧ 0 ≤ a ∧ 0 < t ∧ 0 < c ∧ 0 < θ ∧ θ < 1 ∧ 0 < μ ∧ a + t < f ∧ b + μ ≤ f ∧
      0 < σ ∧ (∀ i ∈ s0, 0 < w0 i) ∧ i1 ∈ s0 ∧ r0 i1 ∈ Ioo 0 b ∧ 0 < δ1 ∧ 0 < ν ∧ 0 < κp ∧
      0 < m ∧ InCutClass a t c θ b f s0 w0 r0 D z0 δ1 ν κp m ∧ deriv (cutQ a t c) z0 ≠ 0 :=
  ⟨1/5, 0, 2/5, 1, 19/45, 11/20, 3/4, 17/20, 17/18, 7/36, 3/4, 1/2, 1/2, 1, Finset.univ, exW,
    exR, (), by norm_num, by norm_num, le_rfl, by norm_num, one_pos, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, one_pos, fun i _ => by simp only [exW]; norm_num,
    Finset.mem_univ _, by simp only [exR]; constructor <;> norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ex_class, ex_cutQ_deriv⟩

/-- The conclusion of `main_theorem_7_4_ii` for the example population, given only a
certificate for the memory segment `[0, 1/5]`. -/
theorem main_theorem_7_4_ii_example (Cert : SlitAnnulusCert (1/5 : ℝ)) :
    ∃ Ctv c' : ℝ, 0 < c' ∧ ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      ∃ (Tset : Finset (Unit ⊕ ℝ)) (wP wM : Unit ⊕ ℝ → ℝ) (RP : ℝ),
        InCutClass 0 (2/5) 1 (19/45) (1/5) (3/4) Tset wP (pairMemory exR) (17/20) RP
          (7/36 / 2) (3/4 / 2) (1/2 / 2) (1/2 / 2) ∧
        InCutClass 0 (2/5) 1 (19/45) (1/5) (3/4) Tset wM (pairMemory exR) (17/20) (17/18)
          (7/36 / 2) (3/4 / 2) (1/2 / 2) (1/2 / 2) ∧
        (∑ k ∈ Tset, |wP k - refMass exW k|) ≤ Ctv / Real.log T ^ 4 ∧
        (∑ k ∈ Tset, |wM k - refMass exW k|) ≤ Ctv / Real.log T ^ 4 ∧
        ∀ est : EuclideanSpace ℝ (Fin (T + 1)) → ℝ, Measurable est →
          1 / 12 ≤ max
            ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
              (covarianceSection (T + 1) (innovationCovariance (causalInverse
                (populationTap Tset wP (pairMemory exR) (17/20) 0
                  (dealerImpact 0 (2/5) 1 (17/20)))) 1))).real
              {y | c' * (T : ℝ) ^ (-(hSlit (1/5) (17/18) / 2)) / Real.log T ^ 5 ≤
                |est y - priceCutBudget 0 RP (finiteStieltjes Tset wP (pairMemory exR) 1)
                  (finiteStieltjes Tset wP (pairMemory exR) RP)|})
            ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
              (covarianceSection (T + 1) (innovationCovariance (causalInverse
                (populationTap Tset wM (pairMemory exR) (17/20) 0
                  (dealerImpact 0 (2/5) 1 (17/20)))) 1))).real
              {y | c' * (T : ℝ) ^ (-(hSlit (1/5) (17/18) / 2)) / Real.log T ^ 5 ≤
                |est y - priceCutBudget 0 (17/18) (finiteStieltjes Tset wM (pairMemory exR) 1)
                  (finiteStieltjes Tset wM (pairMemory exR) (17/18))|}) := by
  obtain ⟨Ctv, c', hc', T0, h⟩ := main_theorem_7_4_ii Cert (Finset.univ : Finset Unit) exW exR
    0 (2/5) 1 (19/45) (11/20) (3/4) (17/20) (17/18) (7/36) (3/4) (1/2) (1/2) 1 le_rfl
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    one_pos (fun i _ => by simp only [exW]; norm_num) () (Finset.mem_univ _)
    (by simp only [exR]; constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ex_class ex_cutQ_deriv
  refine ⟨Ctv, c', hc', T0, fun T hT => ?_⟩
  obtain ⟨Tset, wP, wM, RP, h1, h2, h3, h4, h5⟩ := h T hT
  exact ⟨Tset, wP, wM, RP, h1, h2, h3, h4, h5.1⟩

end Paper1Revision38
