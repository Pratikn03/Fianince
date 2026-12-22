import Proofs.Formal.V77_KyleHalfLine
import Proofs.Formal.V77_KyleBayes

/-!
# Uniqueness of the linear equilibrium without a fee, `N ≤ 18` (Online Supplement, `thm:kyle_unique`)

One-period Gaussian Kyle game with `N` informed traders. The only hypothesis that is not proved here is
`KyleBox`, strict positivity of an explicit function of three variables on a box.
-/

open Real MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace V77KyleU

/-! ### From the standard normal law to the weight `E` -/

lemma gam_int_iff (f : ℝ → ℝ) : Integrable f gam ↔ Integrable fun v => E v * f v := by
  rw [show gam = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  have e : (fun x => (gaussianPDF 0 1 x).toReal • f x) = fun x => (√(2 * π))⁻¹ * (E x * f x) := by
    ext x; rw [toReal_gaussianPDF]; unfold gaussianPDFReal E
    simp [mul_assoc]
  rw [e]
  have hc : (√(2 * π))⁻¹ ≠ 0 := by positivity
  exact integrable_const_mul_iff (IsUnit.mk0 _ hc) _

lemma gam_integral (f : ℝ → ℝ) : ∫ v, f v ∂gam = (√(2 * π))⁻¹ * ∫ v, E v * f v := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  congr 1; ext x; unfold gaussianPDFReal E
  simp [mul_assoc]

lemma ae_gam_iff {p : ℝ → Prop} : (∀ᵐ v ∂gam, p v) ↔ ∀ᵐ v, p v :=
  ⟨fun h => (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le h,
    fun h => (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le h⟩

/-! ### Core: the pointwise problem with the Bayes price -/

/-- **Core theorem.** A monotone order solving the pointwise problem with its own Bayes price is linear. -/
theorem core (hbox : KyleBox) {N : ℕ} (hN18 : N ≤ 18) {Q : ℝ → ℝ}
    (h : Reduced N Q (Pb (kp Q)) (Pbd (kp Q))) (hk : StrictMono (kp Q)) : ∀ᵐ v, Q v = √N * v := by
  have hQ := h.mono.measurable
  have hE := kp_EG hQ
  have hNp := h.Npos
  obtain ⟨hP2, hA2, b2⟩ := bayes_two hQ
  have hs : ∀ v, 0 ≤ Q v * (v - Pb (kp Q) (Q v)) := by
    intro v
    rw [h.u_eq v]
    have := h.hPd (Q v)
    have e : Q v * (Q v * Pbd (kp Q) (Q v) / N) = Q v ^ 2 * Pbd (kp Q) (Q v) / N := by ring
    rw [e]; positivity
  obtain ⟨hQu, b1⟩ := bayes_one hQ hk.monotone (Eventually.of_forall hs)
  have hPm : Measurable fun v => Pb (kp Q) (Q v) := (Pb_cont hE).measurable.comp hQ
  have hAm : Measurable fun v => Pbd (kp Q) (Q v) := (Pbd_cont hE).measurable.comp hQ
  have hAi : Integrable (fun v => Pbd (kp Q) (Q v)) gam := (memLp_two hAm hA2).integrable (by norm_num)
  have hu : MemLp (fun v => v - Pb (kp Q) (Q v)) 2 gam :=
    (memLp_two measurable_id (by simpa [pow_two] using (EG.id.mul EG.id).integrable)).sub (memLp_two hPm hP2)
  have hmu : Integrable (fun v => Pb (kp Q) (Q v) * (v - Pb (kp Q) (Q v))) gam :=
    (memLp_two hPm hP2).integrable_mul hu
  have hj : Integrable (jf N Q (Pb (kp Q)) (Pbd (kp Q))) gam := by
    unfold jf; exact iadd (isub hA2 hmu) ((isub hQu hAi).const_mul _)
  have hJ : ∫ v, jf N Q (Pb (kp Q)) (Pbd (kp Q)) v ∂gam ≤ 0 := by
    unfold jf
    rw [integral_add (isub hA2 hmu) ((isub hQu hAi).const_mul _), integral_sub hA2 hmu, integral_const_mul,
      integral_sub hQu hAi]
    have : 0 ≤ √(N:ℝ) / (N + 1) := by positivity
    nlinarith
  have hc : 0 < (√(2 * π))⁻¹ := by positivity
  rw [gam_integral] at hJ
  refine h.linear_of_J (fun v y x hv hy hx => certificate hbox ?_ hv hy hx) ((gam_int_iff _).1 hj)
    ((gam_int_iff _).1 hQu) ?_
  · have : (N:ℝ) ≤ 18 := by exact_mod_cast hN18
    exact one_div_le_one_div_of_le hNp this
  · by_contra hcon
    have := mul_pos hc (not_le.1 hcon)
    linarith

/-! ### The market -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The Gaussian market: value `V` and noise `U` are independent standard normals, the aggregate informed order
is `Q(V)`, and the price function `p` is (any version of) `E[V | Q(V)+U]`. -/
structure KyleMarket (μ : Measure Ω) (V U : Ω → ℝ) (Q p : ℝ → ℝ) : Prop where
  hV : Measurable V
  hU : Measurable U
  lawV : μ.map V = gaussianReal 0 1
  lawU : μ.map U = gaussianReal 0 1
  indep : IndepFun V U μ
  hQ : Measurable Q
  hp : Measurable p
  price : (fun ω => p (Q (V ω) + U ω)) =ᵐ[μ]
    μ[V | MeasurableSpace.comap (fun ω => Q (V ω) + U ω) (borel ℝ)]

/-- Expected profit of a trader who sees `v` and orders `ξ` when the others order `X`. -/
noncomputable def payoff (μ : Measure Ω) (U : Ω → ℝ) (p : ℝ → ℝ) (v X ξ : ℝ) : ℝ :=
  ∫ ω, ξ * (v - p (X + ξ + U ω)) ∂μ

/-- Equilibrium of the one-period Kyle game with `N` informed traders in pure Borel strategies `x i`, no fee.
No symmetry, oddness, monotonicity, continuity or moment condition. -/
structure KyleEquilibrium (μ : Measure Ω) (V U : Ω → ℝ) {N : ℕ} (x : Fin N → ℝ → ℝ) (p : ℝ → ℝ) : Prop where
  hx : ∀ i, Measurable (x i)
  market : KyleMarket μ V U (fun v => ∑ i, x i v) p
  opt : ∀ᵐ v, ∀ i, ∀ ξ, payoff μ U p v (∑ j ∈ Finset.univ.erase i, x j v) ξ
    ≤ payoff μ U p v (∑ j ∈ Finset.univ.erase i, x j v) (x i v)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {V U : Ω → ℝ} {Q p : ℝ → ℝ}

lemma joint_law (hV : Measurable V) (hU : Measurable U) (lawV : μ.map V = gaussianReal 0 1)
    (lawU : μ.map U = gaussianReal 0 1) (indep : IndepFun V U μ) : μ.map (fun ω => (V ω, U ω)) = rho := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hU.aemeasurable).1 indep, lawV, lawU]

/-- **Bayes' rule**: the explicit regression `kp Q (Q(V)+U)` is `E[V | Q(V)+U]`. -/
lemma kp_condExp (hV : Measurable V) (hU : Measurable U) (lawV : μ.map V = gaussianReal 0 1)
    (lawU : μ.map U = gaussianReal 0 1) (indep : IndepFun V U μ) (hQ : Measurable Q) :
    (fun ω => kp Q (Q (V ω) + U ω)) =ᵐ[μ]
      μ[V | MeasurableSpace.comap (fun ω => Q (V ω) + U ω) (borel ℝ)] := by
  have hj := joint_law hV hU lawV lawU indep
  have hk := kp_meas hQ
  have hVU : Measurable fun ω => (V ω, U ω) := hV.prodMk hU
  have hY : Measurable fun ω => Q (V ω) + U ω := by fun_prop
  have hm : MeasurableSpace.comap (fun ω => Q (V ω) + U ω) (borel ℝ) ≤ mΩ := by
    rw [← BorelSpace.measurable_eq (α := ℝ)]; exact hY.comap_le
  have L1 : Integrable (fun x : ℝ × ℝ => x.1) rho := EG.id.integrable.comp_fst gam
  have L2 : Integrable (fun x : ℝ × ℝ => kp Q (Q x.1 + x.2)) rho :=
    (memLp_two (by fun_prop) (kp_sq_int hQ)).integrable (by norm_num)
  have iV : Integrable V μ := by
    rw [← hj] at L1
    exact (integrable_map_measure L1.1 hVU.aemeasurable).1 L1
  have iK : Integrable (fun ω => kp Q (Q (V ω) + U ω)) μ := by
    rw [← hj] at L2
    exact (integrable_map_measure L2.1 hVU.aemeasurable).1 L2
  refine ae_eq_condExp_of_forall_setIntegral_eq hm iV (fun s _ _ => iK.integrableOn) ?_ ?_
  · rintro s ⟨B, hB, rfl⟩ _
    have hB' : MeasurableSet B := by rwa [BorelSpace.measurable_eq (α := ℝ)]
    have hg : Measurable (B.indicator fun _ => (1:ℝ)) := measurable_const.indicator hB'
    have hint : Integrable (fun x : ℝ × ℝ =>
        (x.1 - kp Q (Q x.1 + x.2)) * B.indicator (fun _ => (1:ℝ)) (Q x.1 + x.2)) rho := by
      refine (L1.sub L2).mul_bdd (c := 1) (by fun_prop : Measurable _).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      by_cases hc : Q x.1 + x.2 ∈ B <;> simp [hc]
    have o := orth hQ hg hint
    rw [← hj, integral_map hVU.aemeasurable (by fun_prop : Measurable _).aestronglyMeasurable] at o
    have e : (fun ω => (V ω - kp Q (Q (V ω) + U ω)) * B.indicator (fun _ => (1:ℝ)) (Q (V ω) + U ω))
        = ((fun ω => Q (V ω) + U ω) ⁻¹' B).indicator fun ω => V ω - kp Q (Q (V ω) + U ω) := by
      ext ω
      by_cases hc : Q (V ω) + U ω ∈ B
      · rw [indicator_of_mem hc, indicator_of_mem (show ω ∈ (fun ω => Q (V ω) + U ω) ⁻¹' B from hc), mul_one]
      · rw [indicator_of_notMem hc, indicator_of_notMem (show ω ∉ (fun ω => Q (V ω) + U ω) ⁻¹' B from hc),
          mul_zero]
    simp only at o
    rw [e, integral_indicator (hY hB'), integral_sub iV.integrableOn iK.integrableOn] at o
    linarith
  · have hYm : Measurable[MeasurableSpace.comap (fun ω => Q (V ω) + U ω) (borel ℝ)]
        fun ω => Q (V ω) + U ω := by
      rw [← BorelSpace.measurable_eq (α := ℝ)]; exact comap_measurable _
    exact (hk.comp hYm).stronglyMeasurable.aestronglyMeasurable

/-- The price function is the explicit regression `kp Q`, Lebesgue-a.e. -/
lemma KyleMarket.price_ae (h : KyleMarket μ V U Q p) : ∀ᵐ y, p y = kp Q y := by
  have hQ := h.hQ
  have hV := h.hV
  have hU := h.hU
  have hk := kp_meas hQ
  have hp := h.hp
  have hVU : Measurable fun ω => (V ω, U ω) := hV.prodMk hU
  have hce := kp_condExp hV hU h.lawV h.lawU h.indep hQ
  have hpk : ∀ᵐ ω ∂μ, p (Q (V ω) + U ω) = kp Q (Q (V ω) + U ω) := by
    filter_upwards [h.price, hce] with ω h1 h2
    rw [h2]; exact h1
  set B := {y | p y = kp Q y} with hBdef
  have hB : MeasurableSet B := measurableSet_eq_fun hp hk
  have h1 : ∀ᵐ x ∂rho, Q x.1 + x.2 ∈ B := by
    rw [← joint_law hV hU h.lawV h.lawU h.indep, ae_map_iff hVU.aemeasurable ((by fun_prop : Measurable fun x : ℝ × ℝ => Q x.1 + x.2) hB)]
    exact hpk
  obtain ⟨v, hv⟩ := (Measure.ae_ae_of_ae_prod h1).exists
  have h2 : ∀ᵐ z ∂(gam.map fun u => Q v + u), z ∈ B := (ae_map_iff (by fun_prop) hB).2 hv
  rw [gaussianReal_map_const_add] at h2
  exact (gaussianReal_absolutelyContinuous' _ one_ne_zero).ae_le h2

lemma ae_shift {q : ℝ → Prop} (h : ∀ᵐ y, q y) (t : ℝ) : ∀ᵐ u, q (t + u) :=
  (measurePreserving_add_left volume t).quasiMeasurePreserving.ae h

/-- The smoothed price and the payoff in terms of the Bayes price. -/
lemma KyleMarket.payoff_eq (h : KyleMarket μ V U Q p) (v X ξ : ℝ) :
    payoff μ U p v X ξ = ξ * (v - Pb (kp Q) (X + ξ)) := by
  have hE := (kp_EG h.hQ).shift (X + ξ)
  have hp := h.hp
  have hae : ∀ᵐ u ∂gam, p (X + ξ + u) = kp Q (X + ξ + u) := ae_gam_iff.2 (ae_shift h.price_ae _)
  have hi : Integrable (fun u => p (X + ξ + u)) gam :=
    hE.integrable.congr (by filter_upwards [hae] with u hu; exact hu.symm)
  unfold payoff
  have e : ∫ ω, ξ * (v - p (X + ξ + U ω)) ∂μ = ∫ u, ξ * (v - p (X + ξ + u)) ∂(μ.map U) := by
    rw [integral_map h.hU.aemeasurable (by fun_prop : Measurable _).aestronglyMeasurable]
  rw [e, h.lawU, integral_const_mul, integral_sub (integrable_const _) hi, integral_congr_ae hae]
  simp [Pb]

/-- The Bayes price depends on the order only through its a.e. class. -/
lemma kp_congr {Q Q' : ℝ → ℝ} (h : Q =ᵐ[volume] Q') : kp Q = kp Q' := by
  have h' : ∀ᵐ v ∂gam, Q v = Q' v := ae_gam_iff.2 h
  ext y
  have e1 : Nm Q y = Nm Q' y := integral_congr_ae (by filter_upwards [h'] with v hv; rw [hv])
  have e2 : Dn Q y = Dn Q' y := integral_congr_ae (by filter_upwards [h'] with v hv; rw [hv])
  unfold kp; rw [e1, e2]

lemma kp_neg (Q : ℝ → ℝ) (y : ℝ) : kp (fun v => -Q v) y = kp Q (-y) := by
  have e : ∀ v, lw (-Q v) y = lw (Q v) (-y) := fun v => by unfold lw; ring_nf
  unfold kp Nm Dn; simp only [e]

lemma hasDerivAt_Phi' {N : ℕ} (hN : 1 ≤ N) {P Pd : ℝ → ℝ} (hP : ∀ t, HasDerivAt P (Pd t) t) (v s : ℝ) :
    HasDerivAt (Phi N P v) (v - P s - s * Pd s / N) s := by
  have hN' : (N:ℝ) ≠ 0 := by have : (0:ℝ) < N := by exact_mod_cast hN
                             exact this.ne'
  have hc : Continuous P := continuous_iff_continuousAt.2 fun t => (hP t).continuousAt
  have h1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h2 := (((hasDerivAt_id s).mul_const v).sub (((hasDerivAt_id s).mul (hP s)).div_const (N:ℝ))).sub
    (h1.const_mul (((N:ℝ) - 1) / N))
  refine h2.congr_deriv ?_
  simp only [id]; field_simp; ring

/-! ### Class (C) -/

/-- **Theorem (C).** If `(x₁,…,x_N)`, `1 ≤ N ≤ 18`, is an equilibrium whose aggregate order agrees a.e. with a
continuous function, then `x_i(v) = v/√N` a.e. for every `i`. -/
theorem kyle_unique_continuous (hbox : KyleBox) {N : ℕ} (hN : 1 ≤ N) (hN18 : N ≤ 18)
    {x : Fin N → ℝ → ℝ} (heq : KyleEquilibrium μ V U x p)
    (hcont : ∃ Qc : ℝ → ℝ, Continuous Qc ∧ (fun v => ∑ i, x i v) =ᵐ[volume] Qc) :
    ∀ᵐ v, ∀ i, x i v = v / √N := by
  obtain ⟨Qc, hQc, hae⟩ := hcont
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hk := kp_congr hae
  have hE := kp_EG hQc.measurable
  set P := Pb (kp Qc) with hPdef
  set Pd := Pbd (kp Qc) with hPddef
  have hP : ∀ t, HasDerivAt P (Pd t) t := hasDerivAt_Pb hE
  have hPc : Continuous P := Pb_cont hE
  have hPdc : Continuous Pd := Pbd_cont hE
  have hpay : ∀ v X ξ, payoff μ U p v X ξ = ξ * (v - P (X + ξ)) := by
    intro v X ξ; rw [heq.market.payoff_eq, hk]
  have hsum : ∀ i v, ∑ j ∈ Finset.univ.erase i, x j v + x i v = ∑ j, x j v := fun i v =>
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  -- individual first-order conditions and nonnegative profits
  have ind : ∀ᵐ v, ∀ i, v - P (Qc v) = x i v * Pd (Qc v) ∧ 0 ≤ x i v * (v - P (Qc v)) := by
    filter_upwards [heq.opt, hae] with v hv hQv i
    have hQv' : ∑ j, x j v = Qc v := hQv
    set X := ∑ j ∈ Finset.univ.erase i, x j v
    have hXi : X + x i v = Qc v := by rw [← hQv']; exact hsum i v
    have hmax : ∀ ξ, ξ * (v - P (X + ξ)) ≤ x i v * (v - P (X + x i v)) := by
      intro ξ; have := hv i ξ; rwa [hpay, hpay] at this
    have hd : HasDerivAt (fun ξ => ξ * (v - P (X + ξ))) (1 * (v - P (X + x i v)) + x i v * -(Pd (X + x i v))) (x i v) := by
      have h1 : HasDerivAt (fun ξ => P (X + ξ)) (Pd (X + x i v)) (x i v) := (hP (X + x i v)).comp_const_add X (x i v)
      exact (hasDerivAt_id (x i v)).mul (h1.const_sub v)
    have hloc : IsLocalMax (fun ξ => ξ * (v - P (X + ξ))) (x i v) := Eventually.of_forall hmax
    have h0 := hloc.hasDerivAt_eq_zero hd
    rw [hXi] at h0
    have h1 := hmax 0
    rw [hXi, zero_mul] at h1
    exact ⟨by linarith, h1⟩
  have focae : ∀ᵐ v, P (Qc v) + Qc v * Pd (Qc v) / N = v := by
    filter_upwards [ind, hae] with v hv hQv
    have hQv' : ∑ j, x j v = Qc v := hQv
    have h1 : ∑ _i : Fin N, (v - P (Qc v)) = ∑ i, x i v * Pd (Qc v) := Finset.sum_congr rfl fun i _ => (hv i).1
    rw [← Finset.sum_mul, hQv'] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [← h1]; field_simp; ring
  have foc : ∀ v, P (Qc v) + Qc v * Pd (Qc v) / N = v := by
    have c1 : Continuous fun v => P (Qc v) + Qc v * Pd (Qc v) / N := by fun_prop
    exact fun v => congrFun ((c1.ae_eq_iff_eq volume continuous_id).1 focae) v
  have inj : Function.Injective Qc := by
    intro a b hab
    have h1 := foc a; have h2 := foc b
    rw [hab] at h1; linarith
  have hne : ∃ a b, Qc a ≠ Qc b := ⟨0, 1, fun h => zero_ne_one (inj h)⟩
  rcases hQc.strictMono_of_inj inj with hmono | hanti
  · have hkm := kp_strictMono hmono.monotone hne
    have hPdp : ∀ t, 0 < Pd t := Pbd_pos hE hkm
    have red : Reduced N Qc P Pd := by
      refine ⟨hN, hP, hPdp, hmono.monotone, foc, fun v w s hs => ?_⟩
      -- the derivative of the potential at a value `Q r` is `v - r`
      have dphi : ∀ r, HasDerivAt (Phi N P v) (v - r) (Qc r) := fun r =>
        (hasDerivAt_Phi' hN hP v (Qc r)).congr_deriv (by linarith [foc r])
      have hcΦ : Continuous (Phi N P v) :=
        continuous_iff_continuousAt.2 fun t => (hasDerivAt_Phi' hN hP v t).continuousAt
      have val : ∀ a b, a ≤ b → ∀ t ∈ Icc (Qc a) (Qc b), ∃ r ∈ Icc a b, Qc r = t := fun a b hab t ht =>
        intermediate_value_Icc hab hQc.continuousOn ht
      rcases le_total w v with hwv | hwv
      · rw [uIcc_comm, uIcc_of_le (hmono.monotone hwv)] at hs
        have : MonotoneOn (Phi N P v) (Icc (Qc w) (Qc v)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcΦ.continuousOn
            (fun t _ => (hasDerivAt_Phi' hN hP v t).differentiableAt.differentiableWithinAt) fun t ht => ?_
          obtain ⟨r, hr, rfl⟩ := val w v hwv t (interior_subset ht)
          rw [(dphi r).deriv]; linarith [hr.2]
        exact this hs (right_mem_Icc.2 (hs.1.trans hs.2)) hs.2
      · rw [uIcc_of_le (hmono.monotone hwv)] at hs
        have : AntitoneOn (Phi N P v) (Icc (Qc v) (Qc w)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcΦ.continuousOn
            (fun t _ => (hasDerivAt_Phi' hN hP v t).differentiableAt.differentiableWithinAt) fun t ht => ?_
          obtain ⟨r, hr, rfl⟩ := val v w hwv t (interior_subset ht)
          rw [(dphi r).deriv]; linarith [hr.1]
        exact this (left_mem_Icc.2 (hs.1.trans hs.2)) hs hs.1
    have lin := core hbox hN18 red hkm
    filter_upwards [lin, ind] with v hv hi i
    have h1 := (hi i).1
    have h2 := foc v
    have h3 := hPdp (Qc v)
    have h4 : x i v * Pd (Qc v) = Qc v / N * Pd (Qc v) := by
      rw [← h1]; have : Qc v / N * Pd (Qc v) = Qc v * Pd (Qc v) / N := by ring
      linarith
    rw [mul_right_cancel₀ h3.ne' h4, hv]
    have hs := Real.sq_sqrt hNp.le
    have hs0 : 0 < √(N:ℝ) := Real.sqrt_pos.2 hNp
    rw [div_eq_div_iff hNp.ne' hs0.ne']
    linear_combination v * hs
  · -- a decreasing order would give every trader a nonpositive profit
    exfalso
    have hkm := kp_strictMono (Q := fun v => -Qc v) (fun a b hab => neg_le_neg (hanti.antitone hab))
      ⟨0, 1, fun h => zero_ne_one (inj (neg_injective h))⟩
    have hkm' : StrictMono fun y => -kp Qc y := by
      intro a b hab
      have := hkm (neg_lt_neg hab)
      rw [kp_neg, kp_neg, neg_neg, neg_neg] at this
      exact neg_lt_neg this
    have hPdn : ∀ t, Pd t < 0 := by
      intro t
      have h1 := Pbd_pos hE.neg hkm' t
      have h2 : Pbd (fun y => -kp Qc y) t = -Pd t := by
        simp only [hPddef, Pbd, mul_neg, integral_neg]
      linarith
    have hz : ∀ᵐ v, Qc v = 0 := by
      filter_upwards [ind, hae] with v hv hQv
      have hQv' : ∑ j, x j v = Qc v := hQv
      rw [← hQv']
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨h1, h2⟩ := hv i
      rw [h1] at h2
      by_contra hc
      have : 0 < x i v * x i v := mul_self_pos.2 hc
      nlinarith [hPdn (Qc v)]
    have hz' := (hQc.ae_eq_iff_eq volume (continuous_const (y := (0:ℝ)))).1 hz
    exact zero_ne_one (inj ((congrFun hz' 0).trans (congrFun hz' 1).symm))

/-! ### Class (P) -/

/-- **Theorem (P).** If the aggregate order is nondecreasing and `Q(v)` maximizes the potential for a.e. `v`,
`1 ≤ N ≤ 18`, then `Q(v) = √N v` a.e. -/
theorem kyle_unique_potential (hbox : KyleBox) {N : ℕ} (hN : 1 ≤ N) (hN18 : N ≤ 18)
    (hm : KyleMarket μ V U Q p) (hmono : Monotone Q)
    (hmax : ∀ᵐ v, ∀ q, Phi N (fun t => ∫ ω, p (t + U ω) ∂μ) v q
      ≤ Phi N (fun t => ∫ ω, p (t + U ω) ∂μ) v (Q v)) :
    ∀ᵐ v, Q v = √N * v := by
  -- the smoothed price
  have hPb : (fun t => ∫ ω, p (t + U ω) ∂μ) = Pb (kp Q) := by
    ext t
    have hp := hm.hp
    have e : ∫ ω, p (t + U ω) ∂μ = ∫ u, p (t + u) ∂(μ.map U) := by
      rw [integral_map hm.hU.aemeasurable (by fun_prop : Measurable _).aestronglyMeasurable]
    rw [e, hm.lawU]
    exact integral_congr_ae (ae_gam_iff.2 (ae_shift hm.price_ae t))
  rw [hPb] at hmax
  -- right-continuous version
  set R := Function.rightLim Q with hR
  have hRm : Monotone R := hmono.rightLim
  have hae : Q =ᵐ[volume] R := by
    filter_upwards [hmono.countable_not_continuousAt.ae_notMem volume] with v hv
    have hc : ContinuousAt Q v := by simpa using hv
    exact ((hmono.continuousWithinAt_Ioi_iff_rightLim_eq).1 hc.continuousWithinAt).symm
  have hk := kp_congr hae
  rw [hk] at hmax
  have hE := kp_EG hRm.measurable
  set P := Pb (kp R) with hPdef
  set Pd := Pbd (kp R) with hPddef
  have hP : ∀ t, HasDerivAt P (Pd t) t := hasDerivAt_Pb hE
  have hPc : Continuous P := Pb_cont hE
  have hΦc : Continuous fun z : ℝ × ℝ => Phi N P z.1 z.2 := by
    have : Continuous fun q : ℝ => ∫ t in (0:ℝ)..q, P t :=
      intervalIntegral.continuous_primitive (fun a b => hPc.intervalIntegrable a b) 0
    unfold Phi; fun_prop
  have hmax' : ∀ v q, Phi N P v q ≤ Phi N P v (R v) := by
    intro v q
    have hfreq : ∃ᶠ w in 𝓝[>] v, Phi N P w q ≤ Phi N P w (Q w) := by
      rw [(nhdsGT_basis v).frequently_iff]
      intro b hb
      obtain ⟨w, hw1, hw2⟩ := (Measure.dense_of_ae hmax).inter_open_nonempty (Ioo v b) isOpen_Ioo (nonempty_Ioo.2 hb)
      exact ⟨w, hw1, hw2 q⟩
    have hid : Tendsto (fun w : ℝ => w) (𝓝[>] v) (𝓝 v) := tendsto_id.mono_left nhdsWithin_le_nhds
    have t1 : Tendsto (fun w => Phi N P w q) (𝓝[>] v) (𝓝 (Phi N P v q)) :=
      (hΦc.tendsto (v, q)).comp (hid.prodMk_nhds tendsto_const_nhds)
    have t2 : Tendsto (fun w => Phi N P w (Q w)) (𝓝[>] v) (𝓝 (Phi N P v (R v))) :=
      (hΦc.tendsto (v, R v)).comp (hid.prodMk_nhds (hmono.tendsto_rightLim v))
    exact le_of_tendsto_of_tendsto_of_frequently t1 t2 hfreq
  have foc : ∀ v, P (R v) + R v * Pd (R v) / N = v := by
    intro v
    have hloc : IsLocalMax (Phi N P v) (R v) := Eventually.of_forall (hmax' v)
    have := hloc.hasDerivAt_eq_zero (hasDerivAt_Phi' hN hP v (R v))
    linarith
  have inj : Function.Injective R := by
    intro a b hab
    have h1 := foc a; have h2 := foc b
    rw [hab] at h1; linarith
  have hkm := kp_strictMono hRm ⟨0, 1, fun h => zero_ne_one (inj h)⟩
  have red : Reduced N R P Pd := ⟨hN, hP, Pbd_pos hE hkm, hRm, foc, fun v _ s _ => hmax' v s⟩
  filter_upwards [core hbox hN18 red hkm, hae] with v h1 h2
  rw [h2]; exact h1

/-! ### The linear profile is an equilibrium (the hypotheses are satisfiable) -/

/-- Regression for a linear order, by Gaussian integration by parts. -/
lemma kp_linear (s y : ℝ) : kp (fun v => s * v) y = s / (1 + s ^ 2) * y := by
  have hQ : Measurable fun v : ℝ => s * v := by fun_prop
  have i0 := Dn_int hQ y
  have i1 := int_lw hQ EG.id y
  have hd : ∀ v, HasDerivAt (fun v => E v * lw (s * v) y)
      (E v * (s * y * lw (s * v) y - (1 + s ^ 2) * (v * lw (s * v) y))) v := by
    intro v
    have h1 : HasDerivAt (fun v => s * v * y - (s * v) ^ 2 / 2) (s * y - s ^ 2 * v) v := by
      have a1 : HasDerivAt (fun v => s * v * y) (s * y) v := by
        simpa using ((hasDerivAt_id v).const_mul s).mul_const y
      have a2 : HasDerivAt (fun v => (s * v) ^ 2 / 2) (s ^ 2 * v) v := by
        have : (fun v : ℝ => (s * v) ^ 2 / 2) = fun v => s ^ 2 / 2 * v ^ 2 := by ext w; ring
        rw [this]
        refine ((hasDerivAt_pow 2 v).const_mul (s ^ 2 / 2)).congr_deriv ?_
        push_cast; ring
      exact a1.sub a2
    refine ((hasDerivAt_E v).mul h1.exp).congr_deriv ?_
    unfold lw; ring
  have j0 := (gam_int_iff _).1 i0
  have j1 : Integrable (fun v => s * y * lw (s * v) y - (1 + s ^ 2) * (v * lw (s * v) y)) gam :=
    isub (i0.const_mul _) (i1.const_mul _)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd ((gam_int_iff _).1 j1) j0
  have h1 : ∫ v, (s * y * lw (s * v) y - (1 + s ^ 2) * (v * lw (s * v) y)) ∂gam = 0 := by
    rw [gam_integral, h0, mul_zero]
  rw [integral_sub (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul] at h1
  have h2 : s * y * Dn (fun v => s * v) y - (1 + s ^ 2) * Nm (fun v => s * v) y = 0 := h1
  have h3 := Dn_pos hQ y
  have h4 : (0:ℝ) < 1 + s ^ 2 := by positivity
  unfold kp
  rw [div_eq_iff h3.ne']
  field_simp; linarith

/-- **Existence.** For every `N ≥ 1`, the profile `x_i(v) = v/√N` with price `p(y) = √N/(N+1) y` is an
equilibrium, and its aggregate order is continuous: the hypotheses of `kyle_unique_continuous` are satisfiable. -/
theorem linear_isEquilibrium (hV : Measurable V) (hU : Measurable U) (lawV : μ.map V = gaussianReal 0 1)
    (lawU : μ.map U = gaussianReal 0 1) (indep : IndepFun V U μ) {N : ℕ} (hN : 1 ≤ N) :
    KyleEquilibrium μ V U (fun (_ : Fin N) v => v / √N) (fun y => √N / (N + 1) * y) := by
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hs0 : 0 < √(N:ℝ) := Real.sqrt_pos.2 hNp
  have hs := Real.sq_sqrt hNp.le
  have hsum : (fun v : ℝ => ∑ _i : Fin N, v / √(N:ℝ)) = fun v => √N * v := by
    ext v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_assoc', div_eq_iff hs0.ne']; linear_combination -v * hs
  have hkp : kp (fun v => √(N:ℝ) * v) = fun y => √N / (N + 1) * y := by
    ext y; rw [kp_linear, hs, add_comm]
  have hm : KyleMarket μ V U (fun v => ∑ _i : Fin N, v / √(N:ℝ)) (fun y => √N / (N + 1) * y) := by
    refine ⟨hV, hU, lawV, lawU, indep, by fun_prop, by fun_prop, ?_⟩
    have := kp_condExp hV hU lawV lawU indep (Q := fun v => √(N:ℝ) * v) (by fun_prop)
    rw [hkp] at this
    simpa only [congrFun hsum] using this
  refine ⟨fun i => by fun_prop, hm, Eventually.of_forall fun v i ξ => ?_⟩
  have hPb : ∀ t, Pb (kp fun v => ∑ _i : Fin N, v / √(N:ℝ)) t = √N / (N + 1) * t := by
    intro t
    rw [hsum, hkp]; unfold Pb
    rw [integral_const_mul, integral_add (integrable_const _) EG.id.integrable, integral_id_gam]; simp
  rw [hm.payoff_eq, hm.payoff_eq, hPb, hPb]
  have hX : ∑ j ∈ Finset.univ.erase i, v / √(N:ℝ) = √N * v - v / √N := by
    have h1 := Finset.sum_erase_add Finset.univ (fun _ : Fin N => v / √(N:ℝ)) (Finset.mem_univ i)
    have h2 := congrFun hsum v
    linarith
  rw [hX]
  set w := v / √(N:ℝ) with hw
  have hv : v = √N * w := by rw [hw]; field_simp
  have key : w * (v - √N / (N + 1) * (√N * v - w + w)) - ξ * (v - √N / (N + 1) * (√N * v - w + ξ))
      = √N / (N + 1) * (ξ - w) ^ 2 := by
    have hvv : √(N:ℝ) * v = N * w := by rw [hv]; linear_combination w * hs
    rw [hvv, hv]
    clear_value w
    field_simp; ring
  have : 0 ≤ √(N:ℝ) / (N + 1) * (ξ - w) ^ 2 := by positivity
  linarith

/-- A Gaussian market exists (on `ℝ × ℝ`). -/
theorem exists_market : ∃ (V U : ℝ × ℝ → ℝ), Measurable V ∧ Measurable U ∧ rho.map V = gaussianReal 0 1 ∧
    rho.map U = gaussianReal 0 1 ∧ IndepFun V U rho := by
  refine ⟨Prod.fst, Prod.snd, measurable_fst, measurable_snd, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp

end V77KyleU

#print axioms V77KyleU.core
#print axioms V77KyleU.kyle_unique_continuous
#print axioms V77KyleU.kyle_unique_potential
#print axioms V77KyleU.linear_isEquilibrium
#print axioms V77KyleU.exists_market
