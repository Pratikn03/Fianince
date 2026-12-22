import Proofs.Formal.V77_ReactingAtom

/-!
# rem:gab_pods: pods that respond separately leave no atom at low rates

* `pods_equilibrium`: for `M ≥ 2` pods with independent flows of one law with density at most `D₀`, and
  `τ < b/(2D₀)`, one map `x`, used by all pods, is every pod's unique best response at every value of its own
  flow.  Its slopes lie in `[1 - 2τD₀/b, 1]`, and the unit's flow has a law with at most `D h`,
  `D = D₀/(1 - 2τD₀/b)`, on every interval of length `h`.
* `pods_no_lock`: so `p = P(u₀ = 0) = 0`, and no strategy with mean zero, independent of the pods' flows and
  with positive unit profit, is locked.

Differences from print.
* The proof does not use the Schauder-Tychonoff theorem (not in Mathlib).  The equilibrium is a minimizer, over
  the compact set of maps with these slopes, of one joint objective (`team`): all pods' friction plus the fee on
  the unit's flow.  Its first-order condition at such a map is every pod's own.
* The density of the pods' flows need not be symmetric.  That the map is odd, used only in the printed proof,
  is not asserted.
* "Density bounded by `D₀`" is `law ≤ D₀ · Lebesgue`.  `0 ≤ τ` includes the zero rate.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Real NNReal

namespace V77Pods

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ## Interval bounds (a density bounded by `D`) -/

/-- `U` puts at most `D h` on every interval of length `h`. -/
def Conc (P : Measure Ω) (U : Ω → ℝ) (D : ℝ) : Prop := ∀ a h : ℝ, 0 ≤ h → P.real {ω | U ω ∈ Icc a (a + h)} ≤ D * h

omit [IsProbabilityMeasure P] in
/-- A law with density bounded by `D₀` (stated as `law ≤ D₀ · Lebesgue`) satisfies `Conc`. -/
lemma conc_of_law {U : Ω → ℝ} (hU : Measurable U) {D : ℝ≥0} (h : P.map U ≤ (D : ENNReal) • volume) : Conc P U D := by
  intro a l hl
  have h1 := h (Icc a (a + l))
  rw [Measure.map_apply hU measurableSet_Icc, Measure.smul_apply, Real.volume_Icc, smul_eq_mul, add_sub_cancel_left] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hl] at h2
  exact h2

lemma Conc.nonneg {U : Ω → ℝ} {D : ℝ} (h : Conc P U D) : 0 ≤ D := by
  have := h 0 1 zero_le_one
  rw [mul_one] at this; exact measureReal_nonneg.trans this

omit [IsProbabilityMeasure P] in
lemma Conc.atomless [IsFiniteMeasure P] {U : Ω → ℝ} {D : ℝ} (h : Conc P U D) (a : ℝ) : P.real {ω | U ω = a} = 0 := by
  have := h a 0 le_rfl
  simp only [add_zero, Icc_self, mem_singleton_iff, mul_zero] at this
  exact le_antisymm this measureReal_nonneg

lemma Conc.add {U R : Ω → ℝ} {D : ℝ} (h : Conc P U D) (hU : Measurable U) (hR : Measurable R) (hi : IndepFun U R P) :
    Conc P (fun ω => U ω + R ω) D := by
  intro a l hl
  have hD := h.nonneg
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ Icc a (a + l)} := measurableSet_Icc.preimage (measurable_fst.add measurable_snd)
  have e : P {ω | U ω + R ω ∈ Icc a (a + l)} = ((P.map U).prod (P.map R)) {p : ℝ × ℝ | p.1 + p.2 ∈ Icc a (a + l)} := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hR.aemeasurable).1 hi, Measure.map_apply (hU.prodMk hR) hs]; rfl
  have : P {ω | U ω + R ω ∈ Icc a (a + l)} ≤ ENNReal.ofReal (D * l) := by
    rw [e, Measure.prod_apply_symm hs]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (D * l) ∂(P.map R) := by
          refine lintegral_mono fun r => ?_
          have e2 : (fun u : ℝ => (u, r)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ Icc a (a + l)} = Icc (a - r) (a - r + l) := by
            ext u; simp only [mem_preimage, mem_ofPred_eq, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
          show (P.map U) ((fun u : ℝ => (u, r)) ⁻¹' _) ≤ _
          rw [e2, Measure.map_apply hU measurableSet_Icc, ← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (h _ _ hl)
      _ = _ := by simp
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) this

/-- Integrating over one of two independent variables first. -/
lemma fub {U R : Ω → ℝ} (hU : Measurable U) (hR : Measurable R) (hi : IndepFun U R P) {F : ℝ → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F)) {C : ℝ} (hC : ∀ u r, |F u r| ≤ C) :
    ∫ ω, F (U ω) (R ω) ∂P = ∫ ω, (∫ ω', F (U ω) (R ω') ∂P) ∂P := by
  have hm := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hR.aemeasurable).1 hi
  have e1 : ∫ ω, F (U ω) (R ω) ∂P = ∫ p, Function.uncurry F p ∂((P.map U).prod (P.map R)) := by
    rw [← hm, integral_map (hU.prodMk hR).aemeasurable hF.aestronglyMeasurable]; rfl
  have hint : Integrable (Function.uncurry F) ((P.map U).prod (P.map R)) :=
    Integrable.of_bound hF.aestronglyMeasurable (C := C) (Eventually.of_forall fun p => hC _ _)
  rw [e1, integral_prod _ hint, integral_map hU.aemeasurable hint.integral_prod_left.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  exact integral_map hR.aemeasurable (hF.comp measurable_prodMk_left).aestronglyMeasurable

/-! ## One pod's problem -/

/-- Pod's objective: `b/2 (x - y)² + τ E[|x + Z| - |Z|]`. -/
noncomputable def podObj (P : Measure Ω) (Z : Ω → ℝ) (b τ y x : ℝ) : ℝ :=
  b / 2 * (x - y) ^ 2 + τ * ∫ ω, (|x + Z ω| - |Z ω|) ∂P

/-- `E sgn(x + Z)`. -/
noncomputable def rho (P : Measure Ω) (Z : Ω → ℝ) (x : ℝ) : ℝ := ∫ ω, Real.sign (x + Z ω) ∂P

lemma sign_meas : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma sign_abs (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_neg h]; norm_num
  · rw [h, Real.sign_zero]; norm_num
  · rw [Real.sign_of_pos h]; norm_num

lemma sign_mono : Monotone Real.sign := by
  intro x y hxy
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_neg h]; exact (abs_le.1 (sign_abs y)).1
  · subst h
    rcases hxy.eq_or_lt with h | h
    · rw [← h]
    · rw [Real.sign_of_pos h, Real.sign_zero]; norm_num
  · rw [Real.sign_of_pos h, Real.sign_of_pos (h.trans_le hxy)]

/-- Subgradient inequality of `|·|`. -/
lemma abs_sub_ge (a a' : ℝ) : Real.sign a * (a' - a) ≤ |a'| - |a| := by
  have h1 : Real.sign a * a = |a| := by
    rcases lt_trichotomy a 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [h]; simp
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have h2 : Real.sign a * a' ≤ |a'| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (sign_abs a)
  linarith

lemma sign_int {Z : Ω → ℝ} (hZ : Measurable Z) (x : ℝ) : Integrable (fun ω => Real.sign (x + Z ω)) P :=
  Integrable.of_bound (C := 1) (sign_meas.comp (hZ.const_add x)).aestronglyMeasurable (Eventually.of_forall fun _ => sign_abs _)

lemma fee_int {Z : Ω → ℝ} (hZ : Measurable Z) (x : ℝ) : Integrable (fun ω => |x + Z ω| - |Z ω|) P := by
  refine Integrable.of_bound (C := |x|) ((hZ.const_add x).abs.sub hZ.abs).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have := abs_abs_sub_abs_le (x + Z ω) (Z ω)
  rwa [add_sub_cancel_right] at this

lemma rho_abs {Z : Ω → ℝ} (x : ℝ) : |rho P Z x| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => Real.sign (x + Z ω)) (C := 1) (Eventually.of_forall fun ω => sign_abs _)
  rw [probReal_univ, mul_one] at this
  exact this

lemma rho_mono {Z : Ω → ℝ} (hZ : Measurable Z) : Monotone (rho P Z) := fun x y hxy =>
  integral_mono (sign_int hZ x) (sign_int hZ y) fun _ => sign_mono (by linarith)

lemma rho_lip {Z : Ω → ℝ} (hZ : Measurable Z) {D : ℝ} (hD : Conc P Z D) {x y : ℝ} (hxy : x ≤ y) :
    rho P Z y - rho P Z x ≤ 2 * D * (y - x) := by
  have hm : MeasurableSet {ω | Z ω ∈ Icc (-y) (-y + (y - x))} := hZ measurableSet_Icc
  unfold rho
  rw [← integral_sub (sign_int hZ y) (sign_int hZ x)]
  calc _ ≤ ∫ ω, {ω | Z ω ∈ Icc (-y) (-y + (y - x))}.indicator (fun _ => (2 : ℝ)) ω ∂P := by
        refine integral_mono ((sign_int hZ y).sub (sign_int hZ x)) ((integrable_const _).indicator hm) fun ω => ?_
        show Real.sign (y + Z ω) - Real.sign (x + Z ω) ≤ _
        by_cases h : ω ∈ {ω | Z ω ∈ Icc (-y) (-y + (y - x))}
        · rw [indicator_of_mem h]
          linarith [(abs_le.1 (sign_abs (y + Z ω))).2, (abs_le.1 (sign_abs (x + Z ω))).1]
        · rw [indicator_of_notMem h]
          have h' : ¬ (-y ≤ Z ω ∧ Z ω ≤ -y + (y - x)) := h
          rcases lt_or_ge (Z ω) (-y) with h1 | h1
          · rw [Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith)]; norm_num
          · have h2 : -y + (y - x) < Z ω := by by_contra hn; exact h' ⟨h1, not_lt.1 hn⟩
            rw [Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith)]; norm_num
    _ = 2 * P.real {ω | Z ω ∈ Icc (-y) (-y + (y - x))} := by
        rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * (D * (y - x)) := by gcongr; exact hD _ _ (by linarith)
    _ = _ := by ring

/-- A point that solves the first-order condition is the unique minimizer. -/
lemma foc_min {Z : Ω → ℝ} (hZ : Measurable Z) {b τ y x : ℝ} (hτ : 0 ≤ τ)
    (h : b * (x - y) + τ * rho P Z x = 0) (z : ℝ) :
    podObj P Z b τ y x + b / 2 * (z - x) ^ 2 ≤ podObj P Z b τ y z := by
  have h1 : rho P Z x * (z - x) ≤ ∫ ω, (|z + Z ω| - |Z ω|) ∂P - ∫ ω, (|x + Z ω| - |Z ω|) ∂P := by
    rw [← integral_sub (fee_int hZ z) (fee_int hZ x)]; unfold rho; rw [← integral_mul_const]
    refine integral_mono ((sign_int hZ x).mul_const _) ((fee_int hZ z).sub (fee_int hZ x)) fun ω => ?_
    have := abs_sub_ge (x + Z ω) (z + Z ω)
    simp only [Pi.sub_apply]
    calc _ = Real.sign (x + Z ω) * (z + Z ω - (x + Z ω)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h2 := mul_le_mul_of_nonneg_left h1 hτ
  have h3 : (b * (x - y) + τ * rho P Z x) * (z - x) = 0 := by rw [h, zero_mul]
  unfold podObj; nlinarith

/-- Admissible maps: slopes in `[c₀, 1]`, at distance at most `K` from the identity. -/
def Adm (c0 K : ℝ) (x : ℝ → ℝ) : Prop :=
  (∀ y z, y ≤ z → c0 * (z - y) ≤ x z - x y ∧ x z - x y ≤ z - y) ∧ ∀ y, |x y - y| ≤ K

lemma Adm.lip {c0 K : ℝ} (hc : 0 ≤ c0) {x : ℝ → ℝ} (h : Adm c0 K x) : LipschitzWith 1 x := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total y z with hyz | hyz
  · obtain ⟨h1, h2⟩ := h.1 y z hyz
    have := mul_nonneg hc (sub_nonneg.2 hyz)
    rw [abs_sub_comm, abs_sub_comm y, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact h2
  · obtain ⟨h1, h2⟩ := h.1 z y hyz
    have := mul_nonneg hc (sub_nonneg.2 hyz)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact h2

/-- **Best response**: it exists for every flow and is an admissible map. -/
lemma best {Z : Ω → ℝ} (hZ : Measurable Z) {D b τ : ℝ} (hD : Conc P Z D) (hb : 0 < b) (hτ : 0 ≤ τ) :
    ∃ B : ℝ → ℝ, (∀ y, b * (B y - y) + τ * rho P Z (B y) = 0) ∧ Adm (1 + 2 * τ * D / b)⁻¹ (τ / b) B := by
  have hD0 := hD.nonneg
  have hcont : Continuous (rho P Z) := by
    have : LipschitzWith (2 * D).toNNReal (rho P Z) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      rcases le_total x y with h | h
      · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 (rho_mono hZ h)), abs_of_nonneg (by linarith)]
        exact rho_lip hZ hD h
      · rw [abs_of_nonneg (sub_nonneg.2 (rho_mono hZ h)), abs_of_nonneg (by linarith)]
        exact rho_lip hZ hD h
    exact this.continuous
  have ex : ∀ y, ∃ x, b * (x - y) + τ * rho P Z x = 0 := fun y => by
    have hc : Continuous fun x => b * (x - y) + τ * rho P Z x := by fun_prop
    have hK : 0 ≤ τ / b := by positivity
    have e : b * (τ / b) = τ := by field_simp
    have := intermediate_value_Icc (show y - τ / b ≤ y + τ / b by linarith) hc.continuousOn
    obtain ⟨x, -, hx⟩ := this (show (0 : ℝ) ∈ Icc _ _ from by
      constructor
      · have := mul_le_mul_of_nonneg_left (abs_le.1 (rho_abs (P := P) (Z := Z) (y - τ / b))).2 hτ
        rw [show y - τ / b - y = -(τ / b) by ring]; linarith
      · have := mul_le_mul_of_nonneg_left (abs_le.1 (rho_abs (P := P) (Z := Z) (y + τ / b))).1 hτ
        rw [show y + τ / b - y = τ / b by ring]; linarith)
    exact ⟨x, hx⟩
  choose B hB using ex
  refine ⟨B, hB, fun y z hyz => ?_, fun y => ?_⟩
  · have h1 := hB y; have h2 := hB z
    have hmon : B y ≤ B z := by
      by_contra hn; push Not at hn
      have := mul_le_mul_of_nonneg_left (rho_mono (P := P) hZ hn.le) hτ
      nlinarith [mul_pos hb (sub_pos.2 hn), mul_nonneg hb.le (sub_nonneg.2 hyz)]
    have a1 := mul_le_mul_of_nonneg_left (rho_mono (P := P) hZ hmon) hτ
    have a2 := mul_le_mul_of_nonneg_left (rho_lip hZ hD hmon) hτ
    constructor
    · rw [inv_mul_le_iff₀ (by positivity)]
      have : (1 + 2 * τ * D / b) * (B z - B y) * b = (b + 2 * τ * D) * (B z - B y) := by field_simp
      nlinarith
    · nlinarith
  · have h1 := hB y
    rw [le_div_iff₀ hb, show |B y - y| * b = |b * (B y - y)| by rw [abs_mul, abs_of_pos hb, mul_comm],
      show b * (B y - y) = -(τ * rho P Z (B y)) by linarith, abs_neg, abs_mul, abs_of_nonneg hτ]
    exact mul_le_of_le_one_right hτ (rho_abs _)

/-- An admissible map keeps a bounded density. -/
lemma Adm.conc {c0 K : ℝ} (hc : 0 < c0) {x : ℝ → ℝ} (h : Adm c0 K x) {U : Ω → ℝ} {D : ℝ}
    (hD : Conc P U D) : Conc P (fun ω => x (U ω)) (D / c0) := by
  intro a l hl
  have hK : 0 ≤ K := (abs_nonneg _).trans (h.2 0)
  obtain ⟨α, -, hα⟩ := intermediate_value_Icc (show a - K ≤ a + K by linarith) (h.lip hc.le).continuous.continuousOn
    (show a ∈ Icc _ _ from ⟨by linarith [(abs_le.1 (h.2 (a - K))).2], by linarith [(abs_le.1 (h.2 (a + K))).1]⟩)
  refine (measureReal_mono (s₂ := {ω | U ω ∈ Icc α (α + l / c0)}) fun ω hω => ?_).trans ((hD α (l / c0) (by positivity)).trans (le_of_eq (by ring)))
  obtain ⟨h1, h2⟩ : a ≤ x (U ω) ∧ x (U ω) ≤ a + l := hω
  constructor
  · by_contra hn; push Not at hn
    have := (h.1 _ _ hn.le).1
    have := mul_pos hc (sub_pos.2 hn)
    linarith
  · by_contra hn; push Not at hn
    have h3 : 0 ≤ l / c0 := by positivity
    have := (h.1 α (U ω) (by linarith)).1
    have h4 : l < c0 * (U ω - α) := by rw [mul_comm, ← div_lt_iff₀ hc]; linarith
    linarith

/-! ## The pods' game -/

variable {M : ℕ} {Y : Fin M → Ω → ℝ}

/-- The other pods' flow. -/
def others (Y : Fin M → Ω → ℝ) (x : ℝ → ℝ) (m : Fin M) (ω : Ω) : ℝ := ∑ k ∈ Finset.univ.erase m, x (Y k ω)

/-- The unit's flow. -/
def unit (Y : Fin M → Ω → ℝ) (x : ℝ → ℝ) (ω : Ω) : ℝ := ∑ k, x (Y k ω)

omit [MeasurableSpace Ω] in
lemma unit_eq (x : ℝ → ℝ) (m : Fin M) (ω : Ω) : unit Y x ω = x (Y m ω) + others Y x m ω :=
  (Finset.add_sum_erase _ (fun k => x (Y k ω)) (Finset.mem_univ m)).symm

lemma others_meas (hY : ∀ m, Measurable (Y m)) {x : ℝ → ℝ} (hx : Measurable x) (m : Fin M) : Measurable (others Y x m) :=
  Finset.measurable_sum _ fun k _ => hx.comp (hY k)

lemma others_indep (hY : ∀ m, Measurable (Y m)) (hi : iIndepFun Y P) {x : ℝ → ℝ} (hx : Measurable x) (m : Fin M) :
    IndepFun (Y m) (others Y x m) P := by
  classical
  have h1 := hi.comp (fun k => if k = m then id else x) (fun k => by split_ifs; exacts [measurable_id, hx])
  have hm : ∀ k, Measurable ((fun k => if k = m then id else x) k ∘ Y k) := fun k => by
    refine Measurable.comp ?_ (hY k); dsimp only; split_ifs; exacts [measurable_id, hx]
  have h2 := h1.indepFun_finsetSum_of_notMem hm (s := Finset.univ.erase m) (i := m) (Finset.notMem_erase _ _)
  have e1 : (∑ k ∈ Finset.univ.erase m, (fun k => if k = m then id else x) k ∘ Y k) = others Y x m := by
    funext ω
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [Finset.ne_of_mem_erase hk]
  have e2 : (fun k => if k = m then id else x) m ∘ Y m = Y m := by simp
  rw [e1, e2] at h2
  exact h2.symm

/-- All pods face the same law. -/
lemma others_law (hY : ∀ m, Measurable (Y m)) (hi : iIndepFun Y P) {ν : Measure ℝ} (hν : ∀ m, P.map (Y m) = ν)
    {x : ℝ → ℝ} (hx : Measurable x) (m n : Fin M) : P.map (others Y x m) = P.map (others Y x n) := by
  have h1 := hi.comp (fun _ => x) fun _ => hx
  have key : ∀ m t, charFun (P.map (others Y x m)) t = charFun (ν.map x) t ^ (M - 1) := fun m t => by
    have h2 := (h1.restrict (Finset.univ.erase m : Finset (Fin M))).charFun_map_fun_finsetSum_eq_prod
      (fun k _ => (hx.comp (hY k)).aemeasurable)
    have h4 := congrFun h2 t
    rw [Finset.prod_apply, Finset.prod_congr rfl fun k _ => by rw [← Measure.map_map hx (hY k), hν], Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin] at h4
    exact h4
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [key, key]

omit [IsProbabilityMeasure P] in
lemma rho_law {Z Z' : Ω → ℝ} (hZ : Measurable Z) (hZ' : Measurable Z') (h : P.map Z = P.map Z') : rho P Z = rho P Z' := by
  funext x
  have e : ∀ {Z : Ω → ℝ}, Measurable Z → rho P Z x = ∫ z, Real.sign (x + z) ∂(P.map Z) := fun hZ =>
    (integral_map hZ.aemeasurable (sign_meas.comp (measurable_const_add x)).aestronglyMeasurable).symm
  rw [e hZ, e hZ', h]

/-- The joint objective whose minimizer over admissible maps is an equilibrium. -/
noncomputable def team (Y : Fin M → Ω → ℝ) (b τ : ℝ) (x : ℝ → ℝ) (ω : Ω) : ℝ :=
  ∑ m, b / 2 * (x (Y m ω) - Y m ω) ^ 2 + τ * (|unit Y x ω| - |∑ m, Y m ω|)

lemma team_meas (hY : ∀ m, Measurable (Y m)) (b τ : ℝ) {x : ℝ → ℝ} (hx : Measurable x) : Measurable (team Y b τ x) := by
  unfold team unit
  have : ∀ m, Measurable fun ω => x (Y m ω) := fun m => hx.comp (hY m)
  fun_prop

omit [MeasurableSpace Ω] in
lemma team_bd {b τ c0 K : ℝ} (hb : 0 < b) (hτ : 0 ≤ τ) {x : ℝ → ℝ} (h : Adm c0 K x) (ω : Ω) :
    |team Y b τ x ω| ≤ M * (b / 2 * K ^ 2) + τ * (M * K) := by
  have h1 : ∀ m ∈ (Finset.univ : Finset (Fin M)), b / 2 * (x (Y m ω) - Y m ω) ^ 2 ≤ b / 2 * K ^ 2 := fun m _ => by
    rw [← sq_abs]; gcongr; exact h.2 _
  have h2 := Finset.sum_le_card_nsmul _ _ _ h1
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : 0 ≤ ∑ m, b / 2 * (x (Y m ω) - Y m ω) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have h4 : |(|unit Y x ω| - |∑ m, Y m ω|)| ≤ M * K := by
    refine (abs_abs_sub_abs_le _ _).trans ?_
    unfold unit
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin M)) (fun m => |x (Y m ω) - Y m ω|) K fun m _ => h.2 _
    rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  unfold team
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg h3]; exact h2
  · rw [abs_mul, abs_of_nonneg hτ]; gcongr

lemma team_int (hY : ∀ m, Measurable (Y m)) {b τ c0 K : ℝ} (hb : 0 < b) (hτ : 0 ≤ τ) (hc : 0 ≤ c0) {x : ℝ → ℝ} (h : Adm c0 K x) :
    Integrable (team Y b τ x) P :=
  Integrable.of_bound (C := M * (b / 2 * K ^ 2) + τ * (M * K)) (team_meas hY b τ (h.lip hc).continuous.measurable).aestronglyMeasurable (Eventually.of_forall fun ω => team_bd hb hτ h ω)

/-- The admissible maps are compact for locally uniform convergence. -/
lemma adm_compact {c0 K : ℝ} (hc : 0 ≤ c0) : IsCompact {x : C(ℝ, ℝ) | Adm c0 K x} := by
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ ?_
  · have e : ContinuousMap.toFun '' {x : C(ℝ, ℝ) | Adm c0 K x} = {x : ℝ → ℝ | Adm c0 K x} := by
      ext x; constructor
      · rintro ⟨f, hf, rfl⟩; exact hf
      · intro h; exact ⟨⟨x, (h.lip hc).continuous⟩, h, rfl⟩
    rw [e]
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun y => isCompact_Icc (a := y - K) (b := y + K)) ?_ ?_
    · have : {x : ℝ → ℝ | Adm c0 K x} = (⋂ y, ⋂ z, ⋂ (_ : y ≤ z), {x : ℝ → ℝ | c0 * (z - y) ≤ x z - x y} ∩ {x : ℝ → ℝ | x z - x y ≤ z - y}) ∩
          ⋂ y, {x : ℝ → ℝ | |x y - y| ≤ K} := by
        ext x; simp [Adm]
      rw [this]
      refine IsClosed.inter (isClosed_iInter fun y => isClosed_iInter fun z => isClosed_iInter fun _ => IsClosed.inter ?_ ?_) (isClosed_iInter fun y => ?_)
      · exact isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_le (by fun_prop) (by fun_prop)
    · intro x hx y _
      have := abs_le.1 (hx.2 y)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · refine (LipschitzWith.uniformEquicontinuous _ 1 ?_).equicontinuous
    rintro ⟨x, hx⟩; exact hx.lip hc

lemma exists_min (hY : ∀ m, Measurable (Y m)) {b τ c0 K : ℝ} (hb : 0 < b) (hτ : 0 ≤ τ) (hc : 0 ≤ c0) (hc1 : c0 ≤ 1) (hK : 0 ≤ K) :
    ∃ x : ℝ → ℝ, Adm c0 K x ∧ ∀ z, Adm c0 K z → ∫ ω, team Y b τ x ω ∂P ≤ ∫ ω, team Y b τ z ω ∂P := by
  have hne : {x : C(ℝ, ℝ) | Adm c0 K x}.Nonempty := ⟨ContinuousMap.id ℝ, fun y z hyz =>
    ⟨mul_le_of_le_one_left (sub_nonneg.2 hyz) hc1, le_rfl⟩, fun y => by simpa using hK⟩
  have hcont : ContinuousOn (fun x : C(ℝ, ℝ) => ∫ ω, team Y b τ x ω ∂P) {x : C(ℝ, ℝ) | Adm c0 K x} := by
    refine continuousOn_of_dominated (bound := fun _ => M * (b / 2 * K ^ 2) + τ * (M * K)) (fun x _ => (team_meas hY b τ x.continuous.measurable).aestronglyMeasurable)
      (fun x hx => Eventually.of_forall fun ω => team_bd hb hτ hx ω) (integrable_const _) (Eventually.of_forall fun ω => ?_)
    refine Continuous.continuousOn ?_
    unfold team unit
    fun_prop
  obtain ⟨x, hx, hmin⟩ := (adm_compact hc).exists_isMinOn hne hcont
  exact ⟨x, hx, fun z hz => hmin (show (⟨z, (hz.lip hc).continuous⟩ : C(ℝ, ℝ)) ∈ _ from hz)⟩

lemma adm_mix {c0 K : ℝ} {x B : ℝ → ℝ} (hx : Adm c0 K x) (hB : Adm c0 K B) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Adm c0 K fun y => x y + t * (B y - x y) := by
  refine ⟨fun y z hyz => ?_, fun y => ?_⟩
  · obtain ⟨a1, a2⟩ := hx.1 y z hyz; obtain ⟨b1, b2⟩ := hB.1 y z hyz
    have s : 0 ≤ 1 - t := by linarith
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left a1 s, mul_le_mul_of_nonneg_left b1 h0]
    · nlinarith [mul_le_mul_of_nonneg_left a2 s, mul_le_mul_of_nonneg_left b2 h0]
  · have s : 0 ≤ 1 - t := by linarith
    rw [show x y + t * (B y - x y) - y = (1 - t) * (x y - y) + t * (B y - y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg s, abs_of_nonneg h0]
    nlinarith [mul_le_mul_of_nonneg_left (hx.2 y) s, mul_le_mul_of_nonneg_left (hB.2 y) h0]

/-- First-order condition of the joint problem in the direction of another admissible map. -/
lemma team_foc (hY : ∀ m, Measurable (Y m)) {b τ c0 K : ℝ} (hb : 0 < b) (hτ : 0 ≤ τ) (hc : 0 ≤ c0) {x B : ℝ → ℝ}
    (hx : Adm c0 K x) (hB : Adm c0 K B) (h0 : P.real {ω | unit Y x ω = 0} = 0)
    (hmin : ∀ z, Adm c0 K z → ∫ ω, team Y b τ x ω ∂P ≤ ∫ ω, team Y b τ z ω ∂P) :
    0 ≤ ∫ ω, ∑ m, (b * (x (Y m ω) - Y m ω) + τ * Real.sign (unit Y x ω)) * (B (Y m ω) - x (Y m ω)) ∂P := by
  have hxm := (hx.lip hc).continuous.measurable
  have hBm := (hB.lip hc).continuous.measurable
  have hK : 0 ≤ K := (abs_nonneg _).trans (hx.2 0)
  have hh : ∀ y, |B y - x y| ≤ 2 * K := fun y => by
    have := abs_sub (B y - y) (x y - y)
    rw [sub_sub_sub_cancel_right] at this; linarith [hx.2 y, hB.2 y]
  have mx : ∀ m, Measurable fun ω => x (Y m ω) := fun m => hxm.comp (hY m)
  have mB : ∀ m, Measurable fun ω => B (Y m ω) := fun m => hBm.comp (hY m)
  set G : ℝ → Ω → ℝ := fun t ω => ∑ m, (b * (x (Y m ω) - Y m ω) + t * (b / 2 * (B (Y m ω) - x (Y m ω))) +
    τ * Real.sign (unit Y (fun y => x y + t * (B y - x y)) ω)) * (B (Y m ω) - x (Y m ω)) with hG
  have uM : ∀ t, Measurable (unit Y fun y => x y + t * (B y - x y)) := fun t =>
    Finset.measurable_sum _ fun m _ => (mx m).add (((mB m).sub (mx m)).const_mul t)
  have ue : ∀ t ω, unit Y (fun y => x y + t * (B y - x y)) ω = unit Y x ω + t * ∑ m, (B (Y m ω) - x (Y m ω)) := fun t ω => by
    unfold unit; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have Gm : ∀ t, Measurable (G t) := fun t => by
    refine Finset.measurable_sum _ fun m _ => ?_
    have := sign_meas.comp (uM t)
    exact ((((mx m).sub (hY m)).const_mul b).add (((mB m).sub (mx m)).const_mul (b / 2) |>.const_mul t) |>.add (this.const_mul τ)).mul ((mB m).sub (mx m))
  have Gb : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ω, ‖G t ω‖ ≤ M * ((b * K + b / 2 * (2 * K) + τ) * (2 * K)) := by
    rintro t ⟨t0, t1⟩ ω
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin M)) (fun m => ‖(b * (x (Y m ω) - Y m ω) + t * (b / 2 * (B (Y m ω) - x (Y m ω))) +
      τ * Real.sign (unit Y (fun y => x y + t * (B y - x y)) ω)) * (B (Y m ω) - x (Y m ω))‖) ((b * K + b / 2 * (2 * K) + τ) * (2 * K)) fun m _ => by
        rw [norm_mul]
        refine mul_le_mul ?_ (hh _) (norm_nonneg _) (by positivity)
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [norm_mul, Real.norm_of_nonneg hb.le]; exact mul_le_mul_of_nonneg_left (hx.2 _) hb.le
        · rw [norm_mul, norm_mul, Real.norm_of_nonneg t0.le, Real.norm_of_nonneg (by positivity : 0 ≤ b / 2)]
          refine (mul_le_of_le_one_left (by positivity) t1.le).trans ?_
          exact mul_le_mul_of_nonneg_left (hh _) (by positivity)
        · rw [norm_mul, Real.norm_of_nonneg hτ]; exact mul_le_of_le_one_right hτ (sign_abs _)
    rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have Gi : ∀ t ∈ Ioo (0 : ℝ) 1, Integrable (G t) P := fun t ht =>
    Integrable.of_bound (C := M * ((b * K + b / 2 * (2 * K) + τ) * (2 * K))) (Gm t).aestronglyMeasurable (Eventually.of_forall fun ω => Gb t ht ω)
  have pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ ∫ ω, G t ω ∂P := by
    rintro t ⟨t0, t1⟩
    have hA := adm_mix hx hB t0.le t1.le
    have h1 := hmin _ hA
    have h2 : ∫ ω, team Y b τ (fun y => x y + t * (B y - x y)) ω ∂P - ∫ ω, team Y b τ x ω ∂P ≤ ∫ ω, t * G t ω ∂P := by
      rw [← integral_sub (team_int hY hb hτ hc hA) (team_int hY hb hτ hc hx)]
      refine integral_mono ((team_int hY hb hτ hc hA).sub (team_int hY hb hτ hc hx)) ((Gi t ⟨t0, t1⟩).const_mul t) fun ω => ?_
      show team Y b τ (fun y => x y + t * (B y - x y)) ω - team Y b τ x ω ≤ t * G t ω
      have s1 := abs_sub_ge (unit Y (fun y => x y + t * (B y - x y)) ω) (unit Y x ω)
      set σ := Real.sign (unit Y (fun y => x y + t * (B y - x y)) ω)
      have s2 : |unit Y (fun y => x y + t * (B y - x y)) ω| - |unit Y x ω| ≤ σ * (t * ∑ m, (B (Y m ω) - x (Y m ω))) := by
        have e := ue t ω
        rw [show unit Y x ω - unit Y (fun y => x y + t * (B y - x y)) ω = -(t * ∑ m, (B (Y m ω) - x (Y m ω))) by rw [e]; ring] at s1
        linarith
      have s3 := mul_le_mul_of_nonneg_left s2 hτ
      have s4 : t * G t ω = (∑ m, b / 2 * (x (Y m ω) + t * (B (Y m ω) - x (Y m ω)) - Y m ω) ^ 2 - ∑ m, b / 2 * (x (Y m ω) - Y m ω) ^ 2) +
          τ * (σ * (t * ∑ m, (B (Y m ω) - x (Y m ω)))) := by
        simp only [hG]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [s4]; unfold team; linarith
    rw [integral_const_mul] at h2
    by_contra hn; push Not at hn
    nlinarith [mul_neg_of_pos_of_neg t0 hn]
  have lim : Tendsto (fun t => ∫ ω, G t ω ∂P) (𝓝[>] 0)
      (𝓝 (∫ ω, ∑ m, (b * (x (Y m ω) - Y m ω) + τ * Real.sign (unit Y x ω)) * (B (Y m ω) - x (Y m ω)) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M * ((b * K + b / 2 * (2 * K) + τ) * (2 * K)))
      (Eventually.of_forall fun t => (Gm t).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using Eventually.of_forall fun ω => Gb t ht ω
    · have hne : ∀ᵐ ω ∂P, unit Y x ω ≠ 0 := by
        rw [ae_iff]; simp only [not_not]
        exact (measureReal_eq_zero_iff).1 h0
      filter_upwards [hne] with ω hω
      have c1 : Tendsto (fun t : ℝ => unit Y x ω + t * ∑ m, (B (Y m ω) - x (Y m ω))) (𝓝[>] 0) (𝓝 (unit Y x ω)) := by
        have : Continuous fun t : ℝ => unit Y x ω + t * ∑ m, (B (Y m ω) - x (Y m ω)) := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      have c2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.sign (unit Y (fun y => x y + t * (B y - x y)) ω) = Real.sign (unit Y x ω) := by
        rcases lt_or_gt_of_ne hω with h | h
        · filter_upwards [c1.eventually (gt_mem_nhds h)] with t ht
          rw [ue, Real.sign_of_neg ht, Real.sign_of_neg h]
        · filter_upwards [c1.eventually (lt_mem_nhds h)] with t ht
          rw [ue, Real.sign_of_pos ht, Real.sign_of_pos h]
      have c3 : Tendsto (fun t : ℝ => ∑ m, (b * (x (Y m ω) - Y m ω) + t * (b / 2 * (B (Y m ω) - x (Y m ω))) +
          τ * Real.sign (unit Y x ω)) * (B (Y m ω) - x (Y m ω))) (𝓝[>] 0)
          (𝓝 (∑ m, (b * (x (Y m ω) - Y m ω) + τ * Real.sign (unit Y x ω)) * (B (Y m ω) - x (Y m ω)))) := by
        have : Continuous fun t : ℝ => ∑ m, (b * (x (Y m ω) - Y m ω) + t * (b / 2 * (B (Y m ω) - x (Y m ω))) +
          τ * Real.sign (unit Y x ω)) * (B (Y m ω) - x (Y m ω)) := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      refine c3.congr' ?_
      filter_upwards [c2] with t ht
      simp only [hG, ht]
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using pos t ht

/-- **rem:gab_pods, the equilibrium.** `M ≥ 2` pods, flows independent with one law that has a density bounded
by `D₀`, `0 ≤ τ < b/(2D₀)`.  There is a map `x`, used by every pod, that is each pod's unique best response for
every value of its own flow; the unit's flow (and each pod's view of the others) has no atom. -/
theorem pods_equilibrium (hM : 2 ≤ M) (hY : ∀ m, Measurable (Y m)) (hi : iIndepFun Y P) {ν : Measure ℝ}
    (hν : ∀ m, P.map (Y m) = ν) {D0 : ℝ≥0} (hD : ν ≤ (D0 : ENNReal) • volume) {b τ : ℝ} (hb : 0 < b) (hτ : 0 ≤ τ)
    (hlow : 2 * D0 * τ < b) :
    ∃ x : ℝ → ℝ, Adm (1 - 2 * τ * D0 / b) (τ / b) x ∧
      (∀ m y z, podObj P (others Y x m) b τ y (x y) + b / 2 * (z - x y) ^ 2 ≤ podObj P (others Y x m) b τ y z) ∧
      Conc P (unit Y x) (D0 / (1 - 2 * τ * D0 / b)) ∧
      (∀ m, Conc P (others Y x m) (D0 / (1 - 2 * τ * D0 / b))) := by
  set c0 := 1 - 2 * τ * D0 / b with hc0
  have hD0 : (0 : ℝ) ≤ D0 := D0.2
  have hc : 0 < c0 := by rw [hc0, sub_pos, div_lt_one hb]; linarith
  have hc1 : c0 ≤ 1 := by rw [hc0]; have : 0 ≤ 2 * τ * D0 / b := by positivity
                          linarith
  have hK : 0 ≤ τ / b := by positivity
  have hcY : ∀ m, Conc P (Y m) D0 := fun m => conc_of_law (hY m) (by rw [hν]; exact hD)
  have hM0 : 0 < M := by omega
  let m0 : Fin M := ⟨0, hM0⟩
  -- densities of the flows under an admissible map
  have cO : ∀ x, Adm c0 (τ / b) x → ∀ m, Conc P (others Y x m) (D0 / c0) := fun x hx m => by
    have hxm := (hx.lip hc.le).continuous.measurable
    obtain ⟨j, hj⟩ : ∃ j : Fin M, j ≠ m := by
      have : Nontrivial (Fin M) := Fin.nontrivial_iff_two_le.2 hM
      exact exists_ne m
    have h1 := hi.comp (fun _ => x) fun _ => hxm
    have h2 := (h1.indepFun_finsetSum_of_notMem (fun k => hxm.comp (hY k)) (s := (Finset.univ.erase m).erase j) (i := j) (Finset.notMem_erase _ _)).symm
    have e : (∑ j ∈ (Finset.univ.erase m).erase j, x ∘ Y j) = fun ω => ∑ k ∈ (Finset.univ.erase m).erase j, x (Y k ω) := by
      funext ω; rw [Finset.sum_apply]; rfl
    rw [e] at h2
    have h3 := (hx.conc hc (hcY j)).add (hxm.comp (hY j)) (Finset.measurable_sum _ fun k _ => hxm.comp (hY k)) h2
    convert h3 using 2 with ω
    exact (Finset.add_sum_erase _ (fun k => x (Y k ω)) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)).symm
  have cU : ∀ x, Adm c0 (τ / b) x → Conc P (unit Y x) (D0 / c0) := fun x hx => by
    have hxm := (hx.lip hc.le).continuous.measurable
    have h1 := (hx.conc hc (hcY m0)).add (hxm.comp (hY m0)) (others_meas hY hxm m0)
      ((others_indep hY hi hxm m0).comp hxm measurable_id)
    rwa [show (fun ω => x (Y m0 ω) + others Y x m0 ω) = unit Y x from funext fun ω => (unit_eq x m0 ω).symm] at h1
  obtain ⟨x, hx, hmin⟩ := exists_min (P := P) hY hb hτ hc.le hc1 hK
  have hxm := (hx.lip hc.le).continuous.measurable
  obtain ⟨B, hB, hBA⟩ := best (others_meas hY hxm m0) (cO x hx m0) hb hτ
  have e0 : (1 + 2 * τ * (D0 / c0) / b)⁻¹ = c0 := by
    have : 1 + 2 * τ * (D0 / c0) / b = 1 / c0 := by
      field_simp
      rw [hc0]; field_simp; ring
    rw [this, one_div, inv_inv]
  rw [e0] at hBA
  have hBm := (hBA.lip hc.le).continuous.measurable
  have hr : ∀ m, rho P (others Y x m) = rho P (others Y x m0) := fun m =>
    rho_law (others_meas hY hxm _) (others_meas hY hxm _) (others_law hY hi hν hxm m m0)
  set r := rho P (others Y x m0)
  have rmono : Monotone r := rho_mono (others_meas hY hxm m0)
  have hh : ∀ y, |B y - x y| ≤ 2 * (τ / b) := fun y => by
    have := abs_sub (B y - y) (x y - y)
    rw [sub_sub_sub_cancel_right] at this; linarith [hx.2 y, hBA.2 y]
  have foc := team_foc (P := P) hY hb hτ hc.le hx hBA ((cU x hx).atomless 0) hmin
  have bdd : ∀ (g : Ω → ℝ), Measurable g → (∀ ω, |g ω| ≤ b * (τ / b) + τ) → ∀ m,
      Integrable (fun ω => g ω * (B (Y m ω) - x (Y m ω))) P := fun g hg hgb m => by
    refine Integrable.of_bound (C := (b * (τ / b) + τ) * (2 * (τ / b))) (hg.mul ((hBm.comp (hY m)).sub (hxm.comp (hY m)))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hgb ω) (hh _) (abs_nonneg _) (by positivity)
  have uM : Measurable (unit Y x) := Finset.measurable_sum _ fun m _ => hxm.comp (hY m)
  have b1 : ∀ m ω (s : ℝ), |s| ≤ 1 → |b * (x (Y m ω) - Y m ω) + τ * s| ≤ b * (τ / b) + τ := fun m ω s hs => by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hb]; exact mul_le_mul_of_nonneg_left (hx.2 _) hb.le
    · rw [abs_mul, abs_of_nonneg hτ]; exact mul_le_of_le_one_right hτ hs
  have i1 : ∀ m, Integrable (fun ω => (b * (x (Y m ω) - Y m ω) + τ * Real.sign (unit Y x ω)) * (B (Y m ω) - x (Y m ω))) P := fun m =>
    bdd _ ((((hxm.comp (hY m)).sub (hY m)).const_mul b).add ((sign_meas.comp uM).const_mul τ)) (fun ω => b1 m ω _ (sign_abs _)) m
  have hsq : ∀ m, Integrable (fun ω => (B (Y m ω) - x (Y m ω)) ^ 2) P := fun m => by
    refine Integrable.of_bound (C := (2 * (τ / b)) ^ 2) (((hBm.comp (hY m)).sub (hxm.comp (hY m))).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hh _) 2
  have one : ∀ m, ∫ ω, (b * (x (Y m ω) - Y m ω) + τ * Real.sign (unit Y x ω)) * (B (Y m ω) - x (Y m ω)) ∂P ≤
      -b * ∫ ω, (B (Y m ω) - x (Y m ω)) ^ 2 ∂P := fun m => by
    have f1 := fub (P := P) (hY m) (others_meas hY hxm m) (others_indep hY hi hxm m)
      (F := fun u z => (b * (x u - u) + τ * Real.sign (x u + z)) * (B u - x u)) (C := (b * (τ / b) + τ) * (2 * (τ / b))) (by
        have : Measurable fun p : ℝ × ℝ => Real.sign (x p.1 + p.2) := sign_meas.comp ((hxm.comp measurable_fst).add measurable_snd)
        exact ((((hxm.comp measurable_fst).sub measurable_fst).const_mul b).add (this.const_mul τ)).mul
          ((hBm.comp measurable_fst).sub (hxm.comp measurable_fst))) (fun u z => by
        rw [abs_mul]
        refine mul_le_mul ?_ (hh _) (abs_nonneg _) (by positivity)
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos hb]; exact mul_le_mul_of_nonneg_left (hx.2 _) hb.le
        · rw [abs_mul, abs_of_nonneg hτ]; exact mul_le_of_le_one_right hτ (sign_abs _))
    simp only [← unit_eq] at f1
    rw [f1, ← integral_const_mul]
    have f2 : ∀ ω, ∫ ω', (b * (x (Y m ω) - Y m ω) + τ * Real.sign (x (Y m ω) + others Y x m ω')) * (B (Y m ω) - x (Y m ω)) ∂P =
        (b * (x (Y m ω) - Y m ω) + τ * r (x (Y m ω))) * (B (Y m ω) - x (Y m ω)) := fun ω => by
      have h5 : ∫ ω', Real.sign (x (Y m ω) + others Y x m ω') ∂P = r (x (Y m ω)) := congrFun (hr m) _
      rw [integral_mul_const, integral_add (integrable_const _) ((sign_int (others_meas hY hxm m) _).const_mul τ), integral_const_mul τ,
        h5, integral_const, probReal_univ, one_smul]
    simp only [f2]
    refine integral_mono (bdd _ ((((hxm.comp (hY m)).sub (hY m)).const_mul b).add ((rmono.measurable.comp (hxm.comp (hY m))).const_mul τ))
      (fun ω => b1 m ω _ (rho_abs _)) m) ((hsq m).const_mul _) fun ω => ?_
    show (b * (x (Y m ω) - Y m ω) + τ * r (x (Y m ω))) * (B (Y m ω) - x (Y m ω)) ≤ -b * (B (Y m ω) - x (Y m ω)) ^ 2
    have g1 := hB (Y m ω)
    have g2 : 0 ≤ τ * ((r (B (Y m ω)) - r (x (Y m ω))) * (B (Y m ω) - x (Y m ω))) := by
      refine mul_nonneg hτ ?_
      rcases le_total (x (Y m ω)) (B (Y m ω)) with h | h
      · exact mul_nonneg (sub_nonneg.2 (rmono h)) (sub_nonneg.2 h)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (rmono h)) (sub_nonpos.2 h)
    have g3 : (b * (B (Y m ω) - Y m ω) + τ * r (B (Y m ω))) * (B (Y m ω) - x (Y m ω)) = 0 := by rw [g1, zero_mul]
    nlinarith
  rw [integral_finsetSum _ fun m _ => i1 m] at foc
  have sumle := foc.trans (Finset.sum_le_sum fun m _ => one m)
  rw [← Finset.mul_sum] at sumle
  have nn : ∀ m ∈ (Finset.univ : Finset (Fin M)), 0 ≤ ∫ ω, (B (Y m ω) - x (Y m ω)) ^ 2 ∂P := fun m _ => integral_nonneg fun _ => sq_nonneg _
  have z0 : ∑ m, ∫ ω, (B (Y m ω) - x (Y m ω)) ^ 2 ∂P = 0 := le_antisymm (by
    by_contra hn; push Not at hn; nlinarith [mul_pos hb hn]) (Finset.sum_nonneg nn)
  have ae1 : ∀ m, ∀ᵐ ω ∂P, B (Y m ω) = x (Y m ω) := fun m => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg nn).1 z0 m (Finset.mem_univ m)
    have h2 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hsq m)).1 h1
    filter_upwards [h2] with ω hω
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)
  have ae2 : ∀ᵐ ω ∂P, ∀ m, B (Y m ω) = x (Y m ω) := ae_all_iff.2 ae1
  have rB : ∀ m, rho P (others Y B m) = r := fun m => by
    rw [← hr m]; funext z
    refine integral_congr_ae ?_
    filter_upwards [ae2] with ω hω
    have : others Y B m ω = others Y x m ω := Finset.sum_congr rfl fun k _ => hω k
    show Real.sign (z + others Y B m ω) = Real.sign (z + others Y x m ω)
    rw [this]
  refine ⟨B, hBA, fun m y z => foc_min (others_meas hY hBm m) hτ ?_ z, cU B hBA, cO B hBA⟩
  rw [rB m]; exact hB y

/-- **rem:gab_pods.** In that equilibrium `p = P(u₀ = 0) = 0`, and the marginal charge of every strategy that has
mean zero and is independent of the pods' flows is zero: with unit profit `g > 0` it is not locked. -/
theorem pods_no_lock (hM : 2 ≤ M) (hY : ∀ m, Measurable (Y m)) (hi : iIndepFun Y P) {ν : Measure ℝ}
    (hν : ∀ m, P.map (Y m) = ν) {D0 : ℝ≥0} (hD : ν ≤ (D0 : ENNReal) • volume) {b τ : ℝ} (hb : 0 < b) (hτ : 0 ≤ τ)
    (hlow : 2 * D0 * τ < b) :
    ∃ x : ℝ → ℝ, Measurable x ∧
      (∀ m y z, z ≠ x y → podObj P (others Y x m) b τ y (x y) < podObj P (others Y x m) b τ y z) ∧
      (∀ a, P.real {ω | unit Y x ω = a} = 0) ∧ (∀ m a, P.real {ω | others Y x m ω = a} = 0) ∧
      ∀ s : Ω → ℝ, Integrable s P → ∫ ω, s ω ∂P = 0 → IndepFun (fun ω m => Y m ω) s P →
        MFNettingAtom.rightDeriv (V77Jump.charge P (fun z => τ * |z|) (unit Y x) s) = 0 ∧
        ∀ g, 0 < g → ¬ g ≤ MFNettingAtom.rightDeriv (V77Jump.charge P (fun z => τ * |z|) (unit Y x) s) := by
  obtain ⟨x, hx, h1, h2, h3⟩ := pods_equilibrium hM hY hi hν hD hb hτ hlow
  have hc : 0 ≤ 1 - 2 * τ * (D0 : ℝ) / b := by rw [sub_nonneg, div_le_one hb]; linarith
  have hxm := (hx.lip hc).continuous.measurable
  have uM : Measurable (unit Y x) := Finset.measurable_sum _ fun m _ => hxm.comp (hY m)
  refine ⟨x, hxm, fun m y z hz => ?_, h2.atomless, fun m => (h3 m).atomless, fun s hs hs0 hind => ?_⟩
  · have := h1 m y z
    have h4 : 0 < (z - x y) ^ 2 := by have := sub_ne_zero.2 hz; positivity
    nlinarith [mul_pos hb h4]
  · have key : MFNettingAtom.rightDeriv (V77Jump.charge P (fun z => τ * |z|) (unit Y x) s) = 0 := by
      rw [V77React.net_right hτ uM.aemeasurable hs]
      have hi2 : IndepFun (fun ω => Real.sign (unit Y x ω)) s P := by
        have hg : Measurable fun y : Fin M → ℝ => Real.sign (∑ m, x (y m)) :=
          sign_meas.comp (Finset.measurable_sum _ fun m _ => hxm.comp (measurable_pi_apply m))
        exact hind.comp hg measurable_id
      have e1 : ∫ ω, Real.sign (unit Y x ω) * s ω ∂P = 0 := by
        have := hi2.integral_fun_mul_eq_mul_integral (sign_meas.comp uM).aestronglyMeasurable hs.aestronglyMeasurable
        rw [this, hs0, mul_zero]
      have e2 : ∫ ω in {ω | unit Y x ω = 0}, |s ω| ∂P = 0 :=
        setIntegral_measure_zero _ ((measureReal_eq_zero_iff).1 (h2.atomless 0))
      rw [e1, e2]; ring
    exact ⟨key, fun g hg => by rw [key]; exact not_le.2 hg⟩

end V77Pods

#print axioms V77Pods.pods_equilibrium
#print axioms V77Pods.pods_no_lock
