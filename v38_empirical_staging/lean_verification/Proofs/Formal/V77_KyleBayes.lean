import Mathlib

/-!
# Bayes' rule in the no-fee Kyle game (Online Supplement, `lem:ku_prelim` and `lem:ku_bayes`)

`γ` is the standard normal law of both the value `v` and the noise `u`. For a Borel aggregate order `Q`,
`kp Q y` is the regression `E[V | Q(V)+U = y]` in Bayes form, `Pb` is the smoothed price `p̄(t) = E[p(t+U)]`
and `Pbd` its derivative.
-/

open Real MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace V77KyleU

/-- standard normal law -/
noncomputable abbrev gam : Measure ℝ := gaussianReal 0 1

/-- likelihood ratio of `N(q,1)` against `N(0,1)` at `z` -/
noncomputable def lw (q z : ℝ) : ℝ := exp (q * z - q ^ 2 / 2)

lemma lw_pos (q z : ℝ) : 0 < lw q z := exp_pos _
lemma lw_le (q z : ℝ) : lw q z ≤ exp (z ^ 2 / 2) := by
  unfold lw; rw [exp_le_exp]; nlinarith [sq_nonneg (q - z)]
lemma lw_meas : Measurable fun x : ℝ × ℝ => lw x.1 x.2 := by unfold lw; fun_prop

lemma gaussian_shift (q : ℝ) :
    gam.map (fun u => q + u) = gam.withDensity fun z => ENNReal.ofReal (lw q z) := by
  rw [gaussianReal_map_const_add, show gam = gaussianReal 0 1 from rfl,
    gaussianReal_of_var_ne_zero (0 + q) one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold lw; fun_prop)]
  congr 1
  ext z
  simp only [Pi.mul_apply, gaussianPDF, zero_add]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  unfold gaussianPDFReal lw
  rw [mul_assoc _ (rexp _) (rexp _), ← Real.exp_add]
  congr 2
  push_cast; ring

lemma integral_shift (q : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ u, f (q + u) ∂gam = ∫ z, lw q z * f z ∂gam := by
  rw [← integral_map (φ := fun u => q + u) (by fun_prop) hf.aestronglyMeasurable, gaussian_shift,
    integral_withDensity_eq_integral_toReal_smul (by unfold lw; fun_prop) (by simp)]
  simp [ENNReal.toReal_ofReal (lw_pos _ _).le]

lemma iadd {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) : Integrable (fun x => f x + g x) μ := hf.add hg
lemma isub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) : Integrable (fun x => f x - g x) μ := hf.sub hg

/-! ### Functions of at most exponential growth -/

/-- measurable with `|f z| ≤ C e^{c|z|}` -/
def EG (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ z, |f z| ≤ C * exp (c * |z|)

lemma integrable_exp_abs (c : ℝ) : Integrable (fun z => exp (c * |z|)) gam := by
  have h1 := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c).add
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-c))
  refine h1.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, Pi.add_apply]
  rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [exp_pos (-c * z)]
  · rw [mul_neg, ← neg_mul]; linarith [exp_pos (c * z)]

namespace EG
variable {f g : ℝ → ℝ}

lemma integrable (h : EG f) : Integrable f gam := by
  obtain ⟨hm, C, c, _, _, hb⟩ := h
  exact ((integrable_exp_abs c).const_mul C).mono' hm.aestronglyMeasurable (Eventually.of_forall hb)

lemma mul (hf : EG f) (hg : EG g) : EG fun z => f z * g z := by
  obtain ⟨hm, C, c, hC, hc, hb⟩ := hf
  obtain ⟨hm', C', c', hC', hc', hb'⟩ := hg
  refine ⟨hm.mul hm', C * C', c + c', by positivity, by positivity, fun z => ?_⟩
  rw [abs_mul, add_mul, exp_add]
  calc |f z| * |g z| ≤ (C * exp (c * |z|)) * (C' * exp (c' * |z|)) :=
        mul_le_mul (hb z) (hb' z) (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma add (hf : EG f) (hg : EG g) : EG fun z => f z + g z := by
  obtain ⟨hm, C, c, hC, hc, hb⟩ := hf
  obtain ⟨hm', C', c', hC', hc', hb'⟩ := hg
  refine ⟨hm.add hm', C + C', max c c', by positivity, le_max_of_le_left hc, fun z => ?_⟩
  have e1 : exp (c * |z|) ≤ exp (max c c' * |z|) := by gcongr; exact le_max_left _ _
  have e2 : exp (c' * |z|) ≤ exp (max c c' * |z|) := by gcongr; exact le_max_right _ _
  calc |f z + g z| ≤ |f z| + |g z| := abs_add_le _ _
    _ ≤ C * exp (max c c' * |z|) + C' * exp (max c c' * |z|) :=
        add_le_add ((hb z).trans (by gcongr)) ((hb' z).trans (by gcongr))
    _ = _ := by ring

lemma const (a : ℝ) : EG fun _ => a :=
  ⟨measurable_const, |a|, 0, abs_nonneg _, le_rfl, fun z => by simp⟩

lemma id : EG fun z => z :=
  ⟨measurable_id, 1, 1, zero_le_one, zero_le_one, fun z => by
    rw [one_mul, one_mul]; linarith [add_one_le_exp |z|]⟩

lemma neg (hf : EG f) : EG fun z => -f z := by simpa using (const (-1)).mul hf

lemma sub (hf : EG f) (hg : EG g) : EG fun z => f z - g z := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma exp_mul (t : ℝ) : EG fun z => exp (t * z) :=
  ⟨by fun_prop, 1, |t|, zero_le_one, abs_nonneg _, fun z => by
    rw [abs_of_pos (exp_pos _), one_mul, ← abs_mul]; exact exp_le_exp.2 (le_abs_self _)⟩

lemma shift (hf : EG f) (q : ℝ) : EG fun u => f (q + u) := by
  obtain ⟨hm, C, c, hC, hc, hb⟩ := hf
  refine ⟨by fun_prop, C * exp (c * |q|), c, by positivity, hc, fun z => (hb _).trans ?_⟩
  rw [mul_assoc, ← exp_add, ← mul_add]
  gcongr
  exact abs_add_le _ _

/-- differentiation of `t ↦ E[f(Z) e^{tZ}]` -/
lemma hasDerivAt_lap (hf : EG f) (t : ℝ) :
    HasDerivAt (fun t => ∫ z, f z * exp (t * z) ∂gam) (∫ z, z * f z * exp (t * z) ∂gam) t := by
  obtain ⟨hm, C, c, hC, hc, hb⟩ := hf
  have hf' : EG f := ⟨hm, C, c, hC, hc, hb⟩
  have hbd : EG fun z => |z| * (C * exp (c * |z|)) * exp ((|t| + 1) * |z|) := by
    have a1 : EG fun z => |z| := ⟨by fun_prop, 1, 1, zero_le_one, zero_le_one, fun z => by
      rw [abs_abs, one_mul, one_mul]; linarith [add_one_le_exp |z|]⟩
    have a2 : ∀ d, 0 ≤ d → EG fun z => exp (d * |z|) := fun d hd =>
      ⟨by fun_prop, 1, d, zero_le_one, hd, fun z => by rw [abs_of_pos (exp_pos _), one_mul]⟩
    exact (a1.mul ((const C).mul (a2 c hc))).mul (a2 _ (by positivity))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gam) (s := Metric.ball t 1)
    (F := fun t z => f z * exp (t * z)) (F' := fun t z => z * f z * exp (t * z))
    (bound := fun z => |z| * (C * exp (c * |z|)) * exp ((|t| + 1) * |z|))
    (Metric.ball_mem_nhds t one_pos) ?_ (hf'.mul (exp_mul t)).integrable ?_ ?_ hbd.integrable ?_).2
  · exact Eventually.of_forall fun s => (by fun_prop : Measurable _).aestronglyMeasurable
  · exact (by fun_prop : Measurable _).aestronglyMeasurable
  · refine Eventually.of_forall fun z s hs => ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
    have hs' : |s| ≤ |t| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have := abs_sub_abs_le_abs_sub s t
      linarith
    have : s * z ≤ (|t| + 1) * |z| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    gcongr
    exact hb z
  · refine Eventually.of_forall fun z s _ => ?_
    have := (((hasDerivAt_id s).mul_const z).exp).const_mul (f z)
    refine this.congr_deriv ?_
    simp only [_root_.id]; ring

end EG

/-! ### Smoothed price -/

/-- `p̄(t) = E[p(t+U)]` -/
noncomputable def Pb (p : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u, p (t + u) ∂gam
/-- `p̄'(t) = E[U p(t+U)]` -/
noncomputable def Pbd (p : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u, u * p (t + u) ∂gam

lemma Pb_eq {p : ℝ → ℝ} (hp : EG p) (t : ℝ) :
    Pb p t = exp (-(t ^ 2 / 2)) * ∫ z, p z * exp (t * z) ∂gam := by
  unfold Pb; rw [integral_shift t hp.1, ← integral_const_mul]
  congr 1; ext z; unfold lw; rw [sub_eq_add_neg, exp_add]; ring

lemma Pbd_eq {p : ℝ → ℝ} (hp : EG p) (t : ℝ) :
    Pbd p t = exp (-(t ^ 2 / 2)) * ((∫ z, z * p z * exp (t * z) ∂gam) - t * ∫ z, p z * exp (t * z) ∂gam) := by
  have hm := hp.1
  have h1 : Pbd p t = ∫ u, (fun z => (z - t) * p z) (t + u) ∂gam := by
    unfold Pbd; congr 1; ext u; simp
  have i1 := ((EG.id.mul hp).mul (EG.exp_mul t)).integrable
  have i2 := (hp.mul (EG.exp_mul t)).integrable
  rw [h1, integral_shift t (f := fun z => (z - t) * p z) (by fun_prop), ← integral_const_mul t, ← integral_sub i1 (i2.const_mul t),
    ← integral_const_mul]
  congr 1; ext z; unfold lw; rw [sub_eq_add_neg, exp_add]; ring

lemma hasDerivAt_Pb {p : ℝ → ℝ} (hp : EG p) (t : ℝ) : HasDerivAt (Pb p) (Pbd p t) t := by
  have h0 : HasDerivAt (fun t : ℝ => exp (-(t ^ 2 / 2))) (exp (-(t ^ 2 / 2)) * -t) t := by
    have h : HasDerivAt (fun w : ℝ => -(w ^ 2 / 2)) (-t) t := by
      refine ((hasDerivAt_pow 2 t).div_const 2).neg.congr_deriv ?_
      push_cast; ring
    exact h.exp
  rw [show Pb p = _ from funext (Pb_eq hp), Pbd_eq hp]
  refine (h0.mul (hp.hasDerivAt_lap t)).congr_deriv ?_
  ring

lemma Pb_cont {p : ℝ → ℝ} (hp : EG p) : Continuous (Pb p) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Pb hp t).continuousAt

lemma Pbd_cont {p : ℝ → ℝ} (hp : EG p) : Continuous (Pbd p) := by
  rw [show Pbd p = _ from funext (Pbd_eq hp)]
  have c1 : Continuous fun t => ∫ z, z * p z * exp (t * z) ∂gam :=
    continuous_iff_continuousAt.2 fun t => ((EG.id.mul hp).hasDerivAt_lap t).continuousAt
  have c2 : Continuous fun t => ∫ z, p z * exp (t * z) ∂gam :=
    continuous_iff_continuousAt.2 fun t => (hp.hasDerivAt_lap t).continuousAt
  fun_prop

lemma integral_id_gam : ∫ u, u ∂gam = 0 := by simp

lemma integral_sq_gam : ∫ u, u ^ 2 ∂gam = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa [integral_id_gam] using h

lemma ae_ne_gam (a : ℝ) : ∀ᵐ u ∂gam, u ≠ a := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  simp [ae_iff]

/-- `p` strictly increasing implies `p̄' > 0`. -/
lemma Pbd_pos {p : ℝ → ℝ} (hp : EG p) (hm : StrictMono p) (t : ℝ) : 0 < Pbd p t := by
  have i1 : Integrable (fun u => u * p (t + u)) gam := (EG.id.mul (hp.shift t)).integrable
  have i2 : Integrable (fun u : ℝ => p t * u) gam := ((EG.const (p t)).mul EG.id).integrable
  have e : Pbd p t = ∫ u, u * (p (t + u) - p t) ∂gam := by
    have : ∫ u, (u * p (t + u) - p t * u) ∂gam = Pbd p t - p t * 0 := by
      rw [integral_sub i1 i2, integral_const_mul, integral_id_gam]; rfl
    rw [mul_zero, sub_zero] at this
    rw [← this]; congr 1; ext u; ring
  rw [e]
  have hpos : ∀ u, u ≠ 0 → 0 < u * (p (t + u) - p t) := by
    intro u hu
    rcases lt_or_gt_of_ne hu with h | h
    · exact mul_pos_of_neg_of_neg h (sub_neg.2 (hm (by linarith)))
    · exact mul_pos h (sub_pos.2 (hm (by linarith)))
  have hint : Integrable (fun u => u * (p (t + u) - p t)) gam := by
    refine (i1.sub i2).congr (Eventually.of_forall fun u => ?_)
    simp only [Pi.sub_apply]; ring
  rw [integral_pos_iff_support_of_nonneg_ae _ hint]
  · refine lt_of_lt_of_le ?_ (measure_mono (s := {u : ℝ | u ≠ 0}) fun u hu => (hpos u hu).ne')
    have : gam {u : ℝ | u ≠ 0} = 1 := by
      have h := prob_compl_eq_one_iff (μ := gam) (measurableSet_singleton (0:ℝ))
      exact h.2 (by simpa [ae_iff] using ae_ne_gam 0)
    rw [this]; exact one_pos
  · filter_upwards [ae_ne_gam 0] with u hu using (hpos u hu).le

/-! ### Bayes' rule -/

variable {Q : ℝ → ℝ}

/-- density of `Y = Q(V)+U` relative to `γ` -/
noncomputable def Dn (Q : ℝ → ℝ) (y : ℝ) : ℝ := ∫ v, lw (Q v) y ∂gam
noncomputable def Nm (Q : ℝ → ℝ) (y : ℝ) : ℝ := ∫ v, v * lw (Q v) y ∂gam
/-- `E[V | Q(V)+U = y]` in Bayes form -/
noncomputable def kp (Q : ℝ → ℝ) (y : ℝ) : ℝ := Nm Q y / Dn Q y

lemma lwQ_meas (hQ : Measurable Q) : Measurable fun x : ℝ × ℝ => lw (Q x.1) x.2 := by
  unfold lw; fun_prop

lemma int_lw {f : ℝ → ℝ} (hQ : Measurable Q) (hf : EG f) (y : ℝ) :
    Integrable (fun v => f v * lw (Q v) y) gam := by
  have hm := hf.1
  refine (hf.integrable.norm.mul_const (exp (y ^ 2 / 2))).mono' ?_ (Eventually.of_forall fun v => ?_)
  · unfold lw; fun_prop
  · rw [norm_mul, Real.norm_of_nonneg (lw_pos _ _).le]
    exact mul_le_mul_of_nonneg_left (lw_le _ _) (norm_nonneg _)

lemma Dn_int (hQ : Measurable Q) (y : ℝ) : Integrable (fun v => lw (Q v) y) gam := by
  simpa using int_lw hQ (EG.const 1) y

lemma Dn_pos (hQ : Measurable Q) (y : ℝ) : 0 < Dn Q y := by
  unfold Dn
  rw [integral_pos_iff_support_of_nonneg (fun v => (lw_pos _ _).le) (Dn_int hQ y)]
  have : Function.support (fun v => lw (Q v) y) = univ := by
    ext v; simp [(lw_pos (Q v) y).ne']
  rw [this]; simp

lemma kp_meas (hQ : Measurable Q) : Measurable (kp Q) := by
  have h := lwQ_meas hQ
  have h1 : Measurable (Dn Q) := (h.stronglyMeasurable.integral_prod_left' (μ := gam)).measurable
  have h2 : Measurable (Nm Q) :=
    ((measurable_fst.mul h).stronglyMeasurable.integral_prod_left' (μ := gam)).measurable
  exact h2.div h1

/-- `∫ (v - p(y)) ℓ(Q v, y) dγ = 0` -/
lemma kp_center (hQ : Measurable Q) (y : ℝ) : ∫ v, (v - kp Q y) * lw (Q v) y ∂gam = 0 := by
  have : (fun v => (v - kp Q y) * lw (Q v) y) = fun v => v * lw (Q v) y - kp Q y * lw (Q v) y := by
    ext v; ring
  rw [this, integral_sub (int_lw hQ EG.id y) ((Dn_int hQ y).const_mul _), integral_const_mul]
  change Nm Q y - kp Q y * Dn Q y = 0
  unfold kp; rw [div_mul_cancel₀ _ (Dn_pos hQ y).ne', sub_self]

/-- the price has at most exponential (in fact quadratic) growth; no moment of `Q` is used -/
lemma kp_EG (hQ : Measurable Q) : EG (kp Q) := by
  refine ⟨kp_meas hQ, ?_⟩
  -- a set of positive mass on which `Q` is bounded
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ 0 < gam.real {v | |Q v| ≤ M} := by
    by_contra hc
    push Not at hc
    have h0 : ∀ n : ℕ, gam {v | |Q v| ≤ n} = 0 := fun n => by
      have := le_antisymm (hc n (Nat.cast_nonneg n)) measureReal_nonneg
      exact (measureReal_eq_zero_iff).1 this
    have : gam (⋃ n : ℕ, {v | |Q v| ≤ n}) = 0 := measure_iUnion_null h0
    have hu : (⋃ n : ℕ, {v | |Q v| ≤ n}) = univ := by
      ext v; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]; exact exists_nat_ge _
    rw [hu] at this; simp at this
  set d := gam.real {v | |Q v| ≤ M}
  have hS : MeasurableSet {v | |Q v| ≤ M} := measurableSet_le hQ.abs measurable_const
  have hD : ∀ y, d * exp (-(|y| * M + M ^ 2 / 2)) ≤ Dn Q y := by
    intro y
    have h1 : ∫ v in {v | |Q v| ≤ M}, exp (-(|y| * M + M ^ 2 / 2)) ∂gam ≤ ∫ v in {v | |Q v| ≤ M}, lw (Q v) y ∂gam := by
      refine setIntegral_mono_on (by simp) (Dn_int hQ y).integrableOn hS fun v hv => ?_
      unfold lw; rw [exp_le_exp]
      have hv' : |Q v| ≤ M := hv
      have a1 : -(|y| * M) ≤ Q v * y := by
        have : |Q v * y| ≤ |y| * M := by rw [abs_mul, mul_comm]; gcongr
        linarith [neg_abs_le (Q v * y)]
      have a2 : Q v ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; gcongr
      linarith
    have h2 : ∫ v in {v | |Q v| ≤ M}, lw (Q v) y ∂gam ≤ Dn Q y :=
      setIntegral_le_integral (Dn_int hQ y) (Eventually.of_forall fun v => (lw_pos _ _).le)
    simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h1
    exact h1.trans h2
  set C1 := ∫ v, exp (1 * |v|) ∂gam
  have hC1 : 0 ≤ C1 := integral_nonneg fun v => (exp_pos _).le
  have key : ∀ y, |kp Q y| ≤ (y ^ 2 / 2 + |y| * M + M ^ 2 / 2) + C1 / d := by
    intro y
    set K := y ^ 2 / 2 + |y| * M + M ^ 2 / 2 with hK
    have hDp := Dn_pos hQ y
    have i1 : Integrable (fun v => K * lw (Q v) y + exp (-K) * exp (y ^ 2 / 2) * exp (1 * |v|)) gam :=
      ((Dn_int hQ y).const_mul _).add ((integrable_exp_abs 1).const_mul _)
    have h1 : |Nm Q y| ≤ K * Dn Q y + exp (-K) * exp (y ^ 2 / 2) * C1 := by
      have e : K * Dn Q y + exp (-K) * exp (y ^ 2 / 2) * C1
          = ∫ v, (K * lw (Q v) y + exp (-K) * exp (y ^ 2 / 2) * exp (1 * |v|)) ∂gam := by
        rw [integral_add ((Dn_int hQ y).const_mul _) ((integrable_exp_abs 1).const_mul _),
          integral_const_mul, integral_const_mul]; rfl
      rw [e]
      refine (norm_integral_le_integral_norm _).trans (integral_mono (int_lw hQ EG.id y).norm i1 fun v => ?_)
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (lw_pos (Q v) y), one_mul]
      have b1 : |v| ≤ K + exp (-K) * exp |v| := by
        rw [← exp_add]; linarith [add_one_le_exp (-K + |v|)]
      calc |v| * lw (Q v) y ≤ (K + exp (-K) * exp |v|) * lw (Q v) y :=
            mul_le_mul_of_nonneg_right b1 (lw_pos _ _).le
        _ = K * lw (Q v) y + exp (-K) * exp |v| * lw (Q v) y := by ring
        _ ≤ K * lw (Q v) y + exp (-K) * exp |v| * exp (y ^ 2 / 2) := by gcongr; exact lw_le _ _
        _ = _ := by ring
    have h2 : exp (-K) * exp (y ^ 2 / 2) = exp (-(|y| * M + M ^ 2 / 2)) := by
      rw [← exp_add]; congr 1; rw [hK]; ring
    unfold kp
    rw [abs_div, abs_of_pos hDp, div_le_iff₀ hDp, add_mul]
    refine h1.trans ?_
    rw [h2]
    have h3 : C1 / d * (d * exp (-(|y| * M + M ^ 2 / 2))) ≤ C1 / d * Dn Q y := by
      gcongr; exact hD y
    have h4 : C1 / d * (d * exp (-(|y| * M + M ^ 2 / 2))) = exp (-(|y| * M + M ^ 2 / 2)) * C1 := by
      field_simp
    linarith
  refine ⟨1 + M + M ^ 2 / 2 + C1 / d, 1, by positivity, zero_le_one, fun y => (key y).trans ?_⟩
  rw [one_mul]
  have e0 : 1 ≤ exp |y| := one_le_exp (abs_nonneg y)
  have e1 : |y| ≤ exp |y| := by linarith [add_one_le_exp |y|]
  have e2 : y ^ 2 / 2 ≤ exp |y| := by
    have := quadratic_le_exp_of_nonneg (abs_nonneg y)
    rw [sq_abs] at this; linarith [abs_nonneg y]
  have hcd : 0 ≤ C1 / d := by positivity
  nlinarith [mul_le_mul_of_nonneg_right e1 hM0, mul_le_mul_of_nonneg_left e0 hcd,
    mul_le_mul_of_nonneg_left e0 (by positivity : 0 ≤ M ^ 2 / 2)]

/-- Monotone likelihood ratio: a nondecreasing order that is not constant gives a strictly increasing price. -/
lemma kp_strictMono (hQ : Monotone Q) (hne : ∃ a b, Q a ≠ Q b) : StrictMono (kp Q) := by
  intro y y' hyy
  have hQm := hQ.measurable
  set m := kp Q y with hm
  set r : ℝ → ℝ := fun v => exp ((y' - y) * Q v) with hr
  have hrm : Monotone r := fun a b hab => exp_le_exp.2 (mul_le_mul_of_nonneg_left (hQ hab) (by linarith))
  have hw : ∀ v, lw (Q v) y' = lw (Q v) y * r v := by
    intro v; simp only [hr]; unfold lw; rw [← exp_add]; congr 1; ring
  have i1 : Integrable (fun v => (v - m) * lw (Q v) y') gam := int_lw hQm (EG.id.sub (EG.const m)) y'
  have i2 : Integrable (fun v => (v - m) * lw (Q v) y) gam := int_lw hQm (EG.id.sub (EG.const m)) y
  have e1 : ∫ v, (v - m) * lw (Q v) y * (r v - r m) ∂gam = Nm Q y' - m * Dn Q y' := by
    have h0 : (fun v => (v - m) * lw (Q v) y * (r v - r m))
        = fun v => (v - m) * lw (Q v) y' - r m * ((v - m) * lw (Q v) y) := by
      ext v; rw [hw]; ring
    have h1 : (fun v => (v - m) * lw (Q v) y') = fun v => v * lw (Q v) y' - m * lw (Q v) y' := by ext v; ring
    rw [h0, integral_sub i1 (i2.const_mul _), integral_const_mul, kp_center hQm y, mul_zero, sub_zero, h1,
      integral_sub (int_lw hQm EG.id y') ((Dn_int hQm y').const_mul _), integral_const_mul]; rfl
  have hnn : ∀ v, 0 ≤ (v - m) * lw (Q v) y * (r v - r m) := by
    intro v
    have : 0 ≤ (v - m) * (r v - r m) := by
      rcases le_total v m with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hrm h])
      · exact mul_nonneg (by linarith) (by linarith [hrm h])
    have := mul_nonneg this (lw_pos (Q v) y).le
    linarith
  have i3 : Integrable (fun v => (v - m) * lw (Q v) y * (r v - r m)) gam := by
    refine (i1.sub (i2.const_mul (r m))).congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.sub_apply, hw]; ring
  have hpos : 0 < ∫ v, (v - m) * lw (Q v) y * (r v - r m) ∂gam := by
    refine lt_of_le_of_ne (integral_nonneg hnn) fun h0 => ?_
    have h1 := (integral_eq_zero_iff_of_nonneg hnn i3).1 h0.symm
    have h2 : ∀ᵐ v ∂gam, Q v = Q m := by
      filter_upwards [h1, ae_ne_gam m] with v hv hvm
      simp only [Pi.zero_apply, mul_eq_zero, (lw_pos (Q v) y).ne', or_false, sub_eq_zero, hvm, false_or] at hv
      simp only [hr] at hv
      have := exp_injective hv
      exact mul_left_cancel₀ (sub_ne_zero.2 hyy.ne') this
    have h3 : ∀ᵐ v ∂(volume : Measure ℝ), Q v = Q m := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le h2
    have hd : Dense {v | Q v = Q m} := Measure.dense_of_ae h3
    have h4 : ∀ v, Q v = Q m := by
      intro v
      obtain ⟨s, hs1, hs2⟩ := hd.inter_open_nonempty (Iio v) isOpen_Iio nonempty_Iio
      obtain ⟨t, ht1, ht2⟩ := hd.inter_open_nonempty (Ioi v) isOpen_Ioi nonempty_Ioi
      have hs2' : Q s = Q m := hs2
      have ht2' : Q t = Q m := ht2
      exact le_antisymm (by rw [← ht2']; exact hQ (le_of_lt ht1)) (by rw [← hs2']; exact hQ (le_of_lt hs1))
    obtain ⟨a, b, hab⟩ := hne
    exact hab ((h4 a).trans (h4 b).symm)
  rw [e1] at hpos
  change m < kp Q y'
  unfold kp
  rw [lt_div_iff₀ (Dn_pos hQm y')]
  linarith

/-! ### The joint law of `(V, Y)` -/

/-- joint law of value and noise -/
noncomputable abbrev rho : Measure (ℝ × ℝ) := gam.prod gam

lemma law_VY (hQ : Measurable Q) :
    rho.map (fun x => (x.1, Q x.1 + x.2)) = rho.withDensity fun x => ENNReal.ofReal (lw (Q x.1) x.2) := by
  have hw := (lwQ_meas hQ).ennreal_ofReal
  have hT : Measurable fun x : ℝ × ℝ => (x.1, Q x.1 + x.2) := by fun_prop
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF hT, lintegral_withDensity_eq_lintegral_mul _ hw hF,
    lintegral_prod (fun x : ℝ × ℝ => F (x.1, Q x.1 + x.2)) (hF.comp hT).aemeasurable,
    lintegral_prod _ (hw.mul hF).aemeasurable]
  congr 1; ext v
  have hFv : Measurable fun z => F (v, z) := by fun_prop
  have h1 : ∫⁻ u, F (v, Q v + u) ∂gam = ∫⁻ z, F (v, z) ∂(gam.map fun u => Q v + u) := by
    rw [lintegral_map hFv (by fun_prop)]
  simp only [Pi.mul_apply]
  rw [h1, gaussian_shift, lintegral_withDensity_eq_lintegral_mul _ (by unfold lw; fun_prop) hFv]
  rfl

lemma integrable_VY (hQ : Measurable Q) {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    Integrable (fun x => F (x.1, Q x.1 + x.2)) rho ↔ Integrable (fun x => lw (Q x.1) x.2 * F x) rho := by
  have hT : Measurable fun x : ℝ × ℝ => (x.1, Q x.1 + x.2) := by fun_prop
  have h1 := integrable_map_measure (μ := rho) (f := fun x : ℝ × ℝ => (x.1, Q x.1 + x.2)) (g := F)
    hF.aestronglyMeasurable hT.aemeasurable
  rw [law_VY hQ, integrable_withDensity_iff_integrable_smul' (lwQ_meas hQ).ennreal_ofReal (by simp)] at h1
  simp only [ENNReal.toReal_ofReal (lw_pos _ _).le, smul_eq_mul] at h1
  exact h1.symm

lemma integral_VY (hQ : Measurable Q) {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    ∫ x, F (x.1, Q x.1 + x.2) ∂rho = ∫ x, lw (Q x.1) x.2 * F x ∂rho := by
  have hT : Measurable fun x : ℝ × ℝ => (x.1, Q x.1 + x.2) := by fun_prop
  rw [← integral_map (φ := fun x : ℝ × ℝ => (x.1, Q x.1 + x.2)) hT.aemeasurable hF.aestronglyMeasurable,
    law_VY hQ, integral_withDensity_eq_integral_toReal_smul (lwQ_meas hQ).ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (lw_pos _ _).le, smul_eq_mul]

/-- **Bayes' rule**: `E[(V - p(Y)) g(Y)] = 0`. -/
lemma orth (hQ : Measurable Q) {g : ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable (fun x : ℝ × ℝ => (x.1 - kp Q (Q x.1 + x.2)) * g (Q x.1 + x.2)) rho) :
    ∫ x, (x.1 - kp Q (Q x.1 + x.2)) * g (Q x.1 + x.2) ∂rho = 0 := by
  have hk := kp_meas hQ
  have hF : Measurable fun x : ℝ × ℝ => (x.1 - kp Q x.2) * g x.2 := by fun_prop
  have hi' := (integrable_VY hQ hF).1 hi
  rw [integral_VY hQ hF, integral_prod_symm _ hi']
  have : ∀ z, ∫ v, lw (Q v) z * ((v - kp Q z) * g z) ∂gam = 0 := by
    intro z
    have e : (fun v => lw (Q v) z * ((v - kp Q z) * g z)) = fun v => g z * ((v - kp Q z) * lw (Q v) z) := by
      ext v; ring
    rw [e, integral_const_mul, kp_center hQ, mul_zero]
  simp [this]

lemma sq_int_fst : Integrable (fun x : ℝ × ℝ => x.1 ^ 2) rho := by
  have h : Integrable (fun v : ℝ => v ^ 2) gam := by
    simpa [pow_two] using (EG.id.mul EG.id).integrable
  exact h.comp_fst gam

/-- `p(Y) ∈ L²` (conditional Jensen, by hand) -/
lemma kp_sq_int (hQ : Measurable Q) : Integrable (fun x : ℝ × ℝ => kp Q (Q x.1 + x.2) ^ 2) rho := by
  have hk := kp_meas hQ
  have hw := lwQ_meas hQ
  rw [integrable_VY hQ (F := fun x => kp Q x.2 ^ 2) (by fun_prop)]
  have hv : Integrable (fun x : ℝ × ℝ => lw (Q x.1) x.2 * x.1 ^ 2) rho :=
    (integrable_VY hQ (F := fun x => x.1 ^ 2) (by fun_prop)).1 sq_int_fst
  have hm : AEStronglyMeasurable (fun x : ℝ × ℝ => lw (Q x.1) x.2 * kp Q x.2 ^ 2) rho :=
    (by fun_prop : Measurable _).aestronglyMeasurable
  rw [integrable_prod_iff' hm]
  refine ⟨Eventually.of_forall fun z => (Dn_int hQ z).mul_const (kp Q z ^ 2), ?_⟩
  refine hv.integral_prod_right.mono' hm.norm.prod_swap.integral_prod_right' (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun v => norm_nonneg _)]
  have e1 : ∀ v, ‖lw (Q v) z * kp Q z ^ 2‖ = kp Q z ^ 2 * lw (Q v) z := fun v => by
    rw [Real.norm_of_nonneg (mul_nonneg (lw_pos _ _).le (sq_nonneg _)), mul_comm]
  simp only [e1]
  have i0 : Integrable (fun v => v ^ 2 * lw (Q v) z) gam := by
    simpa [pow_two] using int_lw hQ (EG.id.mul EG.id) z
  have i1 := int_lw hQ EG.id z
  have i2 := Dn_int hQ z
  have h0 : 0 ≤ ∫ v, (v - kp Q z) ^ 2 * lw (Q v) z ∂gam :=
    integral_nonneg fun v => mul_nonneg (sq_nonneg _) (lw_pos _ _).le
  have e2 : (fun v => (v - kp Q z) ^ 2 * lw (Q v) z)
      = fun v => (v ^ 2 * lw (Q v) z - kp Q z ^ 2 * lw (Q v) z) - 2 * kp Q z * ((v - kp Q z) * lw (Q v) z) := by
    ext v; ring
  have i3 : Integrable (fun v => (v - kp Q z) * lw (Q v) z) gam := int_lw hQ (EG.id.sub (EG.const _)) z
  rw [e2, integral_sub (isub i0 (i2.const_mul _)) (i3.const_mul _), integral_sub i0 (i2.const_mul _),
    integral_const_mul (2 * kp Q z), kp_center hQ, mul_zero, sub_zero] at h0
  have e3 : (fun v => lw (Q v) z * v ^ 2) = fun v => v ^ 2 * lw (Q v) z := by ext v; ring
  rw [e3]; linarith

lemma memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : Measurable f)
    (h : Integrable (fun x => f x ^ 2) μ) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 h

/-- **Second Bayes inequality** `E[a²] ≤ E[m u]`, with integrability. -/
lemma bayes_two (hQ : Measurable Q) :
    Integrable (fun v => Pb (kp Q) (Q v) ^ 2) gam ∧ Integrable (fun v => Pbd (kp Q) (Q v) ^ 2) gam ∧
    ∫ v, Pbd (kp Q) (Q v) ^ 2 ∂gam ≤ ∫ v, Pb (kp Q) (Q v) * (v - Pb (kp Q) (Q v)) ∂gam := by
  have hE := kp_EG hQ
  have hk := kp_meas hQ
  have hPm : Measurable fun v => Pb (kp Q) (Q v) := (Pb_cont hE).measurable.comp hQ
  have hAm : Measurable fun v => Pbd (kp Q) (Q v) := (Pbd_cont hE).measurable.comp hQ
  have hk2 := kp_sq_int hQ
  have hR := hk2.integral_prod_left
  -- Bessel for the orthonormal functions `1, U`
  have bessel : ∀ v, Pb (kp Q) (Q v) ^ 2 + Pbd (kp Q) (Q v) ^ 2 ≤ ∫ u, kp Q (Q v + u) ^ 2 ∂gam := by
    intro v
    set f := fun u => kp Q (Q v + u) with hf
    have hfE : EG f := hE.shift (Q v)
    set m := Pb (kp Q) (Q v) with hm
    set A := Pbd (kp Q) (Q v) with hA
    have i1 : Integrable (fun u => f u ^ 2) gam := by simpa [pow_two] using (hfE.mul hfE).integrable
    have i2 : Integrable (fun u => 2 * m * f u) gam := hfE.integrable.const_mul _
    have i3 : Integrable (fun u => 2 * A * (u * f u)) gam := (EG.id.mul hfE).integrable.const_mul _
    have i4 : Integrable (fun u : ℝ => A ^ 2 * u ^ 2) gam := by
      have := (EG.id.mul EG.id).integrable.const_mul (A ^ 2)
      refine this.congr (Eventually.of_forall fun u => ?_)
      simp only []; ring
    have i5 : Integrable (fun u : ℝ => 2 * m * A * u) gam := EG.id.integrable.const_mul _
    have h0 : 0 ≤ ∫ u, (f u - m - A * u) ^ 2 ∂gam := integral_nonneg fun u => sq_nonneg _
    have e : (fun u => (f u - m - A * u) ^ 2)
        = fun u => (((f u ^ 2 - 2 * m * f u) - 2 * A * (u * f u)) + A ^ 2 * u ^ 2 + 2 * m * A * u) + m ^ 2 := by
      ext u; ring
    have j1 : ∫ u, f u ∂gam = m := rfl
    have j2 : ∫ u, u * f u ∂gam = A := rfl
    rw [e, integral_add (iadd (iadd (isub (isub i1 i2) i3) i4) i5) (integrable_const _),
      integral_add (iadd (isub (isub i1 i2) i3) i4) i5, integral_add (isub (isub i1 i2) i3) i4,
      integral_sub (isub i1 i2) i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, j1, j2, integral_sq_gam, integral_id_gam] at h0
    simp at h0
    nlinarith
  have i1 : Integrable (fun v => Pb (kp Q) (Q v) ^ 2) gam := by
    refine hR.mono' (hPm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [bessel v, sq_nonneg (Pbd (kp Q) (Q v))]
  have i2 : Integrable (fun v => Pbd (kp Q) (Q v) ^ 2) gam := by
    refine hR.mono' (hAm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [bessel v, sq_nonneg (Pb (kp Q) (Q v))]
  refine ⟨i1, i2, ?_⟩
  -- `E[p(Y)²] = E[V p(Y)] = E[V m]`
  have L1 : MemLp (fun x : ℝ × ℝ => x.1) 2 rho := memLp_two measurable_fst sq_int_fst
  have L2 : MemLp (fun x : ℝ × ℝ => kp Q (Q x.1 + x.2)) 2 rho := memLp_two (by fun_prop) hk2
  have i3 : Integrable (fun x : ℝ × ℝ => x.1 * kp Q (Q x.1 + x.2)) rho := L1.integrable_mul L2
  have o : ∫ x, (x.1 - kp Q (Q x.1 + x.2)) * kp Q (Q x.1 + x.2) ∂rho = 0 := orth hQ hk ((L1.sub L2).integrable_mul L2)
  have o2 : ∫ x : ℝ × ℝ, x.1 * kp Q (Q x.1 + x.2) ∂rho = ∫ x, kp Q (Q x.1 + x.2) ^ 2 ∂rho := by
    have e : (fun x : ℝ × ℝ => (x.1 - kp Q (Q x.1 + x.2)) * kp Q (Q x.1 + x.2))
        = fun x => x.1 * kp Q (Q x.1 + x.2) - kp Q (Q x.1 + x.2) ^ 2 := by ext x; ring
    rw [e, integral_sub i3 hk2] at o; linarith
  rw [integral_prod _ i3, integral_prod _ hk2] at o2
  simp only [integral_const_mul] at o2
  have i4 : Integrable (fun v => v * Pb (kp Q) (Q v)) gam := by
    have := i3.integral_prod_left
    simp only [integral_const_mul] at this; exact this
  have c1 := integral_mono (i1.add i2) hR bessel
  have c2 : ∫ v, (Pb (kp Q) (Q v) ^ 2 + Pbd (kp Q) (Q v) ^ 2) ∂gam
      = ∫ v, Pb (kp Q) (Q v) ^ 2 ∂gam + ∫ v, Pbd (kp Q) (Q v) ^ 2 ∂gam := integral_add i1 i2
  have c3 : ∫ v, Pb (kp Q) (Q v) * (v - Pb (kp Q) (Q v)) ∂gam
      = ∫ v, v * Pb (kp Q) (Q v) ∂gam - ∫ v, Pb (kp Q) (Q v) ^ 2 ∂gam := by
    rw [← integral_sub i4 i1]; congr 1; ext v; ring
  have c4 : ∫ v, v * Pb (kp Q) (Q v) ∂gam = ∫ v, ∫ u, kp Q (Q v + u) ^ 2 ∂gam ∂gam := o2
  rw [c3, c4]
  have c1' : ∫ v, (Pb (kp Q) (Q v) ^ 2 + Pbd (kp Q) (Q v) ^ 2) ∂gam ≤ ∫ v, ∫ u, kp Q (Q v + u) ^ 2 ∂gam ∂gam := c1
  linarith

/-- Chebyshev's association inequality. -/
lemma chebyshev {f h : ℝ → ℝ} (hf : EG f) (hh : EG h) (mf : Monotone f) (mh : Monotone h) :
    (∫ u, f u ∂gam) * ∫ u, h u ∂gam ≤ ∫ u, f u * h u ∂gam := by
  have i1 := hf.integrable
  have i2 := hh.integrable
  have i3 := (hf.mul hh).integrable
  have j1 : Integrable (fun x : ℝ × ℝ => f x.1 * h x.1) rho := i3.comp_fst gam
  have j2 : Integrable (fun x : ℝ × ℝ => f x.2 * h x.2) rho := i3.comp_snd gam
  have j3 : Integrable (fun x : ℝ × ℝ => f x.1 * h x.2) rho := i1.mul_prod i2
  have j4 : Integrable (fun x : ℝ × ℝ => h x.1 * f x.2) rho := i2.mul_prod i1
  have h0 : 0 ≤ ∫ x : ℝ × ℝ, (f x.1 - f x.2) * (h x.1 - h x.2) ∂rho := by
    refine integral_nonneg fun x => ?_
    rcases le_total x.1 x.2 with c | c
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [mf c]) (by linarith [mh c])
    · exact mul_nonneg (by linarith [mf c]) (by linarith [mh c])
  have e : (fun x : ℝ × ℝ => (f x.1 - f x.2) * (h x.1 - h x.2))
      = fun x => ((f x.1 * h x.1 + f x.2 * h x.2) - f x.1 * h x.2) - h x.1 * f x.2 := by ext x; ring
  have k1 : ∫ x : ℝ × ℝ, f x.1 * h x.1 ∂rho = ∫ u, f u * h u ∂gam := by
    rw [integral_prod _ j1]; simp
  have k2 : ∫ x : ℝ × ℝ, f x.2 * h x.2 ∂rho = ∫ u, f u * h u ∂gam := by
    rw [integral_prod _ j2]; simp
  have k3 : ∫ x : ℝ × ℝ, f x.1 * h x.2 ∂rho = (∫ u, f u ∂gam) * ∫ u, h u ∂gam := integral_prod_mul f h
  have k4 : ∫ x : ℝ × ℝ, h x.1 * f x.2 ∂rho = (∫ u, h u ∂gam) * ∫ u, f u ∂gam := integral_prod_mul h f
  rw [e, integral_sub (isub (iadd j1 j2) j3) j4, integral_sub (iadd j1 j2) j3, integral_add j1 j2, k1, k2, k3, k4] at h0
  nlinarith

/-- Fatou in the form used here. -/
lemma fatou_real {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ} {C : ℝ}
    (hfi : ∀ n, Integrable (f n) μ) (hf0 : ∀ n, 0 ≤ᵐ[μ] f n) (hC : ∀ n, ∫ x, f n x ∂μ ≤ C)
    (hg : AEStronglyMeasurable g μ) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Integrable g μ ∧ ∫ x, g x ∂μ ≤ C := by
  have hC0 : 0 ≤ C := (integral_nonneg_of_ae (hf0 0)).trans (hC 0)
  have hg0 : 0 ≤ᵐ[μ] g := by
    filter_upwards [hlim, ae_all_iff.2 hf0] with x h1 h2
    exact ge_of_tendsto' h1 h2
  have h1 : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal C := by
    calc ∫⁻ x, ENNReal.ofReal (g x) ∂μ
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with x hx
          exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop :=
          lintegral_liminf_le' fun n => (hfi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
          obtain ⟨n, hn⟩ := hb.exists
          refine hn.trans ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) (hf0 n)]
          exact ENNReal.ofReal_le_ofReal (hC n)
  refine ⟨⟨hg, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hg0]; exact h1.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hg0 hg]
    exact ENNReal.toReal_le_of_le_ofReal hC0 h1

/-- truncation at `±K` -/
noncomputable def tr (K z : ℝ) : ℝ := max (-K) (min K z)

lemma tr_meas (K : ℝ) : Measurable (tr K) := by unfold tr; fun_prop
lemma tr_mono (K : ℝ) : Monotone (tr K) := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)
lemma tr_abs {K : ℝ} (hK : 0 ≤ K) (z : ℝ) : |tr K z| ≤ K := by
  unfold tr; rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
lemma tr_abs' {K : ℝ} (hK : 0 ≤ K) (z : ℝ) : |tr K z| ≤ |z| := by
  unfold tr
  rcases max_cases (-K) (min K z) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases min_cases K z with ⟨h', _⟩ | ⟨h', _⟩ <;>
    rcases abs_cases z with ⟨h'', _⟩ | ⟨h'', _⟩ <;> rw [h, abs_le] <;> constructor <;> linarith
lemma tr_neg {K : ℝ} (hK : 0 ≤ K) (z : ℝ) : tr K (-z) = -tr K z := by
  unfold tr
  rcases max_cases (-K) (min K z) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases min_cases K z with ⟨h', _⟩ | ⟨h', _⟩ <;>
    rcases max_cases (-K) (min K (-z)) with ⟨k, _⟩ | ⟨k, _⟩ <;> rcases min_cases K (-z) with ⟨k', _⟩ | ⟨k', _⟩ <;>
    rw [h, k] <;> linarith
lemma id_sub_tr_mono {K : ℝ} : Monotone fun z => z - tr K z := by
  intro a b h
  change a - tr K a ≤ b - tr K b
  unfold tr
  rcases max_cases (-K) (min K a) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases min_cases K a with ⟨h', _⟩ | ⟨h', _⟩ <;>
    rcases max_cases (-K) (min K b) with ⟨k, _⟩ | ⟨k, _⟩ <;> rcases min_cases K b with ⟨k', _⟩ | ⟨k', _⟩ <;>
    rw [h1, k] <;> linarith
lemma tr_EG {K : ℝ} (hK : 0 ≤ K) : EG (tr K) :=
  ⟨tr_meas K, K, 0, hK, le_rfl, fun z => by simpa using tr_abs hK z⟩

/-- **First Bayes inequality** `E[Q u] ≤ E[a]`, with integrability: no moment of `Q` is assumed. -/
lemma bayes_one (hQ : Measurable Q) (hmono : Monotone (kp Q))
    (hs : ∀ᵐ v ∂gam, 0 ≤ Q v * (v - Pb (kp Q) (Q v))) :
    Integrable (fun v => Q v * (v - Pb (kp Q) (Q v))) gam ∧
    ∫ v, Q v * (v - Pb (kp Q) (Q v)) ∂gam ≤ ∫ v, Pbd (kp Q) (Q v) ∂gam := by
  have hE := kp_EG hQ
  have hk := kp_meas hQ
  obtain ⟨hP2, hA2, _⟩ := bayes_two hQ
  have hPm : Measurable fun v => Pb (kp Q) (Q v) := (Pb_cont hE).measurable.comp hQ
  have hAm : Measurable fun v => Pbd (kp Q) (Q v) := (Pbd_cont hE).measurable.comp hQ
  have hPi : Integrable (fun v => Pb (kp Q) (Q v)) gam := (memLp_two hPm hP2).integrable (by norm_num)
  have hAi : Integrable (fun v => Pbd (kp Q) (Q v)) gam := (memLp_two hAm hA2).integrable (by norm_num)
  have hu : Integrable (fun v => v - Pb (kp Q) (Q v)) gam := EG.id.integrable.sub hPi
  set gh : ℕ → ℝ → ℝ := fun n => Pb (tr n) with hgh
  have ghm : ∀ n, Measurable fun v => gh n (Q v) := fun n =>
    (Pb_cont (tr_EG (Nat.cast_nonneg n))).measurable.comp hQ
  have ghmono : ∀ n, Monotone (gh n) := fun n a b hab =>
    integral_mono ((tr_EG (Nat.cast_nonneg n)).shift a).integrable ((tr_EG (Nat.cast_nonneg n)).shift b).integrable
      fun u => tr_mono n (by linarith)
  have gh0 : ∀ n, gh n 0 = 0 := by
    intro n
    have h1 : ∫ u, tr n (-u) ∂gam = ∫ u, tr n u ∂gam := by
      have h2 : gam.map (fun u => -u) = gam := by rw [gaussianReal_map_neg, neg_zero]
      conv_rhs => rw [← h2]
      rw [integral_map (by fun_prop) (tr_meas _).aestronglyMeasurable]
    simp only [tr_neg (Nat.cast_nonneg n), integral_neg] at h1
    simp only [hgh, Pb, zero_add]; linarith
  have ghb : ∀ n q, |gh n q| ≤ n := by
    intro n q
    refine (norm_integral_le_integral_norm (μ := gam) (fun u => tr n (q + u))).trans ?_
    have := integral_mono ((tr_EG (Nat.cast_nonneg n)).shift q).integrable.norm (integrable_const (n:ℝ))
      (fun u => tr_abs (Nat.cast_nonneg n) (q + u))
    simpa using this
  have hi : ∀ n : ℕ, Integrable (fun v => gh n (Q v) * (v - Pb (kp Q) (Q v))) gam := fun n =>
    hu.bdd_mul (c := n) (ghm n).aestronglyMeasurable (Eventually.of_forall fun v => ghb n _)
  refine fatou_real (f := fun n v => gh n (Q v) * (v - Pb (kp Q) (Q v))) hi ?_ ?_
    (hQ.mul (measurable_id.sub hPm)).aestronglyMeasurable ?_
  · intro n
    filter_upwards [hs] with v hv
    simp only [Pi.zero_apply]
    rcases lt_trichotomy (Q v) 0 with c | c | c
    · have h1 : v - Pb (kp Q) (Q v) ≤ 0 := by by_contra hc; nlinarith [not_le.1 hc]
      have h2 : gh n (Q v) ≤ 0 := by rw [← gh0 n]; exact ghmono n c.le
      exact mul_nonneg_of_nonpos_of_nonpos h2 h1
    · rw [c, gh0]; simp
    · have h1 : 0 ≤ v - Pb (kp Q) (Q v) := by by_contra hc; nlinarith [not_le.1 hc]
      have h2 : 0 ≤ gh n (Q v) := by rw [← gh0 n]; exact ghmono n c.le
      exact mul_nonneg h2 h1
  · intro n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have L1 : Integrable (fun x : ℝ × ℝ => x.1) rho := EG.id.integrable.comp_fst gam
    have L2 : Integrable (fun x : ℝ × ℝ => kp Q (Q x.1 + x.2)) rho :=
      (memLp_two (by fun_prop) (kp_sq_int hQ)).integrable (by norm_num)
    have hrm := tr_meas n
    have hint : Integrable (fun x : ℝ × ℝ => (x.1 - kp Q (Q x.1 + x.2)) * tr n (Q x.1 + x.2)) rho :=
      (L1.sub L2).mul_bdd (c := n) (by fun_prop : Measurable _).aestronglyMeasurable
        (Eventually.of_forall fun x => tr_abs hn _)
    have o := orth hQ hrm hint
    rw [integral_prod _ hint] at o
    have inner : ∀ v, gh n (Q v) * (v - Pb (kp Q) (Q v)) - Pbd (kp Q) (Q v)
        ≤ ∫ u, (v - kp Q (Q v + u)) * tr n (Q v + u) ∂gam := by
      intro v
      have e1 := hE.shift (Q v)
      have e2 := (tr_EG hn).shift (Q v)
      have e3 : EG fun u => (Q v + u) - tr n (Q v + u) := ((EG.const (Q v)).add EG.id).sub e2
      have ch := chebyshev e1 e3 (fun a b h => hmono (by linarith)) (fun a b h => id_sub_tr_mono (by linarith))
      have s1 : ∫ u, ((Q v + u) - tr n (Q v + u)) ∂gam = Q v - gh n (Q v) := by
        rw [integral_sub ((EG.const (Q v)).add EG.id).integrable e2.integrable,
          integral_add (integrable_const _) EG.id.integrable, integral_id_gam]
        simp [hgh, Pb]
      have s2 : ∫ u, kp Q (Q v + u) * ((Q v + u) - tr n (Q v + u)) ∂gam
          = Q v * Pb (kp Q) (Q v) + Pbd (kp Q) (Q v) - ∫ u, kp Q (Q v + u) * tr n (Q v + u) ∂gam := by
        have : (fun u => kp Q (Q v + u) * ((Q v + u) - tr n (Q v + u)))
            = fun u => (Q v * kp Q (Q v + u) + u * kp Q (Q v + u)) - kp Q (Q v + u) * tr n (Q v + u) := by
          ext u; ring
        rw [this, integral_sub (iadd (e1.integrable.const_mul _) (EG.id.mul e1).integrable) (e1.mul e2).integrable,
          integral_add (e1.integrable.const_mul _) (EG.id.mul e1).integrable, integral_const_mul]
        rfl
      have s3 : ∫ u, (v - kp Q (Q v + u)) * tr n (Q v + u) ∂gam
          = v * gh n (Q v) - ∫ u, kp Q (Q v + u) * tr n (Q v + u) ∂gam := by
        have : (fun u => (v - kp Q (Q v + u)) * tr n (Q v + u))
            = fun u => v * tr n (Q v + u) - kp Q (Q v + u) * tr n (Q v + u) := by ext u; ring
        rw [this, integral_sub (e2.integrable.const_mul _) (e1.mul e2).integrable, integral_const_mul]
        rfl
      rw [s1, s2] at ch
      rw [s3]
      have : ∫ u, kp Q (Q v + u) ∂gam = Pb (kp Q) (Q v) := rfl
      rw [this] at ch
      linarith
    have := integral_mono ((hi n).sub hAi) hint.integral_prod_left inner
    have e : ∫ v, (gh n (Q v) * (v - Pb (kp Q) (Q v)) - Pbd (kp Q) (Q v)) ∂gam
        = ∫ v, gh n (Q v) * (v - Pb (kp Q) (Q v)) ∂gam - ∫ v, Pbd (kp Q) (Q v) ∂gam := integral_sub (hi n) hAi
    have this' : ∫ v, (gh n (Q v) * (v - Pb (kp Q) (Q v)) - Pbd (kp Q) (Q v)) ∂gam ≤ 0 := by rw [← o]; exact this
    linarith
  · refine Eventually.of_forall fun v => ?_
    refine Tendsto.mul_const _ ?_
    have hq : ∫ u, (Q v + u) ∂gam = Q v := by
      rw [integral_add (integrable_const _) EG.id.integrable, integral_id_gam]; simp
    conv => rhs; rw [← hq]
    refine tendsto_integral_of_dominated_convergence (fun u => |Q v + u|)
      (fun n => ((tr_meas n).comp (by fun_prop : Measurable fun u => Q v + u)).aestronglyMeasurable)
      ((EG.const (Q v)).add EG.id).integrable.abs
      (fun n => Eventually.of_forall fun u => tr_abs' (Nat.cast_nonneg n) _)
      (Eventually.of_forall fun u => ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n0, hn0⟩ := exists_nat_ge |Q v + u|
    filter_upwards [eventually_ge_atTop n0] with n hn
    have h1 : |Q v + u| ≤ n := hn0.trans (by exact_mod_cast hn)
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    unfold tr; rw [min_eq_right h3, max_eq_right h2]

end V77KyleU

#print axioms V77KyleU.kp_strictMono
#print axioms V77KyleU.bayes_two
#print axioms V77KyleU.bayes_one
