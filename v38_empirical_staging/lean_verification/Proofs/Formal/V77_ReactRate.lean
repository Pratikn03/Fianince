import Proofs.Formal.V77_ReactingAtom
import Proofs.Formal.V77_WindowBound
import Proofs.Formal.V77_Scaling

/-!
# thm:gab_rate, cor:gab_nonquad, the remark "Any convex fee"; Main prop:reacting_atom (ii)

Pods' no-fee flows `Y_m` are independent and identically distributed with mean zero, variance `v > 0`
and finite third absolute moment (`V77Window.Pods`); `flow Y M` is `f_M`, `tauM P Y ḡ b M` the least
locking rate `τ_M` of the unit with quadratic friction `b` on its net order, `λ_M = b_M √(vM)`.

* (i) `rate_general` (`λ_M → ∞`, `λ_M = o(M)`), `rate_sqrt` (constant `b`: the `√M` rate with relative
  error `O(M^{-1/4})`, the atom `p(τ_M)` and its order).  `rate_sqrt` is also the first sentence of Main
  prop:reacting_atom (ii).
* (ii) `root_unique`, `rate_bounded`, `rate_small`, `rate_own`; the reduction of pod-level friction to
  friction on the net order is `least_friction`, `netted_unit`.
* (iii) `fixed_least`, `fixed_rate_sq`, `reacting_iff`, `reacting_fails`.
* (iv) `fixed_atom`.
* cor:gab_nonquad: `nonquad`.
* Remark "Any convex fee": `convex_opt`, `convex_atom`, `convex_deadband`, `atomless_becomes_atom`.

Differences from print.
* The proof does not use the Berry-Esseen theorem (not in Mathlib) but `V77Window.Pods.window`.
* `2Φ(y) - 1` is `ng y = 2 cdf(N(0,1)) y - 1`.
* In (iii)-(iv) `Y_m = δ X_m` with integer `X_m` of maximal span `d` in `a + dℤ`, so the span of `Y_m`
  is `dδ` as in Main thm:unified_netting_scaling, and `v = δ² s2`.  "`0` is attainable" is
  `P(f_M = 0) > 0`; the claims in (iii) hold for all large such `M`, and (iv) for every `M ≥ 1`.
* `nonquad` keeps the standing assumption that `V_M` is strictly concave with maximizer `f_M`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped Real NNReal

namespace V77Rate
open V77React V77Window


/-! ## The deterministic step -/

/-- `G` is within `η(1 + t/λ)` of the normal window probability, to second order. -/
def Near (G : ℝ → ℝ) (l η : ℝ) : Prop := ∀ t, 0 ≤ t →
  √(2 / π) * (t / l) * (1 - t ^ 2 / (2 * l ^ 2)) - η * (1 + t / l) ≤ G t ∧
    G t ≤ √(2 / π) * (t / l) + η * (1 + t / l)

lemma k_pos : 0 < √(2 / π) := Real.sqrt_pos.2 (by positivity)
lemma k_inv : √(π / 2) = 1 / √(2 / π) := by
  rw [← Real.sqrt_one, ← Real.sqrt_div (by norm_num)]; congr 1; field_simp

/-- Constant of `rate_core`. -/
noncomputable def KK (gbar : ℝ) : ℝ :=
  (9 / 8 * gbar ^ 2 / √(2 / π) + (√(3 * gbar / (2 * √(2 / π))) + 3 / 2 * gbar / √(2 / π))) / gbar + 1

lemma KK_ge {gbar : ℝ} (hg : 0 < gbar) : 1 ≤ KK gbar := by
  have := k_pos; unfold KK; rw [le_add_iff_nonneg_left]; positivity

/-- **Deterministic rate.** If `ε = K(1/λ + √λ η) ≤ 1/2` then `τ_N² = √(π/2) ḡ λ (1 + y)`, `|y| ≤ ε`,
and `ḡ ≤ τ_N F(τ_N) ≤ ḡ (1 + 2ε)`. -/
theorem rate_core {G : ℝ → ℝ} (h : Dist G) {gbar l η : ℝ} (hg : 0 < gbar) (hl : 0 < l) (hη : 0 ≤ η)
    (hn : Near G l η) {ε : ℝ} (hε : ε = KK gbar * (1 / l + √l * η)) (hε2 : ε ≤ 1 / 2) :
    |tauN G gbar ^ 2 / (√(π / 2) * gbar * l) - 1| ≤ ε ∧
    gbar ≤ tauN G gbar * G (tauN G gbar) ∧ tauN G gbar * G (tauN G gbar) ≤ gbar * (1 + 2 * ε) := by
  set k := √(2 / π) with hk
  have hk0 : 0 < k := k_pos
  rw [k_inv, ← hk]
  set A := gbar * l / k with hA
  have hA0 : 0 < A := by positivity
  have hKK := KK_ge hg
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hl1 : 1 ≤ l := by
    have h1 : 1 / l ≤ ε := by
      rw [hε]
      have : 0 ≤ √l * η := by positivity
      have h0 : 0 < 1 / l := by positivity
      nlinarith
    have h2 : 1 / l ≤ 1 := by linarith
    rwa [div_le_one hl] at h2
  have hsl : 1 ≤ √l := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hl1
  -- the total error is below `ḡ ε`
  have herr : 9 / 8 * gbar ^ 2 / k / l + η * (√(3 * gbar / (2 * k)) * √l + 3 / 2 * gbar / k) < gbar * ε := by
    have e : gbar * ε = (9 / 8 * gbar ^ 2 / k + (√(3 * gbar / (2 * k)) + 3 / 2 * gbar / k)) *
        (1 / l + √l * η) + gbar * (1 / l + √l * η) := by
      rw [hε]; unfold KK; rw [← hk]; field_simp
    rw [e]
    set a := 9 / 8 * gbar ^ 2 / k with ha
    set c1 := √(3 * gbar / (2 * k)) with hc1
    set c2 := 3 / 2 * gbar / k with hc2
    have ha0 : 0 ≤ a := by positivity
    have hc10 : 0 ≤ c1 := by positivity
    have hc20 : 0 ≤ c2 := by positivity
    have h1 : 0 < gbar * (1 / l + √l * η) := by positivity
    have h2 : η * c2 ≤ c2 * (√l * η) := by
      have : 0 ≤ c2 * η := by positivity
      nlinarith
    have h3 : 0 ≤ a * (√l * η) := by positivity
    have h4 : 0 ≤ (c1 + c2) * (1 / l) := by positivity
    have e2 : a / l = a * (1 / l) := by ring
    rw [e2]; nlinarith
  have bd : ∀ t y : ℝ, 0 ≤ t → t ^ 2 = A * (1 + y) → y ≤ 1 / 2 →
      |t * G t - gbar * (1 + y)| < gbar * ε := by
    intro t y ht hty hy
    refine lt_of_le_of_lt ?_ herr
    obtain ⟨n1, n2⟩ := hn t ht
    have m1 := mul_le_mul_of_nonneg_left n1 ht
    have m2 := mul_le_mul_of_nonneg_left n2 ht
    have e1 : t * (k * (t / l)) = gbar * (1 + y) := by
      calc _ = k * t ^ 2 / l := by ring
        _ = _ := by rw [hty, hA]; field_simp
    have ht2 : t ^ 2 ≤ 3 / 2 * A := by rw [hty]; nlinarith
    have ht3 : t ≤ √(3 * gbar / (2 * k)) * √l := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le (ht2.trans (le_of_eq ?_))
      rw [hA]; field_simp
    have e2 : t * (η * (1 + t / l)) ≤ η * (√(3 * gbar / (2 * k)) * √l + 3 / 2 * gbar / k) := by
      have : t ^ 2 / l ≤ 3 / 2 * gbar / k := by
        rw [div_le_iff₀ hl]; refine ht2.trans (le_of_eq ?_); rw [hA]; field_simp
      calc _ = η * (t + t ^ 2 / l) := by ring
        _ ≤ _ := by gcongr
    have hy1 : 0 ≤ 1 + y := by
      have : 0 ≤ A * (1 + y) := by rw [← hty]; positivity
      exact nonneg_of_mul_nonneg_right this hA0
    have e3 : t * (k * (t / l)) * (t ^ 2 / (2 * l ^ 2)) ≤ 9 / 8 * gbar ^ 2 / k / l := by
      rw [e1]
      calc _ ≤ gbar * (1 + 1 / 2) * (3 / 2 * A / (2 * l ^ 2)) := by gcongr
        _ = _ := by rw [hA]; field_simp; norm_num
    have e4 : 0 ≤ 9 / 8 * gbar ^ 2 / k / l := by positivity
    have e5 : 0 ≤ η * (√(3 * gbar / (2 * k)) * √l + 3 / 2 * gbar / k) := by positivity
    rw [abs_le]
    constructor
    · have : t * (k * (t / l) * (1 - t ^ 2 / (2 * l ^ 2)) - η * (1 + t / l)) =
        t * (k * (t / l)) - t * (k * (t / l)) * (t ^ 2 / (2 * l ^ 2)) - t * (η * (1 + t / l)) := by ring
      rw [this] at m1; linarith
    · have : t * (k * (t / l) + η * (1 + t / l)) = t * (k * (t / l)) + t * (η * (1 + t / l)) := by ring
      rw [this] at m2; linarith
  have hsqA : ∀ y : ℝ, -(1 / 2) ≤ y → √(A * (1 + y)) ^ 2 = A * (1 + y) := fun y hy =>
    Real.sq_sqrt (mul_nonneg hA0.le (by linarith))
  have up : tauN G gbar ≤ √(A * (1 + ε)) := by
    have := (abs_lt.1 (bd _ ε (Real.sqrt_nonneg _) (hsqA ε (by linarith)) hε2)).1
    exact (h.tauN_iff hg).1 (by nlinarith)
  have lo : √(A * (1 + -ε)) < tauN G gbar := by
    have := (abs_lt.1 (bd _ (-ε) (Real.sqrt_nonneg _) (hsqA (-ε) (by linarith)) (by linarith))).2
    by_contra hc; push Not at hc
    have := (h.tauN_iff hg).2 hc
    nlinarith
  have hτ : 0 < tauN G gbar := hg.trans_le (h.tauN_ge hg)
  have up2 : tauN G gbar ^ 2 ≤ A * (1 + ε) := by
    rw [← hsqA ε (by linarith)]; exact pow_le_pow_left₀ hτ.le up 2
  have lo2 : A * (1 + -ε) ≤ tauN G gbar ^ 2 := by
    rw [← hsqA (-ε) (by linarith)]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) lo.le 2
  have eA : 1 / k * gbar * l = A := by rw [hA]; ring
  rw [eA]
  set y := tauN G gbar ^ 2 / A - 1 with hy
  have hyA : tauN G gbar ^ 2 = A * (1 + y) := by rw [hy]; field_simp; ring
  have hyb : |y| ≤ ε := by
    rw [abs_le]; rw [hyA] at up2 lo2
    constructor
    · have := le_of_mul_le_mul_left lo2 hA0; linarith
    · have := le_of_mul_le_mul_left up2 hA0; linarith
  refine ⟨hyb, (h.tauN_iff hg).2 le_rfl, ?_⟩
  have h1 := (abs_lt.1 (bd _ y hτ.le hyA ((abs_le.1 hyb).2.trans hε2))).2
  have := (abs_le.1 hyb).2
  nlinarith

/-! ## The unit of `M` pods -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {v gbar : ℝ}

/-- `F` for a unit with no-fee flow `f` and quadratic friction `b`. -/
noncomputable def FQ (P : Measure Ω) (f : Ω → ℝ) (b : ℝ) : ℝ → ℝ := F P fun ω => quadV b (f ω)

/-- `τ_M`: the least locking rate of the unit of `M` pods with friction `b` on its net order. -/
noncomputable def tauM (P : Measure Ω) (Y : ℕ → Ω → ℝ) (gbar b : ℝ) (M : ℕ) : ℝ :=
  tauN (FQ P (flow Y M) b) gbar

omit [IsProbabilityMeasure P] in
lemma FQ_eq (f : Ω → ℝ) {b : ℝ} (hb : 0 < b) (t : ℝ) : FQ P f b t = P.real {ω | |f ω| ≤ t / b} := by
  unfold FQ F; simp only [quad_choke hb]
  congr 1; ext ω; simp only [mem_ofPred_eq]; rw [le_div_iff₀ hb, mul_comm]

lemma FQ_dist {f : Ω → ℝ} (hf : Measurable f) {b : ℝ} (hb : 0 < b) : Dist (FQ P f b) :=
  F_dist (quad_desk hb hf)

lemma near_unit (h : Pods P Y v) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ), 1 ≤ M → ∀ b : ℝ, 0 < b →
    Near (FQ P (flow Y M) b) (b * √(v * M)) (C / √M) := by
  obtain ⟨C, hC, hw⟩ := h.window
  have hv := h.pos
  refine ⟨C * (1 + √v), by positivity, fun M hM b hb t ht => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hvM : 0 < v * M := by positivity
  have hx : 0 ≤ t / b := by positivity
  have h1 := abs_le.1 (hw M hM (t / b) hx)
  have hw0 : (v * M).toNNReal ≠ 0 := by simpa using hvM
  obtain ⟨g1, g2⟩ := gauss_window hw0 hx
  rw [Real.coe_toNNReal _ hvM.le] at g1 g2
  rw [FQ_eq _ hb]
  have hs : √(v * M) ^ 2 = v * M := Real.sq_sqrt hvM.le
  have hs0 : 0 < √(v * M) := Real.sqrt_pos.2 hvM
  have e1 : 2 * (t / b) / √(2 * π * (v * M)) = √(2 / π) * (t / (b * √(v * M))) := by
    rw [Real.sqrt_mul (by positivity) (v * M)]
    have : √(2 / π) = 2 / √(2 * π) := by
      rw [show (2 : ℝ) / π = 2 ^ 2 / (2 * π) by field_simp, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
    rw [this]; field_simp
  have e2 : (t / b) ^ 2 / (2 * (v * M)) = t ^ 2 / (2 * (b * √(v * M)) ^ 2) := by
    rw [mul_pow, hs]; field_simp
  rw [e1] at g1 g2; rw [e2] at g2
  have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM0
  have e3 : C * (1 / √M + t / b / M) ≤ C * (1 + √v) / √M * (1 + t / (b * √(v * M))) := by
    have : t / b / M = √v * (t / (b * √(v * M))) / √M := by
      rw [Real.sqrt_mul hv.le]
      have h2 : √v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
      nth_rewrite 1 [← Real.mul_self_sqrt hM0.le]
      field_simp
    rw [this]
    set z := t / (b * √(v * M))
    have hz : 0 ≤ z := by positivity
    calc _ = C / √M * (1 + √v * z) := by ring
      _ ≤ C / √M * ((1 + √v) * (1 + z)) := by gcongr; nlinarith [Real.sqrt_nonneg v]
      _ = _ := by ring
  constructor <;> linarith [h1.1, h1.2]

/-- Both conclusions of `rate_core` for the unit. -/
theorem rate_unit (h : Pods P Y v) (hg : 0 < gbar) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ), 1 ≤ M → ∀ b : ℝ,
    0 < b → ∀ ε, ε = C * (1 / (b * √(v * M)) + √(b * √(v * M)) / √M) → ε ≤ 1 / 2 →
    |tauM P Y gbar b M ^ 2 / (√(π / 2) * gbar * (b * √(v * M))) - 1| ≤ ε ∧
    gbar ≤ tauM P Y gbar b M * FQ P (flow Y M) b (tauM P Y gbar b M) ∧
    tauM P Y gbar b M * FQ P (flow Y M) b (tauM P Y gbar b M) ≤ gbar * (1 + 2 * ε) := by
  obtain ⟨C, hC, hn⟩ := near_unit h
  have hK := KK_ge hg
  refine ⟨KK gbar * (1 + C), by positivity, fun M hM b hb ε hε hε2 => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hv := h.pos
  have hl : 0 < b * √(v * M) := by positivity
  have hle : KK gbar * (1 / (b * √(v * M)) + √(b * √(v * M)) * (C / √M)) ≤ ε := by
    rw [hε, mul_assoc]
    gcongr
    set A := 1 / (b * √(v * M)); set B := √(b * √(v * M)) / √M
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := by positivity
    have e : √(b * √(v * M)) * (C / √M) = C * B := by simp only [B]; ring
    rw [e]; nlinarith [mul_nonneg hC hA]
  obtain ⟨r1, r2, r3⟩ := rate_core (FQ_dist (h.flow_meas M) hb) hg hl (by positivity : 0 ≤ C / √M)
    (hn M hM b hb) rfl (hle.trans hε2)
  exact ⟨r1.trans hle, r2, r3.trans (by gcongr)⟩

/-- **thm:gab_rate (i), first part.**  If `λ_M = b_M √(vM) → ∞` and `λ_M = o(M)` then
`τ_M² = √(π/2) ḡ λ_M (1 + o(1))`. -/
theorem rate_general (h : Pods P Y v) (hg : 0 < gbar) {b : ℕ → ℝ} (hb : ∀ M, 0 < b M)
    (h1 : Tendsto (fun M : ℕ => b M * √(v * M)) atTop atTop)
    (h2 : (fun M : ℕ => b M * √(v * M)) =o[atTop] fun M : ℕ => (M : ℝ)) :
    Tendsto (fun M : ℕ => tauM P Y gbar (b M) M ^ 2 / (√(π / 2) * gbar * (b M * √(v * M)))) atTop (𝓝 1) := by
  obtain ⟨C, hC, hr⟩ := rate_unit h hg
  have t1 : Tendsto (fun M : ℕ => 1 / (b M * √(v * M))) atTop (𝓝 0) := by
    exact h1.inv_tendsto_atTop.congr fun M => (one_div _).symm
  have t2 : Tendsto (fun M : ℕ => √(b M * √(v * M)) / √M) atTop (𝓝 0) := by
    have := (h2.tendsto_div_nhds_zero).sqrt
    rw [Real.sqrt_zero] at this
    refine this.congr fun M => Real.sqrt_div' _ (Nat.cast_nonneg M)
  have t3 := (t1.add t2).const_mul C
  rw [add_zero, mul_zero] at t3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t3
  filter_upwards [t3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), eventually_ge_atTop 1] with M hM hM1
  exact (hr M hM1 (b M) (hb M) _ rfl hM.le).1

lemma quarter {M : ℕ} (hM : 1 ≤ M) : 0 < (M : ℝ) ^ (-(1 / 4) : ℝ) ∧
    (M : ℝ) ^ (-(1 / 4) : ℝ) ≤ 1 ∧ ((M : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2 = 1 / √M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM) (by norm_num), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le, Real.sqrt_eq_rpow, one_div ((M : ℝ) ^ _),
    ← Real.rpow_neg hM0.le]
  norm_num

lemma eps_const {b : ℝ} (hb : 0 < b) (hv : 0 < v) : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M →
    1 / (b * √(v * M)) + √(b * √(v * M)) / √M ≤ C * (M : ℝ) ^ (-(1 / 4) : ℝ) := by
  refine ⟨1 / (b * √v) + √(b * √v), by positivity, fun M hM => ?_⟩
  obtain ⟨q0, q1, q2⟩ := quarter hM
  set q := (M : ℝ) ^ (-(1 / 4) : ℝ)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hs : √(M : ℝ) = 1 / q ^ 2 := by rw [q2]; field_simp
  have hsv := Real.sqrt_pos.2 hv
  have e : √(b * √(v * M)) = √(b * √v) / q := by
    rw [Real.sqrt_mul hv.le, hs, ← mul_assoc, mul_one_div, Real.sqrt_div' _ (by positivity), Real.sqrt_sq q0.le]
  rw [e, Real.sqrt_mul hv.le, hs]
  have e1 : 1 / (b * (√v * (1 / q ^ 2))) = 1 / (b * √v) * q ^ 2 := by field_simp
  have e2 : √(b * √v) / q / (1 / q ^ 2) = √(b * √v) * q := by field_simp
  rw [e1, e2, add_mul]
  gcongr
  nlinarith

/-- **thm:gab_rate (i), eq:gab_sqrt; Main prop:reacting_atom (ii), first sentence.**  For a friction
coefficient `b` that does not depend on `M`: `τ_M² = ḡ b √(πvM/2) (1 + O(M^{-1/4}))`,
`p(τ_M) = ḡ/τ_M (1 + O(M^{-1/4}))` and `p(τ_M) ≍ M^{-1/4}`. -/
theorem rate_sqrt (h : Pods P Y v) (hg : 0 < gbar) {b : ℝ} (hb : 0 < b) :
    ((fun M : ℕ => tauM P Y gbar b M ^ 2 / (gbar * b * √(π * v * M / 2)) - 1) =O[atTop]
      fun M : ℕ => (M : ℝ) ^ (-(1 / 4) : ℝ)) ∧
    ((fun M : ℕ => P.real {ω | resp (quadV b (flow Y M ω)) (tauM P Y gbar b M) = 0} /
      (gbar / tauM P Y gbar b M) - 1) =O[atTop] fun M : ℕ => (M : ℝ) ^ (-(1 / 4) : ℝ)) ∧
    ((fun M : ℕ => P.real {ω | resp (quadV b (flow Y M ω)) (tauM P Y gbar b M) = 0}) =Θ[atTop]
      fun M : ℕ => (M : ℝ) ^ (-(1 / 4) : ℝ)) := by
  have hv := h.pos
  obtain ⟨C, hC, hr⟩ := rate_unit h hg
  obtain ⟨C', hC', he⟩ := eps_const (v := v) hb hv
  have hq : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hq2 := hq.const_mul (C * C')
  rw [mul_zero] at hq2
  have hp : ∀ M : ℕ, P.real {ω | resp (quadV b (flow Y M ω)) (tauM P Y gbar b M) = 0} =
      FQ P (flow Y M) b (tauM P Y gbar b M) := fun M =>
    atom_eq (quad_desk hb (h.flow_meas M))
      (hg.le.trans ((FQ_dist (h.flow_meas M) hb).tauN_ge hg))
  have key : ∀ᶠ M : ℕ in atTop, 1 ≤ M ∧ C * C' * (M : ℝ) ^ (-(1 / 4) : ℝ) ≤ 1 / 2 ∧
      |tauM P Y gbar b M ^ 2 / (gbar * b * √(π * v * M / 2)) - 1| ≤ C * C' * (M : ℝ) ^ (-(1 / 4) : ℝ) ∧
      gbar ≤ tauM P Y gbar b M * FQ P (flow Y M) b (tauM P Y gbar b M) ∧
      tauM P Y gbar b M * FQ P (flow Y M) b (tauM P Y gbar b M) ≤
        gbar * (1 + 2 * (C * C' * (M : ℝ) ^ (-(1 / 4) : ℝ))) := by
    filter_upwards [hq2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), eventually_ge_atTop 1] with M hM hM1
    have hle : C * (1 / (b * √(v * M)) + √(b * √(v * M)) / √M) ≤ C * C' * (M : ℝ) ^ (-(1 / 4) : ℝ) := by
      rw [mul_assoc]; gcongr; exact he M hM1
    obtain ⟨r1, r2, r3⟩ := hr M hM1 b hb _ rfl (hle.trans hM.le)
    have e : √(π / 2) * gbar * (b * √(v * M)) = gbar * b * √(π * v * M / 2) := by
      rw [show π * v * M / 2 = π / 2 * (v * M) by ring, Real.sqrt_mul (by positivity : 0 ≤ π / 2) (v * M)]; ring
    rw [e] at r1
    exact ⟨hM1, hM.le, r1.trans hle, r2, r3.trans (by gcongr)⟩
  refine ⟨?_, ?_, ?_⟩
  · refine IsBigO.of_bound (C * C') ?_
    filter_upwards [key] with M ⟨_, _, k1, _, _⟩
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]; exact k1
  · refine IsBigO.of_bound (2 * (C * C')) ?_
    filter_upwards [key] with M ⟨_, _, _, k2, k3⟩
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), hp]
    have hτ : 0 < tauM P Y gbar b M := hg.trans_le ((FQ_dist (h.flow_meas M) hb).tauN_ge hg)
    rw [div_div_eq_mul_div, mul_comm (FQ _ _ _ _), abs_le]
    constructor
    · have : 1 ≤ tauM P Y gbar b M * FQ P (flow Y M) b (tauM P Y gbar b M) / gbar := by rwa [one_le_div hg]
      have h0 : 0 ≤ 2 * (C * C') * (M : ℝ) ^ (-(1 / 4) : ℝ) := by positivity
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hg]; linarith
  · -- `p = (ḡ/τ)(1+O)`, `τ² ≍ √M`
    set A := gbar * b * √(π * v / 2) with hA
    have hA0 : 0 < A := by positivity
    have hsA := Real.sqrt_pos.2 hA0
    have both : ∀ᶠ M : ℕ in atTop,
        gbar / (√2 * √A) * (M : ℝ) ^ (-(1 / 4) : ℝ) ≤ FQ P (flow Y M) b (tauM P Y gbar b M) ∧
        FQ P (flow Y M) b (tauM P Y gbar b M) ≤ 2 * gbar * √2 / √A * (M : ℝ) ^ (-(1 / 4) : ℝ) := by
      filter_upwards [key] with M ⟨hM1, k0, k1, k2, k3⟩
      obtain ⟨q0, q1, q2⟩ := quarter hM1
      set q := (M : ℝ) ^ (-(1 / 4) : ℝ)
      have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
      have hτ : 0 < tauM P Y gbar b M := hg.trans_le ((FQ_dist (h.flow_meas M) hb).tauN_ge hg)
      set τ := tauM P Y gbar b M
      set p := FQ P (flow Y M) b τ
      have e : gbar * b * √(π * v * M / 2) = A / q ^ 2 := by
        rw [q2, hA, show π * v * M / 2 = π * v / 2 * M by ring, Real.sqrt_mul (by positivity)]; field_simp
      rw [e] at k1
      have hAq : 0 < A / q ^ 2 := by positivity
      have k1' := abs_le.1 (k1.trans k0)
      have u1 : τ ^ 2 ≤ 2 * (A / q ^ 2) := by
        have := k1'.2; rw [sub_le_iff_le_add, div_le_iff₀ hAq] at this; linarith
      have u2 : 1 / 2 * (A / q ^ 2) ≤ τ ^ 2 := by
        have : 1 / 2 ≤ τ ^ 2 / (A / q ^ 2) := by linarith [k1'.1]
        rwa [le_div_iff₀ hAq] at this
      have w1 : τ ≤ √2 * √A / q := by
        refine (sq_le_sq₀ hτ.le (by positivity)).1 ?_
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hA0.le]
        refine u1.trans (le_of_eq (by ring))
      have w2 : √A / (√2 * q) ≤ τ := by
        refine (sq_le_sq₀ (by positivity) hτ.le).1 ?_
        rw [div_pow, mul_pow, Real.sq_sqrt hA0.le, Real.sq_sqrt (by norm_num)]
        refine le_trans (le_of_eq (by field_simp)) u2
      constructor
      · have : gbar / τ ≤ p := by rw [div_le_iff₀ hτ]; linarith
        refine le_trans ?_ this
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hτ]
        have := mul_le_mul_of_nonneg_left w1 (by positivity : 0 ≤ gbar * q)
        refine this.trans (le_of_eq (by field_simp))
      · have : p ≤ 2 * gbar / τ := by rw [le_div_iff₀ hτ]; nlinarith
        refine this.trans ?_
        rw [div_le_iff₀ hτ]
        have := mul_le_mul_of_nonneg_left w2 (by positivity : 0 ≤ 2 * gbar * √2 / √A * q)
        refine le_trans (le_of_eq (by field_simp)) this
    simp only [hp]
    constructor
    · refine IsBigO.of_bound (2 * gbar * √2 / √A) ?_
      filter_upwards [both] with M hM
      rw [Real.norm_of_nonneg ((FQ_dist (h.flow_meas M) hb).nonneg _), Real.norm_of_nonneg (by positivity)]
      exact hM.2
    · refine IsBigO.of_bound (gbar / (√2 * √A))⁻¹ ?_
      filter_upwards [both] with M hM
      rw [Real.norm_of_nonneg ((FQ_dist (h.flow_meas M) hb).nonneg _), Real.norm_of_nonneg (by positivity)]
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]; exact hM.1

/-! ## (ii) Bounded `λ_M` -/

/-- `2Φ(y) - 1`. -/
noncomputable def ng (y : ℝ) : ℝ := 2 * cdf (gaussianReal 0 1) y - 1

lemma cdf_sub {a b : ℝ} (hab : a ≤ b) :
    cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a = ∫ z in a..b, gaussianPDFReal 0 1 z := by
  rw [cdf_eq_real, cdf_eq_real, intervalIntegral.integral_of_le hab]
  have hd : (Iic b) = Iic a ∪ Ioc a b := (Iic_union_Ioc_eq_Iic hab).symm
  have h1 : (gaussianReal 0 1).real (Ioc a b) = ∫ z in Ioc a b, gaussianPDFReal 0 1 z := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun z => gaussianPDFReal_nonneg _ _ _)]
  rw [hd, measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, h1]; ring

lemma ng_strictMono : StrictMono ng := fun a b hab => by
  have h := cdf_sub hab.le
  have : 0 < ∫ z in a..b, gaussianPDFReal 0 1 z :=
    intervalIntegral.intervalIntegral_pos_of_pos (integrable_gaussianPDFReal 0 1).intervalIntegrable
      (fun z => gaussianPDFReal_pos _ _ _ one_ne_zero) hab
  unfold ng; linarith

lemma ng_cont : Continuous ng := by
  have : cdf (gaussianReal 0 1) = fun y => cdf (gaussianReal 0 1) 0 + ∫ z in (0 : ℝ)..y, gaussianPDFReal 0 1 z := by
    funext y
    rcases le_total 0 y with h | h
    · rw [← cdf_sub h]; ring
    · rw [intervalIntegral.integral_symm, ← cdf_sub h]; ring
  have hc : Continuous (cdf (gaussianReal 0 1)) := by
    rw [this]
    exact continuous_const.add (intervalIntegral.continuous_primitive
      (fun _ _ => (integrable_gaussianPDFReal 0 1).intervalIntegrable) 0)
  exact (continuous_const.mul hc).sub continuous_const

lemma ng_eq {y : ℝ} (hy : 0 ≤ y) : (gaussianReal 0 1).real (Icc (-y) y) = ng y := by
  have hna : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h1 : (gaussianReal 0 1).real (Iic (-y)) = 1 - cdf (gaussianReal 0 1) y := by
    have hneg := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at hneg
    have : (gaussianReal 0 1).real (Iic (-y)) = (gaussianReal 0 1).real (Ici y) := by
      nth_rewrite 1 [← hneg]
      rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
      congr 1; ext z; simp
    rw [this, measureReal_congr Ioi_ae_eq_Ici.symm, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  have h2 := cdf_sub (show -y ≤ y by linarith)
  have h3 : (gaussianReal 0 1).real (Icc (-y) y) = ∫ z in (-y)..y, gaussianPDFReal 0 1 z := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun z => gaussianPDFReal_nonneg _ _ _),
      intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  rw [h3, ← h2, cdf_eq_real (gaussianReal 0 1) (-y), h1]; unfold ng; ring

lemma gauss_scale {w : ℝ≥0} (hw : w ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal 0 w).real (Icc (-x) x) = ng (x / √w) := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast pos_iff_ne_zero.2 hw
  have hs := Real.sqrt_pos.2 hw0
  have e : gaussianReal 0 w = (gaussianReal 0 1).map (√(w : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; ext; simp
  rw [e, map_measureReal_apply (by fun_prop) measurableSet_Icc, ← ng_eq (by positivity)]
  congr 1; ext z; simp only [mem_preimage, mem_Icc]
  rw [← neg_div, div_le_iff₀ hs, le_div_iff₀ hs, mul_comm z]

/-- Continuity of `τ_N` in the distribution function, at a limit whose locking product crosses `ḡ`
strictly at `t₀`. -/
theorem tauN_limit {G : ℕ → ℝ → ℝ} (h : ∀ᶠ M in atTop, Dist (G M)) {gbar : ℝ} (hg : 0 < gbar)
    {G₀ : ℝ → ℝ} {t₀ : ℝ} (ht : 0 < t₀) (hG : ∀ t, 0 < t → Tendsto (fun M => G M t) atTop (𝓝 (G₀ t)))
    (hlt : ∀ t, 0 < t → t < t₀ → t * G₀ t < gbar) (hgt : ∀ t, t₀ < t → gbar < t * G₀ t) :
    Tendsto (fun M => tauN (G M) gbar) atTop (𝓝 t₀) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · set t := (max a 0 + t₀) / 2
    have h0 : max a 0 < t₀ := max_lt ha ht
    have t0 : 0 < t := by have := le_max_right a 0; simp only [t]; linarith
    have ta : a < t := by have := le_max_left a 0; simp only [t]; linarith
    have := (hG t t0).const_mul t
    filter_upwards [this.eventually (gt_mem_nhds (hlt t t0 (by simp only [t]; linarith))), h] with M hM hD
    refine ta.trans ?_
    by_contra hc; push Not at hc
    exact absurd ((hD.tauN_iff hg).2 hc) (not_le.2 hM)
  · set t := (t₀ + a) / 2
    have t1 : t₀ < t := by simp only [t]; linarith
    have := (hG t (ht.trans t1)).const_mul t
    filter_upwards [this.eventually (lt_mem_nhds (hgt t t1)), h] with M hM hD
    exact ((hD.tauN_iff hg).1 hM.le).trans_lt (by simp only [t]; linarith)

lemma ng_dist {l : ℝ} (hl : 0 < l) : Dist fun t => max (ng (t / l)) 0 where
  mono := fun a b hab => max_le_max (ng_strictMono.monotone (by gcongr)) le_rfl
  nonneg := fun _ => le_max_right _ _
  le_one := fun x => max_le (by unfold ng; linarith [cdf_le_one (gaussianReal 0 1) (x / l)]) zero_le_one
  right := fun x => ((ng_cont.comp (continuous_id.div_const l)).max continuous_const).continuousWithinAt
  one := by
    have h1 : Tendsto ng atTop (𝓝 1) := by
      have := ((tendsto_cdf_atTop (gaussianReal 0 1)).const_mul 2).sub_const 1
      unfold ng; convert this using 2; norm_num
    have := (h1.comp (tendsto_id.atTop_div_const hl)).max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using this

lemma ng_zero : ng 0 = 0 := by
  have hna : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← ng_eq le_rfl, neg_zero, Icc_self, measureReal_def, measure_singleton, ENNReal.toReal_zero]

/-- `τ (2Φ(τ/λ) - 1) = ḡ` has exactly one positive root. -/
theorem root_unique {l : ℝ} (hl : 0 < l) (hg : 0 < gbar) : ∃! t : ℝ, 0 < t ∧ t * ng (t / l) = gbar := by
  have hD := ng_dist hl
  have hpos : ∀ t, 0 < t → 0 < ng (t / l) := fun t ht => by
    rw [← ng_zero]; exact ng_strictMono (by positivity)
  have hsm : ∀ a b, 0 < a → a < b → a * ng (a / l) < b * ng (b / l) := fun a b ha hab =>
    mul_lt_mul hab (ng_strictMono.monotone (by gcongr)) (hpos a ha) (ha.trans hab).le
  have h1 := hD.tauN_eq hg ((ng_cont.comp (continuous_id.div_const l)).max continuous_const)
  have h0 := hg.trans_le (hD.tauN_ge hg)
  change tauN (fun t => max (ng (t / l)) 0) gbar * max (ng (tauN (fun t => max (ng (t / l)) 0) gbar / l)) 0 = gbar at h1
  rw [max_eq_left (hpos _ h0).le] at h1
  refine ⟨_, ⟨h0, h1⟩, fun t ⟨ht, hte⟩ => ?_⟩
  rcases lt_trichotomy t (tauN (fun t => max (ng (t / l)) 0) gbar) with h | h | h
  · have := hsm _ _ ht h; rw [hte, h1] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := hsm _ _ h0 h; rw [hte, h1] at this; exact absurd this (lt_irrefl _)

/-- **thm:gab_rate (ii), first sentence.** If `λ_M → λ ∈ (0,∞)` then `τ_M` tends to the root. -/
theorem rate_bounded (h : Pods P Y v) (hg : 0 < gbar) {b : ℕ → ℝ} (hb : ∀ M, 0 < b M) {l : ℝ} (hl : 0 < l)
    (h1 : Tendsto (fun M : ℕ => b M * √(v * M)) atTop (𝓝 l)) {t₀ : ℝ} (ht : 0 < t₀)
    (hr : t₀ * ng (t₀ / l) = gbar) :
    Tendsto (fun M : ℕ => tauM P Y gbar (b M) M) atTop (𝓝 t₀) := by
  have hv := h.pos
  have hpos : ∀ t, 0 < t → 0 < ng (t / l) := fun t ht => by
    rw [← ng_zero]; exact ng_strictMono (by positivity)
  have hsm : ∀ a b, 0 < a → a < b → a * ng (a / l) < b * ng (b / l) := fun a b ha hab =>
    mul_lt_mul hab (ng_strictMono.monotone (by gcongr)) (hpos a ha) (ha.trans hab).le
  refine tauN_limit (G₀ := fun t => ng (t / l)) (Eventually.of_forall fun M => FQ_dist (h.flow_meas M) (hb M))
    hg ht (fun t h0 => ?_) (fun t h0 hlt => hr ▸ hsm t t₀ h0 hlt) (fun t hgt => hr ▸ hsm t₀ t ht hgt)
  obtain ⟨C, hC, hw⟩ := h.window
  have a1 : Tendsto (fun M : ℕ => ng (t / (b M * √(v * M)))) atTop (𝓝 (ng (t / l))) :=
    (ng_cont.tendsto _).comp (tendsto_const_nhds.div h1 hl.ne')
  have hsq : Tendsto (fun M : ℕ => 1 / √(M : ℝ)) atTop (𝓝 0) := by
    have := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    exact this.congr fun M => (one_div _).symm
  have a2 : Tendsto (fun M : ℕ => C * (1 / √M + √v * (t / (b M * √(v * M))) * (1 / √M))) atTop (𝓝 0) := by
    have := (hsq.add (((tendsto_const_nhds (x := t)).div h1 hl.ne').const_mul √v |>.mul hsq)).const_mul C
    simpa using this
  have a3 : Tendsto (fun M : ℕ => FQ P (flow Y M) (b M) t - ng (t / (b M * √(v * M)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ a2
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have hvM : 0 < v * M := by positivity
    have hbM := hb M
    have hw0 : (v * M).toNNReal ≠ 0 := by simpa using hvM
    have := hw M hM (t / b M) (by positivity)
    rw [gauss_scale hw0 (by positivity), Real.coe_toNNReal _ hvM.le, div_div, ← FQ_eq _ hbM] at this
    rw [Real.norm_eq_abs]
    refine this.trans (le_of_eq ?_)
    have h2 : √v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
    have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM0
    congr 2
    rw [Real.sqrt_mul hv.le]
    nth_rewrite 1 [← Real.mul_self_sqrt hM0.le]
    field_simp
  have := a3.add a1
  simpa using this

lemma pods_moment (h : Pods P Y v) (M : ℕ) :
    Integrable (fun ω => flow Y M ω ^ 2) P ∧ ∫ ω, flow Y M ω ^ 2 ∂P = v * M := by
  have hL0 : MemLp (Y 0) 2 P := (memLp_two_iff_integrable_sq (h.meas 0).aestronglyMeasurable).2
    (moments (h.meas 0) h.third).2
  have hL : ∀ m, MemLp (Y m) 2 P := fun m => (h.ident m).memLp_iff.2 hL0
  have hS : MemLp (flow Y M) 2 P := memLp_finsetSum _ fun m _ => hL m
  have hmn : ∫ ω, flow Y M ω ∂P = 0 := by
    unfold flow
    rw [integral_finsetSum _ fun m _ => (hL m).integrable (by norm_num)]
    exact Finset.sum_eq_zero fun m _ => by rw [(h.ident m).integral_eq, h.mean]
  have hvar : Var[flow Y M; P] = v * M := by
    have := IndepFun.variance_sum (μ := P) (X := Y) (s := Finset.range M) (fun m _ => hL m)
      (fun i _ j _ hij => h.indep.indepFun hij)
    rw [show flow Y M = ∑ m ∈ Finset.range M, Y m by funext ω; simp [flow], this,
      Finset.sum_congr rfl fun m _ => (h.ident m).variance_eq, variance_eq_sub hL0, h.mean]
    simp [h.var, mul_comm]
  refine ⟨hS.integrable_sq, ?_⟩
  have := variance_eq_sub hS
  rw [hmn, hvar] at this
  simpa using this.symm

/-- Chebyshev: `F(t) ≥ 1 - (λ_M/t)²`. -/
lemma FQ_cheb (h : Pods P Y v) (M : ℕ) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    1 - b ^ 2 * (v * M) / t ^ 2 ≤ FQ P (flow Y M) b t := by
  obtain ⟨hi, he⟩ := pods_moment h M
  rw [FQ_eq _ hb]
  have hm : MeasurableSet {ω | |flow Y M ω| ≤ t / b} := measurableSet_le (h.flow_meas M).abs measurable_const
  have hx : 0 < (t / b) ^ 2 := by positivity
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P) (Eventually.of_forall fun ω => sq_nonneg (flow Y M ω)) hi ((t / b) ^ 2)
  rw [he] at h1
  have h2 : P.real {ω | |flow Y M ω| ≤ t / b}ᶜ ≤ P.real {ω | (t / b) ^ 2 ≤ flow Y M ω ^ 2} := by
    refine measureReal_mono fun ω hω => ?_
    have hω' : t / b < |flow Y M ω| := not_le.1 hω
    show (t / b) ^ 2 ≤ flow Y M ω ^ 2
    rw [← sq_abs (flow Y M ω)]; exact pow_le_pow_left₀ (by positivity) hω'.le 2
  rw [probReal_compl_eq_one_sub hm] at h2
  have h3 : P.real {ω | (t / b) ^ 2 ≤ flow Y M ω ^ 2} ≤ v * M / (t / b) ^ 2 := by
    rw [le_div_iff₀ hx, mul_comm]; exact h1
  have e : v * M / (t / b) ^ 2 = b ^ 2 * (v * M) / t ^ 2 := by field_simp
  rw [e] at h3; linarith

/-- **thm:gab_rate (ii), second sentence.** If `λ_M → 0` then `τ_M → ḡ`. -/
theorem rate_small (h : Pods P Y v) (hg : 0 < gbar) {b : ℕ → ℝ} (hb : ∀ M, 0 < b M)
    (h1 : Tendsto (fun M : ℕ => b M * √(v * M)) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ => tauM P Y gbar (b M) M) atTop (𝓝 gbar) := by
  refine tauN_tendsto (fun M => FQ_dist (h.flow_meas M) (hb M)) hg fun t ht => ?_
  have hv := h.pos
  have h2 : Tendsto (fun M : ℕ => 1 - (b M * √(v * M)) ^ 2 / t ^ 2) atTop (𝓝 1) := by
    simpa using ((h1.pow 2).div_const (t ^ 2)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (fun M => ?_)
    fun M => (FQ_dist (h.flow_meas M) (hb M)).le_one t
  have := FQ_cheb h M (hb M) ht
  show 1 - (b M * √(v * M)) ^ 2 / t ^ 2 ≤ _
  rw [mul_pow, Real.sq_sqrt (by positivity)]; exact this

/-- **thm:gab_rate (ii), last sentence.** Friction `b/M` on the net order. -/
theorem rate_own (h : Pods P Y v) (hg : 0 < gbar) {b : ℝ} (hb : 0 < b) {M : ℕ}
    (hM : b ^ 2 * v / gbar ^ 2 < M) :
    gbar ≤ tauM P Y gbar (b / M) M ∧
      tauM P Y gbar (b / M) M ≤ gbar * (1 - b ^ 2 * v / (M * gbar ^ 2))⁻¹ := by
  have hv := h.pos
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have hD := FQ_dist (P := P) (h.flow_meas M) (div_pos hb hM0)
  have h1 := FQ_cheb h M (div_pos hb hM0) hg
  have e : (b / M) ^ 2 * (v * M) / gbar ^ 2 = b ^ 2 * v / (M * gbar ^ 2) := by field_simp
  rw [e] at h1
  have h2 : 0 < 1 - b ^ 2 * v / (M * gbar ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]
    rwa [div_lt_iff₀ (by positivity)] at hM
  refine ⟨hD.tauN_ge hg, (hD.tauN_le hg (h2.trans_le h1)).trans (max_le ?_ ?_)⟩
  · refine le_mul_of_one_le_right hg.le ((one_le_inv₀ h2).2 ?_)
    have : 0 ≤ b ^ 2 * v / (M * gbar ^ 2) := by positivity
    linarith
  · rw [div_eq_mul_inv]; gcongr

/-! ## Minimal friction for a given net order -/

/-- For a given total the least value of `(b/2)(Σ z)² + (c/2) Σ z²`, `z = x - Y`, is
`½ (b + c/M)(Σ x - Σ Y)²`, attained at equal `z`. -/
theorem least_friction {M : ℕ} (hM : 0 < M) {b c : ℝ} (hc : 0 ≤ c) (y : Fin M → ℝ) (S : ℝ) :
    IsLeast ((fun x : Fin M → ℝ => b / 2 * (∑ m, (x m - y m)) ^ 2 + c / 2 * ∑ m, (x m - y m) ^ 2) ''
      {x | ∑ m, x m = S}) (1 / 2 * (b + c / M) * (S - ∑ m, y m) ^ 2) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  constructor
  · refine ⟨fun m => y m + (S - ∑ m, y m) / M, ?_, ?_⟩
    · show ∑ m, (y m + (S - ∑ m, y m) / M) = S
      rw [Finset.sum_add_distrib]; simp; field_simp; ring
    · simp only [add_sub_cancel_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : ∑ m, x m = S := hx
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun m => x m - y m)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have e : ∑ m, (x m - y m) = S - ∑ m, y m := by rw [Finset.sum_sub_distrib, hx']
    rw [e] at h1
    show _ ≤ b / 2 * (∑ m, (x m - y m)) ^ 2 + c / 2 * ∑ m, (x m - y m) ^ 2
    rw [e]
    have h2 : (S - ∑ m, y m) ^ 2 / M ≤ ∑ m, (x m - y m) ^ 2 := by rw [div_le_iff₀ hM0]; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c / 2)
    have e2 : 1 / 2 * (b + c / M) * (S - ∑ m, y m) ^ 2 =
      b / 2 * (S - ∑ m, y m) ^ 2 + c / 2 * ((S - ∑ m, y m) ^ 2 / M) := by ring
    linarith

/-- **The netted desk is a unit with friction `b + c/M`.** Every minimizer over all pod trades of the
loss plus the netted fee has net order `resp (quadV (b + c/M) (Σ Y)) τ`. -/
theorem netted_unit {M : ℕ} (hM : 0 < M) {b c τ : ℝ} (hc : 0 ≤ c) (hbc : 0 < b + c / M) (hτ : 0 ≤ τ)
    (y : Fin M → ℝ) {x : Fin M → ℝ}
    (hx : IsMinOn (fun x : Fin M → ℝ => b / 2 * (∑ m, (x m - y m)) ^ 2 + c / 2 * ∑ m, (x m - y m) ^ 2 +
      τ * |∑ m, x m|) univ x) :
    ∑ m, x m = resp (quadV (b + c / M) (∑ m, y m)) τ ∧
    b / 2 * (∑ m, (x m - y m)) ^ 2 + c / 2 * ∑ m, (x m - y m) ^ 2 =
      1 / 2 * (b + c / M) * (∑ m, x m - ∑ m, y m) ^ 2 := by
  have hlow := (least_friction hM hc y (b := b) (∑ m, x m)).2 ⟨x, rfl, rfl⟩
  have key : ∀ S : ℝ, b / 2 * (∑ m, (x m - y m)) ^ 2 + c / 2 * ∑ m, (x m - y m) ^ 2 + τ * |∑ m, x m| ≤
      1 / 2 * (b + c / M) * (S - ∑ m, y m) ^ 2 + τ * |S| := fun S => by
    obtain ⟨x', hx', he⟩ := (least_friction hM hc y (b := b) S).1
    have := hx (mem_univ x')
    simp only at he
    simp only [mem_ofPred_eq] at this hx'
    rw [← he, ← hx']; exact this
  constructor
  · refine (resp_unique (quad_strict hbc _) hτ fun S _ => ?_).symm
    have := key S
    simp only [mem_ofPred_eq, obj, quadV]
    simp only at hlow
    nlinarith
  · have := key (∑ m, x m)
    simp only at hlow
    linarith

/-! ## cor:gab_nonquad -/

omit [IsProbabilityMeasure P] in
lemma tauN_anti {G H : ℝ → ℝ} (hG : Dist G) (hH : Dist H) (hg : 0 < gbar) (hle : ∀ t, 0 < t → G t ≤ H t) :
    tauN H gbar ≤ tauN G gbar := by
  have h1 := (hG.tauN_isLeast hg).1
  exact (hH.tauN_isLeast hg).2 ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left (hle _ h1.1) h1.1.le)⟩

lemma choke_diff {V : ℝ → ℝ} (hd : DifferentiableAt ℝ V 0) : choke V = |deriv V 0| := by
  unfold choke V77Jump.rd V77Jump.ld
  rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _),
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _)]
  exact max_eq_left (abs_nonneg _)

/-- **cor:gab_nonquad.** -/
theorem nonquad (h : Pods P Y v) (hg : 0 < gbar) {V : ℕ → Ω → ℝ → ℝ} (hV : ∀ M, Desk (V M) (flow Y M))
    (hd : ∀ M ω, Differentiable ℝ (V M ω)) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂)
    (hlo : ∀ M ω x y, b₁ * |x - y| ≤ |deriv (V M ω) x - deriv (V M ω) y|)
    (hhi : ∀ M ω x y, |deriv (V M ω) x - deriv (V M ω) y| ≤ b₂ * |x - y|) :
    ∃ e₁ e₂ : ℕ → ℝ, Tendsto e₁ atTop (𝓝 0) ∧ Tendsto e₂ atTop (𝓝 0) ∧ ∀ M : ℕ, 1 ≤ M →
      √(π / 2) * gbar * b₁ * √(v * M) * (1 + e₁ M) ≤ tauN (F P (V M)) gbar ^ 2 ∧
      tauN (F P (V M)) gbar ^ 2 ≤ √(π / 2) * gbar * b₂ * √(v * M) * (1 + e₂ M) := by
  have hv := h.pos
  have hsM : Tendsto (fun M : ℕ => √(v * M)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hv)
  have hb₂ : 0 < b₂ := hb₁.trans_le hb
  have R : ∀ b : ℝ, 0 < b → Tendsto (fun M : ℕ => tauM P Y gbar b M ^ 2 / (√(π / 2) * gbar * (b * √(v * M))) - 1)
      atTop (𝓝 0) := fun b hb => by
    have := (rate_general h hg (b := fun _ => b) (fun _ => hb) (hsM.const_mul_atTop hb) ?_).sub_const 1
    · simpa using this
    · refine IsLittleO.const_mul_left ?_ b
      have h1 : (fun M : ℕ => √(v * M)) = fun M : ℕ => √v * √(M : ℝ) := by
        funext M; exact Real.sqrt_mul hv.le _
      rw [h1]
      refine IsLittleO.const_mul_left ?_ _
      rw [isLittleO_iff_tendsto' (by filter_upwards [eventually_ge_atTop 1] with M hM h0; exfalso; have : (0:ℝ) < M := by exact_mod_cast hM
                                     exact this.ne' h0)]
      have h2 := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M hM
      have : (0:ℝ) < M := by exact_mod_cast hM
      show (√(M : ℝ))⁻¹ = _
      exact (Real.sqrt_div_self).symm
  have hch : ∀ M ω, choke (V M ω) = |deriv (V M ω) 0| := fun M ω => choke_diff (hd M ω 0)
  have hz : ∀ M ω, deriv (V M ω) (flow Y M ω) = 0 := fun M ω =>
    (IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => (hV M).max ω (mem_univ x)))
  have c1 : ∀ M ω, b₁ * |flow Y M ω| ≤ choke (V M ω) := fun M ω => by
    have := hlo M ω 0 (flow Y M ω); rwa [hz, sub_zero, zero_sub, abs_neg, ← hch] at this
  have c2 : ∀ M ω, choke (V M ω) ≤ b₂ * |flow Y M ω| := fun M ω => by
    have := hhi M ω 0 (flow Y M ω); rwa [hz, sub_zero, zero_sub, abs_neg, ← hch] at this
  refine ⟨_, _, R b₁ hb₁, R b₂ hb₂, fun M hM => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hD := F_dist (μ := P) (hV M)
  have t1 : tauM P Y gbar b₁ M ≤ tauN (F P (V M)) gbar := by
    refine tauN_anti hD (FQ_dist (h.flow_meas M) hb₁) hg fun t _ => measureReal_mono fun ω hω => ?_
    show choke (quadV b₁ (flow Y M ω)) ≤ t
    rw [quad_choke hb₁]; exact (c1 M ω).trans hω
  have t2 : tauN (F P (V M)) gbar ≤ tauM P Y gbar b₂ M := by
    refine tauN_anti (FQ_dist (h.flow_meas M) hb₂) hD hg fun t _ => measureReal_mono fun ω hω => ?_
    have hω' : choke (quadV b₂ (flow Y M ω)) ≤ t := hω
    rw [quad_choke hb₂] at hω'; exact (c2 M ω).trans hω'
  have p1 : 0 < tauM P Y gbar b₁ M := hg.trans_le ((FQ_dist (h.flow_meas M) hb₁).tauN_ge hg)
  have p2 : 0 < tauN (F P (V M)) gbar := p1.trans_le t1
  constructor
  · refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ p1.le t1 2)
    field_simp; ring
  · refine (pow_le_pow_left₀ p2.le t2 2).trans (le_of_eq ?_)
    field_simp; ring

/-! ## The remark "Any convex fee" -/

section convex
open V77Jump MFNettingAtom

/-- `x` is optimal under the convex fee `φ` iff `V'(x) ∈ ∂φ(x) = [φ'₋(x), φ'₊(x)]`. -/
theorem convex_opt {V φ : ℝ → ℝ} (hV : ConcaveOn ℝ univ V) (hd : Differentiable ℝ V)
    (hφ : ConvexOn ℝ univ φ) (x : ℝ) :
    IsMaxOn (fun y => V y - φ y) univ x ↔ deriv V x ∈ Icc (ld φ x) (rd φ x) := by
  have hdx := (hd x).hasDerivAt
  constructor
  · intro h
    have hx : ∀ y, V y - V x ≤ φ y - φ x := fun y => by
      have : V y - φ y ≤ V x - φ x := h (mem_univ y)
      linarith
    constructor
    · have a := hdx.hasDerivWithinAt (s := Iio x)
      have b := hasDeriv_ld hφ x
      rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at a b
      refine le_of_tendsto_of_tendsto b a ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
      rw [slope_def_field, slope_def_field]
      exact div_le_div_of_nonpos_of_le (by linarith) (hx y)
    · have a := hdx.hasDerivWithinAt (s := Ioi x)
      have b := hasDeriv_rd hφ x
      rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at a b
      refine le_of_tendsto_of_tendsto a b ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
      rw [slope_def_field, slope_def_field]
      exact div_le_div_of_nonneg_right (hx y) (by linarith)
  · rintro ⟨h1, h2⟩ y _
    have hc : V y - V x ≤ deriv V x * (y - x) := by
      have e1 : rd (fun z => -V z) x = -deriv V x := by
        unfold rd; exact (hdx.neg.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ioi _)
      have e2 : ld (fun z => -V z) x = -deriv V x := by
        unfold ld; exact (hdx.neg.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Iio _)
      rcases le_total x y with hy | hy
      · have := sub_right (φ := fun z => -V z) hV.neg hy; rw [e1] at this; linarith
      · have := sub_left (φ := fun z => -V z) hV.neg hy; rw [e2] at this; linarith
    show V y - φ y ≤ V x - φ x
    rcases le_total x y with hy | hy
    · have := sub_right hφ hy; nlinarith
    · have := sub_left hφ hy; nlinarith

variable {V : Ω → ℝ → ℝ} {φ : ℝ → ℝ} {u s : Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- **Remark "Any convex fee".** The atom of the best response `u` at `x`. -/
theorem convex_atom (hV : ∀ ω, StrictConcaveOn ℝ univ (V ω)) (hd : ∀ ω, Differentiable ℝ (V ω))
    (hφ : ConvexOn ℝ univ φ) (hu : ∀ ω, IsMaxOn (fun y => V ω y - φ y) univ (u ω)) (x : ℝ) :
    P.real {ω | u ω = x} = P.real {ω | deriv (V ω) x ∈ Icc (ld φ x) (rd φ x)} := by
  congr 1; ext ω
  show u ω = x ↔ deriv (V ω) x ∈ Icc (ld φ x) (rd φ x)
  rw [← convex_opt (hV ω).concaveOn (hd ω) hφ x]
  exact ⟨fun h => h ▸ hu ω, fun h =>
    ((hV ω).sub_convexOn hφ).eq_of_isMaxOn (hu ω) h (mem_univ _) (mem_univ _)⟩

/-- thm:gab_jump with these atoms, for a signal independent of the response. -/
theorem convex_deadband {δ : ℝ} (hV : ∀ ω, StrictConcaveOn ℝ univ (V ω)) (hd : ∀ ω, Differentiable ℝ (V ω))
    (hu : ∀ ω, IsMaxOn (fun y => V ω y - φ y) univ (u ω)) (S : Setup P φ u s δ)
    (hi : IndepFun u s P) (hs0 : ¬ s =ᵐ[P] 0) :
    halfWidth (charge P φ u s) = 1 / 2 * (∑' x : ℝ,
      P.real {ω | deriv (V ω) x ∈ Icc (ld φ x) (rd φ x)} * J φ x) * ∫ ω, |s ω| ∂P := by
  rw [S.indep_deadband hi hs0]
  simp only [convex_atom hV hd S.convex hu]

omit [IsProbabilityMeasure P] in
/-- Atomless flow need not stay atomless: `f` uniform on `[0,1]`, `V = quadV 1 f`, fee `|x|/2`. The
response has the atom `P(u = 0) = 1/2`. -/
theorem atomless_becomes_atom {f : Ω → ℝ} (hf : Measurable f)
    (hlaw : P.map f = volume.restrict (Icc 0 1)) :
    (∀ x, P {ω | f ω = x} = 0) ∧ P.real {ω | resp (quadV 1 (f ω)) (1 / 2) = 0} = 1 / 2 := by
  constructor
  · intro x
    have : P {ω | f ω = x} = P.map f {x} := (Measure.map_apply hf (measurableSet_singleton x)).symm
    rw [this, hlaw]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
  · have := atom_eq (μ := P) (quad_desk one_pos hf) (τ := 1 / 2) (by norm_num)
    rw [this]
    have h2 := FQ_eq (P := P) f one_pos (1 / 2)
    unfold FQ at h2
    rw [h2]
    have h3 : P.real {ω | |f ω| ≤ 1 / 2 / 1} = (P.map f).real (Icc (-(1 / 2)) (1 / 2)) := by
      rw [map_measureReal_apply hf measurableSet_Icc]; congr 1; ext ω; simp [abs_le]
    rw [h3, hlaw, measureReal_def, Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc]
    norm_num

end convex

/-! ## (iii) Flow that does not react -/

/-- Balanced strategies (signal, marginal profit) with unit profit at most `ḡ`, one of them at `ḡ`,
for other flow `u` that does not depend on the rate. -/
structure FixedClass (μ : Measure Ω) (u : Ω → ℝ) (gbar : ℝ) (K : Set ((Ω → ℝ) × ℝ)) : Prop where
  int : ∀ k ∈ K, Integrable k.1 μ
  balanced : ∀ k ∈ K, Balanced μ u k.1
  bounded : ∀ k ∈ K, k.2 ≤ gbar * ∫ ω, |k.1 ω| ∂μ
  ceiling : ∃ k ∈ K, 0 < ∫ ω, |k.1 ω| ∂μ ∧ k.2 = gbar * ∫ ω, |k.1 ω| ∂μ

/-- The rates that lock the class at the margin. -/
def lockRates (μ : Measure Ω) (u : Ω → ℝ) (K : Set ((Ω → ℝ) × ℝ)) : Set ℝ :=
  {τ | 0 ≤ τ ∧ ∀ k ∈ K, k.2 ≤ MFNettingAtom.rightDeriv (V77Jump.charge μ (fun x => τ * |x|) u k.1)}

omit [IsProbabilityMeasure P] in
lemma fixed_lock_iff {u : Ω → ℝ} (hu : Measurable u) {gbar τ : ℝ} {K : Set ((Ω → ℝ) × ℝ)}
    (hK : FixedClass P u gbar K) (hτ : 0 ≤ τ) : τ ∈ lockRates P u K ↔ gbar ≤ τ * P.real {ω | u ω = 0} := by
  have hd : ∀ k ∈ K, MFNettingAtom.rightDeriv (V77Jump.charge P (fun x => τ * |x|) u k.1) =
      τ * P.real {ω | u ω = 0} * ∫ ω, |k.1 ω| ∂P := fun k hk => by
    rw [net_right hτ hu.aemeasurable (hK.int k hk), (hK.balanced k hk).mean, (hK.balanced k hk).spread]; ring
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨k, hk, hp, he⟩ := hK.ceiling
    have := h k hk
    rw [hd k hk, he] at this
    exact le_of_mul_le_mul_right this hp
  · intro h
    refine ⟨hτ, fun k hk => ?_⟩
    rw [hd k hk]
    exact (hK.bounded k hk).trans (mul_le_mul_of_nonneg_right h (integral_nonneg fun _ => abs_nonneg _))

omit [IsProbabilityMeasure P] in
/-- **(iii), first and second sentences.** With `u₀ = f` at every rate the least locking rate is
`ḡ/P(f = 0)`; if `P(f = 0) = 0` no rate locks. -/
theorem fixed_least {u : Ω → ℝ} (hu : Measurable u) {gbar : ℝ} (hg : 0 < gbar) {K : Set ((Ω → ℝ) × ℝ)}
    (hK : FixedClass P u gbar K) :
    (0 < P.real {ω | u ω = 0} → IsLeast (lockRates P u K) (gbar / P.real {ω | u ω = 0})) ∧
    (P.real {ω | u ω = 0} = 0 → lockRates P u K = ∅) := by
  refine ⟨fun h => ⟨?_, fun τ hτ => ?_⟩, fun h => ?_⟩
  · rw [fixed_lock_iff hu hK (by positivity), div_mul_cancel₀ _ h.ne']
  · rw [div_le_iff₀ h]; exact (fixed_lock_iff hu hK hτ.1).1 hτ
  · ext τ
    simp only [mem_empty_iff_false, iff_false]
    intro hτ
    have := (fixed_lock_iff hu hK hτ.1).1 hτ
    rw [h, mul_zero] at this; linarith

/-! ## A local limit theorem at a shifted point -/

open V77LocalLimit V77Scaling

lemma integral_one {a : ℝ} (ha : 0 < a) : Integrable (fun t : ℝ => |t| * Real.exp (-a * t ^ 2)) ∧
    ∫ t : ℝ, |t| * Real.exp (-a * t ^ 2) = (∫ t : ℝ, |t| * Real.exp (-t ^ 2)) / a := by
  constructor
  · have h := (integrable_rpow_mul_exp_neg_mul_sq ha (s := 1) (by norm_num)).abs
    refine h.congr (Eventually.of_forall fun t => ?_)
    simp only [abs_mul, Real.abs_exp, Real.rpow_one]
  · have hs : 0 < √a := Real.sqrt_pos.2 ha
    have hsq : √a ^ 2 = a := Real.sq_sqrt ha.le
    have h := Measure.integral_comp_mul_left (fun t : ℝ => |t| * Real.exp (-t ^ 2)) (√a)
    have e : ∀ t : ℝ, |√a * t| * Real.exp (-(√a * t) ^ 2) = √a * (|t| * Real.exp (-a * t ^ 2)) := fun t => by
      rw [abs_mul, abs_of_pos hs, show -(√a * t) ^ 2 = -a * t ^ 2 by rw [mul_pow, hsq]; ring]; ring
    simp only [e, integral_const_mul, smul_eq_mul] at h
    rw [abs_of_pos (inv_pos.2 hs)] at h
    set I := ∫ t : ℝ, |t| * Real.exp (-a * t ^ 2)
    set A := ∫ t : ℝ, |t| * Real.exp (-t ^ 2)
    have h2 : A = √a * (√a * I) := by rw [h]; field_simp
    rw [eq_div_iff ha.ne', h2, ← mul_assoc, ← sq, hsq, mul_comm]

/-- Integer pod flows: independent, identically distributed, mean zero, finite third moment,
nondegenerate, maximal span `d`, in `a + dℤ`. -/
structure Lattice (P : Measure Ω) (X : ℕ → Ω → ℤ) (d : ℕ) (a : ℤ) (s2 : ℝ) : Prop where
  meas : ∀ m, Measurable (X m)
  indep : iIndepFun X P
  ident : ∀ m, IdentDistrib (X m) (X 0) P P
  third : Integrable (fun ω => |(X 0 ω : ℝ)| ^ 3) P
  mean : ∫ ω, (X 0 ω : ℝ) ∂P = 0
  var : ∫ ω, (X 0 ω : ℝ) ^ 2 ∂P = s2
  pos : 0 < s2
  span : MaxSpan P (X 0) d
  coset : ∀ᵐ ω ∂P, (d : ℤ) ∣ X 0 ω - a

variable {X : ℕ → Ω → ℤ} {d : ℕ} {a : ℤ} {s2 δ : ℝ}

omit [IsProbabilityMeasure P] in
/-- The pods' flows are `Y_m = δ X_m`; their variance is `δ² s2`. -/
lemma Lattice.pods (h : Lattice P X d a s2) (hδ : 0 < δ) :
    Pods P (fun m ω => δ * (X m ω : ℝ)) (δ ^ 2 * s2) := by
  have hc : Measurable fun k : ℤ => δ * (k : ℝ) := measurable_of_countable _
  refine ⟨fun m => hc.comp (h.meas m), h.indep.comp (fun _ k => δ * (k : ℝ)) fun _ => hc,
    fun m => (h.ident m).comp hc, ?_, ?_, ?_, by have := h.pos; positivity⟩
  · refine (h.third.const_mul (|δ| ^ 3)).congr (Eventually.of_forall fun ω => ?_)
    simp only [abs_mul, mul_pow]
  · rw [integral_const_mul, h.mean, mul_zero]
  · simp only [mul_pow]; rw [integral_const_mul, h.var]

/-- `S_M = Σ_{m<M} X_m`. -/
def SM (X : ℕ → Ω → ℤ) (M : ℕ) (ω : Ω) : ℤ := ∑ m ∈ Finset.range M, X m ω

omit [MeasurableSpace Ω] in
lemma flow_SM (X : ℕ → Ω → ℤ) (δ : ℝ) (M : ℕ) (ω : Ω) :
    flow (fun m ω => δ * (X m ω : ℝ)) M ω = δ * (SM X M ω : ℝ) := by
  unfold flow SM; rw [← Finset.mul_sum]; push_cast; rfl

omit [IsProbabilityMeasure P] in
lemma Lattice.sm_meas (h : Lattice P X d a s2) (M : ℕ) : Measurable (SM X M) :=
  Finset.measurable_sum _ fun m _ => h.meas m

omit [IsProbabilityMeasure P] in
lemma Lattice.sm_coset (h : Lattice P X d a s2) (M : ℕ) : ∀ᵐ ω ∂P, (d : ℤ) ∣ SM X M ω - M * a := by
  have hcong : ∀ᵐ ω ∂P, ∀ i, (d : ℤ) ∣ X i ω - a := by
    rw [ae_all_iff]; intro i
    have hset : MeasurableSet {k : ℤ | (d : ℤ) ∣ k - a} := trivial
    exact (h.ident i).symm.ae_mem_snd hset h.coset
  filter_upwards [hcong] with ω hω
  have : SM X M ω - M * a = ∑ i ∈ Finset.range M, (X i ω - a) := by
    rw [Finset.sum_sub_distrib]; simp [SM]
  rw [this]; exact Finset.dvd_sum fun i _ => hω i

omit [IsProbabilityMeasure P] in
lemma Lattice.zero_off (h : Lattice P X d a s2) (M : ℕ) {k : ℤ} (hk : ¬ (d : ℤ) ∣ k - M * a) :
    P.real {ω | SM X M ω = k} = 0 := by
  rw [measureReal_def, show P {ω | SM X M ω = k} = 0 from ?_, ENNReal.toReal_zero]
  refine measure_mono_null (fun ω (hω : SM X M ω = k) => ?_) (ae_iff.1 (h.sm_coset M))
  show ¬ (d : ℤ) ∣ SM X M ω - M * a
  rwa [hω]

/-- `P(S_M = k) = d/√(2πM s2) + O((1 + |k|)/M)` for `k ∈ Ma + dℤ`. -/
theorem Lattice.llt (h : Lattice P X d a s2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∀ k : ℤ,
    (d : ℤ) ∣ k - M * a → |P.real {ω | SM X M ω = k} - d / √(2 * π * M * s2)| ≤ C * (1 + |(k : ℝ)|) / M := by
  have hs := h.pos
  have hd := h.span.1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set β := ∫ ω, |(X 0 ω : ℝ)| ^ 3 ∂P
  have hβ : 0 ≤ β := integral_nonneg fun _ => by positivity
  obtain ⟨r, hr, hgap⟩ := cf_gap (h.meas 0) h.span (rad_pos hs hs.le hβ)
  -- decay on the dual cell
  set r' := max r (1 / 2)
  have hr1 : r' < 1 := max_lt hr (by norm_num)
  have hr0 : 0 < r' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hlog : 0 < -Real.log r' := by linarith [Real.log_neg hr0 hr1]
  set c := min (s2 / 4) (-Real.log r' / π ^ 2)
  have hc : 0 < c := by simp only [c]; positivity
  have hdec : ∀ t, |t| ≤ π / d → ‖cf P (X 0) t‖ ≤ Real.exp (-c * t ^ 2) := by
    intro t ht
    rcases le_total (rad s2 s2 β) |t| with hh | hh
    · have htp : |t| ≤ π := ht.trans (div_le_self Real.pi_pos.le (by exact_mod_cast hd))
      have h2 : t ^ 2 ≤ π ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) htp 2
      calc _ ≤ r' := (hgap t hh ht).trans (le_max_left _ _)
        _ = Real.exp (Real.log r') := (Real.exp_log hr0).symm
        _ ≤ _ := by
          apply Real.exp_le_exp.2
          have h5 : c * π ^ 2 ≤ -Real.log r' := by
            calc _ ≤ -Real.log r' / π ^ 2 * π ^ 2 := by gcongr; exact min_le_right _ _
              _ = _ := by field_simp
          nlinarith
    · have a1 : |t| ≤ 1 := hh.trans (min_le_left _ _)
      have a2 : |t| ≤ 1 / (s2 + 1) := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
      have a3 : |t| ≤ s2 / (16 * β + 1) := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at a2 a3
      have := V77LocalLimit.cf_near (h.meas 0) h.third h.mean hs h.var.ge h.var.le le_rfl (t := t)
        (by nlinarith [abs_nonneg t]) a1 (by nlinarith [abs_nonneg t])
      refine this.trans (Real.exp_le_exp.2 ?_)
      have : c ≤ s2 / 4 := min_le_left _ _
      nlinarith [sq_nonneg t]
  have hcσ : c ≤ s2 / 2 := by
    have : c ≤ s2 / 4 := min_le_left _ _
    linarith
  have hgauss := V77LocalLimit.cf_gauss (h.meas 0) h.third h.mean h.var.le le_rfl
  rw [h.var] at hgauss
  set C0 := ((4 * β + s2 * √s2) * Real.exp (c * π ^ 2) + (d / π) ^ 3) * A3 / c ^ 2
  have hC0 : 0 ≤ C0 := by have := A3_nonneg; positivity
  set A1 := ∫ t : ℝ, |t| * Real.exp (-t ^ 2)
  have hA1 : 0 ≤ A1 := integral_nonneg fun _ => by positivity
  refine ⟨d / (2 * π) * (C0 + A1 / c), by positivity, fun M hM k hk => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hcM : 0 < c * M := by positivity
  have hcore := core (cf_continuous (h.meas 0)) hs (by positivity) hc hcσ hd hgauss hdec M hM
  have hS : Measurable fun ω => SM X M ω - k := (h.sm_meas M).sub_const k
  have hdiv : ∀ᵐ ω ∂P, (d : ℤ) ∣ SM X M ω - k := by
    filter_upwards [h.sm_coset M] with ω hω
    have := dvd_sub hω hk; rwa [sub_sub_sub_cancel_right] at this
  have hinv := inversion hS hd hdiv
  have hcf : ∀ t : ℝ, cf P (fun ω => SM X M ω - k) t = Complex.exp (((-(t * k) : ℝ) : ℂ) * Complex.I) * cf P (X 0) t ^ M := fun t => by
    have h1 := cf_sum h.meas h.indep 0 h.ident (Finset.range M) t
    rw [Finset.card_range] at h1
    rw [← h1]; unfold cf
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [← Complex.exp_add, SM]; congr 1; push_cast; ring
  have hπd : 0 < π / (d : ℝ) := by positivity
  have hle : -(π / (d : ℝ)) ≤ π / d := by linarith
  obtain ⟨hi1, he1⟩ := integral_one hcM
  have hshift : ‖(∫ t in (-(π / d))..(π / d), cf P (fun ω => SM X M ω - k) t) -
      ∫ t in (-(π / d))..(π / d), cf P (X 0) t ^ M‖ ≤ |(k : ℝ)| * (A1 / (c * M)) := by
    have hc1 : Continuous fun t => cf P (fun ω => SM X M ω - k) t := cf_continuous hS
    have hc2 : Continuous fun t => cf P (X 0) t ^ M := (cf_continuous (h.meas 0)).pow M
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le hle (g := fun t => |(k : ℝ)| * (|t| * Real.exp (-(c * M) * t ^ 2)))
      (Eventually.of_forall fun t ht => ?_) (hi1.const_mul _).intervalIntegrable).trans ?_
    · have habs : |t| ≤ π / d := abs_le.2 ⟨ht.1.le, ht.2⟩
      rw [hcf, ← sub_one_mul, norm_mul, norm_pow]
      have e1 : ‖Complex.exp (((-(t * k) : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |t| * |(k : ℝ)| := by
        have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(t * k))
        rw [mul_comm Complex.I] at this
        refine this.trans (le_of_eq ?_)
        rw [Real.norm_eq_abs, abs_neg, abs_mul]
      have e2 : ‖cf P (X 0) t‖ ^ M ≤ Real.exp (-(c * M) * t ^ 2) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (hdec t habs) M).trans (le_of_eq ?_)
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc _ ≤ |t| * |(k : ℝ)| * Real.exp (-(c * M) * t ^ 2) := by gcongr
        _ = _ := by ring
    · rw [intervalIntegral.integral_const_mul, ← he1, intervalIntegral.integral_of_le hle]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hi1 (Eventually.of_forall fun t => by positivity)) (abs_nonneg _)
  have htot := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hshift hcore)
  rw [hinv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htot
  have hset : {ω | SM X M ω - k = 0} = {ω | SM X M ω = k} := by ext ω; exact sub_eq_zero
  rw [hset] at htot
  have hmain : (d : ℝ) / √(2 * π * M * s2) = d / (2 * π) * √(2 * π / (M * s2)) := by
    have e : 2 * π / (M * s2) = (2 * π) ^ 2 / (2 * π * M * s2) := by field_simp
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
  have e2 : P.real {ω | SM X M ω = k} - d / √(2 * π * M * s2) =
      d / (2 * π) * (2 * π / d * P.real {ω | SM X M ω = k} - √(2 * π / (M * s2))) := by
    rw [hmain]; field_simp
  rw [e2, abs_mul, abs_of_pos (by positivity)]
  have hk0 := abs_nonneg (k : ℝ)
  calc _ ≤ d / (2 * π) * (|(k : ℝ)| * (A1 / (c * M)) + C0 / M) := by gcongr
    _ = d / (2 * π) * (|(k : ℝ)| * (A1 / c) + C0) / M := by field_simp
    _ ≤ d / (2 * π) * (C0 + A1 / c) * (1 + |(k : ℝ)|) / M := by
      have : |(k : ℝ)| * (A1 / c) + C0 ≤ (C0 + A1 / c) * (1 + |(k : ℝ)|) := by
        have h1 : 0 ≤ A1 / c := by positivity
        nlinarith [mul_nonneg hC0 hk0]
      rw [mul_assoc (d / (2 * π))]; gcongr

/-- Size of the atom in units of `1/√M`: `B = dδ/√(2πv)`, `v = δ² s2`. -/
lemma B_eq (hδ : 0 < δ) (hs : 0 < s2) {M : ℕ} (hM : 1 ≤ M) (d : ℕ) :
    (d : ℝ) / √(2 * π * M * s2) = d * δ / √(2 * π * (δ ^ 2 * s2) * M) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [show 2 * π * (δ ^ 2 * s2) * M = δ ^ 2 * (2 * π * M * s2) by ring, Real.sqrt_mul (by positivity : 0 ≤ δ ^ 2) (2 * π * M * s2),
    Real.sqrt_sq hδ.le]
  field_simp

/-- `P(f_M = δk)`, relative form. -/
theorem Lattice.point (h : Lattice P X d a s2) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∀ k : ℤ,
    (d : ℤ) ∣ k - M * a → |P.real {ω | SM X M ω = k} / (d * δ / √(2 * π * (δ ^ 2 * s2) * M)) - 1| ≤
      C * (1 + |(k : ℝ)|) / √M := by
  obtain ⟨C, hC, hl⟩ := h.llt
  have hs := h.pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast h.span.1
  refine ⟨C * (√(2 * π * s2) / d), by positivity, fun M hM k hk => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have := hl M hM k hk
  rw [← B_eq hδ hs hM d]
  have hB : 0 < (d : ℝ) / √(2 * π * M * s2) := by positivity
  have e : P.real {ω | SM X M ω = k} / (d / √(2 * π * M * s2)) - 1 =
      (P.real {ω | SM X M ω = k} - d / √(2 * π * M * s2)) / (d / √(2 * π * M * s2)) := by field_simp
  rw [e, abs_div, abs_of_pos hB, div_le_iff₀ hB]
  refine this.trans (le_of_eq ?_)
  have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM0
  rw [show 2 * π * M * s2 = 2 * π * s2 * M by ring, Real.sqrt_mul (by positivity : 0 ≤ 2 * π * s2) (M : ℝ)]
  have h2 : 0 < √(2 * π * s2) := by positivity
  nth_rewrite 1 [← Real.mul_self_sqrt hM0.le]
  field_simp

/-- The lattice unit's flow. -/
noncomputable def lflow (δ : ℝ) (X : ℕ → Ω → ℤ) (M : ℕ) : Ω → ℝ := flow (fun m ω => δ * (X m ω : ℝ)) M

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma lflow_eq (hδ : 0 < δ) (M : ℕ) (k : ℤ) : {ω | lflow δ X M ω = δ * k} = {ω | SM X M ω = k} := by
  ext ω
  show lflow δ X M ω = δ * k ↔ SM X M ω = k
  unfold lflow
  rw [flow_SM, mul_right_inj' hδ.ne']; norm_cast

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma lflow_zero (hδ : 0 < δ) (M : ℕ) : {ω | lflow δ X M ω = 0} = {ω | SM X M ω = 0} := by
  rw [← lflow_eq hδ M 0]; simp

/-- **(iii), the least rate for flow that does not react.** `(ḡ/P(f_M = 0))² = ḡ² 2πvM/(dδ)² (1 + O(M^{-1/2}))`
along the `M` for which `0` is attainable, `v = δ² s2` the variance of `Y_1 = δ X_1`. -/
theorem fixed_rate_sq (h : Lattice P X d a s2) (hδ : 0 < δ) (hg : 0 < gbar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop, 0 < P.real {ω | lflow δ X M ω = 0} →
      |(gbar / P.real {ω | lflow δ X M ω = 0}) ^ 2 / (gbar ^ 2 * (2 * π * (δ ^ 2 * s2) * M) / (d * δ) ^ 2) - 1| ≤
        C / √M := by
  obtain ⟨C, hC, hp⟩ := h.point hδ
  have hs := h.pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast h.span.1
  have hsq : Tendsto (fun M : ℕ => C * (1 + |((0 : ℤ) : ℝ)|) / √M) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  refine ⟨10 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hsq.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with M hM hsm hpos
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [lflow_zero hδ] at hpos ⊢
  have hadm : (d : ℤ) ∣ 0 - M * a := by
    by_contra hn; rw [h.zero_off M hn] at hpos; exact lt_irrefl _ hpos
  have h1 := hp M hM 0 hadm
  set p := P.real {ω | SM X M ω = 0}
  set W := 2 * π * (δ ^ 2 * s2) * M with hW
  have hW0 : 0 < W := by positivity
  set e := p / (d * δ / √W) - 1 with he
  have hpe : p = d * δ / √W * (1 + e) := by rw [he]; field_simp; ring
  have h2 : |e| ≤ 1 / 2 := h1.trans hsm.le
  have h1' : |e| ≤ C / √M := by simpa using h1
  have h3 := abs_le.1 h2
  have h4 : 0 < 1 + e := by linarith
  have e1 : (gbar / p) ^ 2 / (gbar ^ 2 * W / (d * δ) ^ 2) - 1 = -(e * (2 + e)) / (1 + e) ^ 2 := by
    rw [hpe]
    have : √W ^ 2 = W := Real.sq_sqrt hW0.le
    have hw : √W ≠ 0 := (Real.sqrt_pos.2 hW0).ne'
    have : (gbar / (d * δ / √W * (1 + e))) ^ 2 = gbar ^ 2 * W / (d * δ) ^ 2 / (1 + e) ^ 2 := by
      nth_rewrite 2 [← this]; field_simp
    rw [this]; field_simp; ring
  rw [e1, abs_div, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 2 + e), abs_of_pos (by positivity : 0 < (1 + e) ^ 2),
    div_le_iff₀ (by positivity)]
  have h5 : 1 / 4 ≤ (1 + e) ^ 2 := by nlinarith
  have h6 := abs_nonneg e
  calc |e| * (2 + e) ≤ |e| * (5 / 2) := by gcongr; linarith
    _ = 10 * |e| * (1 / 4) := by ring
    _ ≤ 10 * (C / √M) * (1 + e) ^ 2 := by gcongr
    _ = _ := by ring

/-- `a_M`: the nonzero attainable sizes of `f_M`. -/
def sizes (P : Measure Ω) (f : Ω → ℝ) : Set ℝ := {x | 0 < x ∧ 0 < P.real {ω | |f ω| = x}}

omit [IsProbabilityMeasure P] in
lemma sizes_int (hδ : 0 < δ) (M : ℕ) {x : ℝ} (hx : x ∈ sizes P (lflow δ X M)) : ∃ n : ℕ, 0 < n ∧ x = δ * n := by
  obtain ⟨h0, h1⟩ := hx
  have hne : {ω | |lflow δ X M ω| = x}.Nonempty := by
    by_contra hn; rw [not_nonempty_iff_eq_empty.1 hn] at h1; simp at h1
  obtain ⟨ω, hω⟩ := hne
  have hω' : |lflow δ X M ω| = x := hω
  unfold lflow at hω'
  rw [flow_SM, abs_mul, abs_of_pos hδ] at hω'
  refine ⟨(SM X M ω).natAbs, ?_, by rw [← hω', Nat.cast_natAbs]; push_cast; rfl⟩
  rw [Nat.pos_iff_ne_zero]; intro h
  have : |((SM X M ω : ℤ) : ℝ)| = 0 := by rw [Int.natAbs_eq_zero.1 h]; simp
  rw [this, mul_zero] at hω'; linarith

/-- **(iii), reacting flow.** With `a_M` the least nonzero attainable size of `f_M`, the exogenous value
`ḡ/P(f_M = 0)` is the least locking rate of reacting flow iff `ḡ/P(f_M = 0) ≤ b a_M`. -/
theorem reacting_iff (h : Lattice P X d a s2) (hδ : 0 < δ) (hg : 0 < gbar) {b : ℝ} (hb : 0 < b) (M : ℕ)
    (h0 : 0 < P.real {ω | lflow δ X M ω = 0}) {aM : ℝ} (ha : IsLeast (sizes P (lflow δ X M)) aM) :
    tauM P (fun m ω => δ * (X m ω : ℝ)) gbar b M = gbar / P.real {ω | lflow δ X M ω = 0} ↔
      gbar / P.real {ω | lflow δ X M ω = 0} ≤ b * aM := by
  refine (quad_exogenous hb ((h.pods hδ).flow_meas M) hg h0 ha.1.1 ?_ ha.1.2).2
  -- no mass strictly between
  have hsub : {ω | 0 < |lflow δ X M ω| ∧ |lflow δ X M ω| < aM} ⊆
      ⋃ n : ℕ, {ω | |lflow δ X M ω| = δ * n ∧ 0 < δ * n ∧ δ * n < aM} := by
    rintro ω ⟨h1, h2⟩
    refine mem_iUnion.2 ⟨(SM X M ω).natAbs, ?_⟩
    have e : |lflow δ X M ω| = δ * ((SM X M ω).natAbs : ℕ) := by
      unfold lflow; rw [flow_SM, abs_mul, abs_of_pos hδ, Nat.cast_natAbs]; push_cast; rfl
    exact ⟨e, e ▸ h1, e ▸ h2⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  by_cases hn : 0 < δ * n ∧ δ * n < aM
  · have : P.real {ω | |lflow δ X M ω| = δ * n} = 0 := by
      by_contra hc
      exact absurd (ha.2 ⟨hn.1, lt_of_le_of_ne measureReal_nonneg (Ne.symm hc)⟩) (not_le.2 hn.2)
    refine measure_mono_null (fun ω hω => hω.1) ((measureReal_eq_zero_iff).1 this)
  · rw [show {ω | |lflow δ X M ω| = δ * n ∧ 0 < δ * n ∧ δ * n < aM} = ∅ from by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact fun hh => hn hh.2]
    simp

/-- **(iii), last sentence.** For all large `M` for which `0` is attainable, `a_M = dδ`, and for bounded
friction coefficients the exogenous value is not the least locking rate of reacting flow. -/
theorem reacting_fails (h : Lattice P X d a s2) (hδ : 0 < δ) (hg : 0 < gbar) {b : ℕ → ℝ} (hb : ∀ M, 0 < b M)
    {B : ℝ} (hB : ∀ M, b M ≤ B) : ∀ᶠ M : ℕ in atTop, 0 < P.real {ω | lflow δ X M ω = 0} →
      IsLeast (sizes P (lflow δ X M)) (d * δ) ∧
      ¬ gbar / P.real {ω | lflow δ X M ω = 0} ≤ b M * (d * δ) ∧
      tauM P (fun m ω => δ * (X m ω : ℝ)) gbar (b M) M ≠ gbar / P.real {ω | lflow δ X M ω = 0} := by
  obtain ⟨C, hC, hp⟩ := h.point hδ
  have hs := h.pos
  have hd := h.span.1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsq := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have t1 : Tendsto (fun M : ℕ => C * (1 + d) / √M) atTop (𝓝 0) := hsq.const_div_atTop _
  have hB0 : 0 < B := (hb 0).trans_le (hB 0)
  set W := √(2 * π * (δ ^ 2 * s2)) with hW
  have hW0 : 0 < W := by positivity
  filter_upwards [eventually_ge_atTop 1, t1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hsq.eventually_gt_atTop (2 * (d * δ) / W * (B * (d * δ)) / gbar)] with M hM hsm hbig hpos
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM0
  have hadm : (d : ℤ) ∣ 0 - M * a := by
    by_contra hn; rw [lflow_zero hδ, h.zero_off M hn] at hpos; exact lt_irrefl _ hpos
  have eB : (d : ℝ) * δ / √(2 * π * (δ ^ 2 * s2) * M) = d * δ / (W * √M) := by
    rw [hW, ← Real.sqrt_mul (by positivity)]
  have hleast : IsLeast (sizes P (lflow δ X M)) (d * δ) := by
    constructor
    · refine ⟨by positivity, ?_⟩
      have hadm' : (d : ℤ) ∣ (d : ℤ) - M * a := by
        have := dvd_add (dvd_refl (d : ℤ)) hadm
        rwa [zero_sub, ← sub_eq_add_neg] at this
      have h1 := hp M hM d hadm'
      have h2 : C * (1 + |((d : ℤ) : ℝ)|) / √M < 1 / 2 := by
        rw [show |((d : ℤ) : ℝ)| = d by simp]; exact hsm
      have h3 : 0 < P.real {ω | SM X M ω = d} := by
        by_contra hn
        have : P.real {ω | SM X M ω = d} = 0 := le_antisymm (not_lt.1 hn) measureReal_nonneg
        rw [this, zero_div, zero_sub, abs_neg, abs_one] at h1; linarith
      refine h3.trans_le (measureReal_mono ?_)
      rw [← lflow_eq hδ M d]
      intro ω (hω : lflow δ X M ω = δ * ((d : ℤ) : ℝ))
      show |lflow δ X M ω| = d * δ
      rw [hω]; push_cast; rw [abs_of_pos (by positivity)]; ring
    · intro x hx
      obtain ⟨n, hn, rfl⟩ := sizes_int hδ M hx
      -- `n` or `-n` is attainable, so `d ∣ n`
      have hdn : d ∣ n := by
        by_contra hnd
        have key : ∀ k : ℤ, k.natAbs = n → P.real {ω | SM X M ω = k} = 0 := fun k hk =>
          h.zero_off M fun hdv => hnd (by
            have := dvd_sub hdv hadm
            rw [sub_sub_sub_cancel_right, sub_zero] at this
            rw [← hk]; exact Int.natCast_dvd.1 this)
        have hle : P.real {ω | |lflow δ X M ω| = δ * n} ≤ P.real {ω | SM X M ω = n} + P.real {ω | SM X M ω = -n} := by
          refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
          intro ω (hω : |lflow δ X M ω| = δ * n)
          unfold lflow at hω
          rw [flow_SM, abs_mul, abs_of_pos hδ, mul_right_inj' hδ.ne'] at hω
          rcases (abs_eq (Nat.cast_nonneg n)).1 hω with h1 | h1
          · left; show SM X M ω = n; exact_mod_cast h1
          · right; show SM X M ω = -n; exact_mod_cast h1
        rw [key n (by simp), key (-n) (by simp), add_zero] at hle
        exact absurd hx.2 (not_lt.2 hle)
      have : (d : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd hn hdn
      nlinarith
  have hfail : ¬ gbar / P.real {ω | lflow δ X M ω = 0} ≤ b M * (d * δ) := by
    intro hc
    have h1 := hp M hM 0 hadm
    rw [← lflow_zero hδ, eB] at h1
    have h2 : C * (1 + |((0 : ℤ) : ℝ)|) / √M ≤ 1 := by
      refine le_trans ?_ (hsm.le.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
      gcongr; simp
    have h3 := (abs_le.1 (h1.trans h2)).2
    set p := P.real {ω | lflow δ X M ω = 0}
    have h4 : p ≤ 2 * (d * δ / (W * √M)) := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)] at h3; linarith
    rw [div_le_iff₀ hpos] at hc
    have h5 : gbar ≤ B * (d * δ) * (2 * (d * δ / (W * √M))) := hc.trans (by
      have := hB M; have := (hb M).le; gcongr)
    have hbig' : 2 * (d * δ) / W * (B * (d * δ)) / gbar < √(M : ℝ) := hbig
    rw [div_lt_iff₀ hg] at hbig'
    have : B * (d * δ) * (2 * (d * δ / (W * √M))) = 2 * (d * δ) / W * (B * (d * δ)) / √M := by field_simp
    rw [this, le_div_iff₀ hsM] at h5
    linarith
  exact ⟨hleast, hfail, fun he => hfail ((reacting_iff h hδ hg (hb M) M hpos hleast).1 he)⟩

/-! ## (iv) The atom at a fixed rate -/

/-- Attainable values of `f` in `[-x, x]`; `n_M` is their number. -/
def attain (P : Measure Ω) (f : Ω → ℝ) (x : ℝ) : Set ℝ := {z | |z| ≤ x ∧ 0 < P.real {ω | f ω = z}}

/-- **thm:gab_rate (iv).** `p(τ) = n_M dδ/√(2πvM) (1 + O(M^{-1/2}))`, `n_M` the number of attainable values
of `f_M` in `[-τ/b, τ/b]`; `n_M` is bounded, and `p(τ) = 0` if `n_M = 0`. -/
theorem fixed_atom (h : Lattice P X d a s2) (hδ : 0 < δ) {b τ : ℝ} (hb : 0 < b) (hτ : 0 ≤ τ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → (attain P (lflow δ X M) (τ / b)).ncard ≤ N ∧
      ∃ ε : ℝ, |ε| ≤ C / √M ∧ P.real {ω | resp (quadV b (lflow δ X M ω)) τ = 0} =
        (attain P (lflow δ X M) (τ / b)).ncard * (d * δ / √(2 * π * (δ ^ 2 * s2) * M)) * (1 + ε) := by
  classical
  obtain ⟨C, hC, hp⟩ := h.point hδ
  have hs := h.pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast h.span.1
  set L := ⌊τ / b / δ⌋ with hL
  have hL0 : 0 ≤ L := Int.floor_nonneg.2 (by positivity)
  have hwin : ∀ k : ℤ, |δ * (k : ℝ)| ≤ τ / b ↔ k ∈ Finset.Icc (-L) L := fun k => by
    rw [abs_mul, abs_of_pos hδ, Finset.mem_Icc, ← abs_le, hL, Int.le_floor, le_div_iff₀ hδ, mul_comm]
    push_cast; rfl
  refine ⟨C * (1 + L), (Finset.Icc (-L) L).card, by have : (0:ℝ) ≤ L := by exact_mod_cast hL0
                                                    positivity, fun M hM => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set T := (Finset.Icc (-L) L).filter fun k => 0 < P.real {ω | SM X M ω = k} with hT
  have hatt : attain P (lflow δ X M) (τ / b) = (fun k : ℤ => δ * (k : ℝ)) '' (T : Set ℤ) := by
    ext z; constructor
    · rintro ⟨h1, h2⟩
      have hne : {ω | lflow δ X M ω = z}.Nonempty := by
        by_contra hn; rw [not_nonempty_iff_eq_empty.1 hn] at h2; simp at h2
      obtain ⟨ω, hω⟩ := hne
      have hz : z = δ * (SM X M ω : ℝ) := by
        have : lflow δ X M ω = z := hω
        rw [← this]; unfold lflow; rw [flow_SM]
      refine ⟨SM X M ω, ?_, hz.symm⟩
      rw [Finset.mem_coe, hT, Finset.mem_filter]
      rw [hz] at h1 h2
      exact ⟨(hwin _).1 h1, by rwa [lflow_eq hδ] at h2⟩
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_coe, hT, Finset.mem_filter] at hk
      exact ⟨(hwin k).2 hk.1, by show 0 < P.real {ω | lflow δ X M ω = δ * k}; rw [lflow_eq hδ]; exact hk.2⟩
  have hcard : (attain P (lflow δ X M) (τ / b)).ncard = T.card := by
    rw [hatt, Set.ncard_image_of_injective _ (fun x y hxy => by
      have : (x : ℝ) = y := mul_left_cancel₀ hδ.ne' hxy
      exact_mod_cast this), Set.ncard_coe_finset]
  rw [hcard]
  refine ⟨Finset.card_filter_le _ _, ?_⟩
  set A := d * δ / √(2 * π * (δ ^ 2 * s2) * M) with hA
  have hA0 : 0 < A := by positivity
  -- the atom as a finite sum
  have hsum : P.real {ω | resp (quadV b (lflow δ X M ω)) τ = 0} = ∑ k ∈ T, P.real {ω | SM X M ω = k} := by
    have hQ : Desk (fun ω => quadV b (lflow δ X M ω)) (lflow δ X M) :=
      quad_desk hb ((h.pods hδ).flow_meas M)
    rw [atom_eq hQ hτ]
    have := FQ_eq (P := P) (lflow δ X M) hb τ
    unfold FQ at this
    refine this.trans ?_
    have e : {ω | |lflow δ X M ω| ≤ τ / b} = ⋃ k ∈ Finset.Icc (-L) L, {ω | SM X M ω = k} := by
      ext ω
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop, exists_eq_right']
      rw [← hwin]; unfold lflow; rw [flow_SM]
    rw [e, measureReal_biUnion_finset (f := fun k : ℤ => {ω | SM X M ω = k}) (fun i _ j _ hij => disjoint_left.2 fun ω (h1 : _ = i) (h2 : _ = j) => hij (h1.symm.trans h2))
      fun k _ => h.sm_meas M (measurableSet_singleton k)]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hk' => ?_).symm
    rw [Finset.mem_filter, not_and] at hk'
    exact le_antisymm (not_lt.1 (hk' hk)) measureReal_nonneg
  rw [hsum]
  rcases Nat.eq_zero_or_pos T.card with h0 | h0
  · refine ⟨0, by rw [abs_zero]; have : (0:ℝ) ≤ L := by exact_mod_cast hL0
                  positivity, ?_⟩
    rw [Finset.card_eq_zero.1 h0]; simp
  · have hn : (0 : ℝ) < T.card := by exact_mod_cast h0
    refine ⟨(∑ k ∈ T, (P.real {ω | SM X M ω = k} / A - 1)) / T.card, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ k ∈ T, |P.real {ω | SM X M ω = k} / A - 1| ≤ C * (1 + L) / √M := fun k hk => by
        rw [hT, Finset.mem_filter] at hk
        have hadm : (d : ℤ) ∣ k - M * a := by
          by_contra hn'; rw [h.zero_off M hn'] at hk; exact lt_irrefl _ hk.2
        refine (hp M hM k hadm).trans ?_
        have : |(k : ℝ)| ≤ L := by
          have := Finset.mem_Icc.1 hk.1
          exact abs_le.2 ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
        gcongr
      refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
      rw [nsmul_eq_mul, mul_comm]
    · rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      field_simp; ring

end V77Rate

#print axioms V77Rate.rate_core
#print axioms V77Rate.rate_unit
#print axioms V77Rate.rate_general
#print axioms V77Rate.rate_sqrt
#print axioms V77Rate.tauN_limit
#print axioms V77Rate.root_unique
#print axioms V77Rate.rate_bounded
#print axioms V77Rate.rate_small
#print axioms V77Rate.rate_own
#print axioms V77Rate.least_friction
#print axioms V77Rate.netted_unit
#print axioms V77Rate.nonquad
#print axioms V77Rate.convex_opt
#print axioms V77Rate.convex_atom
#print axioms V77Rate.convex_deadband
#print axioms V77Rate.atomless_becomes_atom
#print axioms V77Rate.fixed_least
#print axioms V77Rate.Lattice.llt
#print axioms V77Rate.Lattice.point
#print axioms V77Rate.fixed_rate_sq
#print axioms V77Rate.reacting_iff
#print axioms V77Rate.reacting_fails
#print axioms V77Rate.fixed_atom
