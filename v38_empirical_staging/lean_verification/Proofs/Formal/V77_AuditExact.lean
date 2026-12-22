import Proofs.Formal.V77_BangBang
import Proofs.Formal.V77_JumpFormula

/-!
# prop:audit_exact: audit rate, netting and distortion beyond quadratic loss

Setting of `V77_BangBang`: proportional fee `τ`, assessment `m > 1` times the evaded fee, audit rate
`q`, `p = P(u₀ = 0)`.  `ell p x = p + (1-p) x`, `x = min (q m) 1`.  The firm may net any share `a` of
a twin (`shareFee`) and takes the cheapest option (`cheapFee`, an infimum over `a`).
`D` is any loss that is nondecreasing on `[0,∞)`.

* (i) `cheap_deriv`, `lock_iff`, `least_distortion`, `ratio_mono_of_convex`, `lock_ineq`,
  `quad_lock_iff`, `quad_implies`, `quad_implies_strict`; `conservation_equiv` (the equivalence over
  all audit rates in cor:conservation_law).
* (ii) `corners`, `corner_compare`, `window_iff`.
* (iii) `demand_tail`, `ratio_tendsto_zero`, `unaudited_little_o`, `loss_le_total`,
  `audit_never_better`.
* (iv) `stair` (the convex fee with slope `(2j+1)ḡ` on `(j,j+1)`), `stair_convex`, `stair_rd`,
  `stair_ld`, `stair_jump`, `stair_small`, `stair_marginal`, `stair_charge_ge`, `stair_alone`, `orth_of_condExp`,
  `stair_sign_twin`, `stair_large`.

Differences from print.
* (ii), window: the printed hypotheses `D ∈ C¹` and `D'(ḡ) > 0` are not needed; `D` convex on
  `[0,∞)` and differentiable at `ḡ` and `ḡ/p` is enough.
* (iii): `-dX` is a measure `ν` with `ν (a,b] = X a - X b`.
* (iv): the marginal charge `ḡ E|s|` needs `E s² < ∞`, because the fee grows like `ḡ x²`; print does
  not say so.  Without it the charge is `+∞` or still at least `ḡ E|s| w` (`stair_charge_ge`), so
  the lock itself survives.  `E[s | u₀] = 0` is used only through `E[u₀ s] = 0`.  `u₀` symmetric is not
  needed for the negative marginal fee of `-sgn(u₀)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set MFNettingAtom V77BangBang

namespace V77Audit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u0 : Ω → ℝ}

/-- `ℓ(x) = p + (1-p) x`. -/
def ell (p x : ℝ) : ℝ := p + (1 - p) * x

lemma ell_pos {p x : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hx : 0 ≤ x) : 0 < ell p x := by
  unfold ell; nlinarith [mul_nonneg (sub_nonneg.2 hp1) hx]

lemma ell_le_one {p x : ℝ} (hp1 : p ≤ 1) (hx : x ≤ 1) : ell p x ≤ 1 := by
  unfold ell; nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hx)]

/-! ## (i) The cheapest way to bill a twin -/

/-- Expected charge of exposure `w` when the share `a` is netted and the rest is billed alone; the
netted part is assessed `m` times the evaded fee with probability `q`. -/
noncomputable def shareFee (μ : Measure Ω) (u0 : Ω → ℝ) (τ m q : ℝ) (s : Ω → ℝ) (a w : ℝ) : ℝ :=
  grossFee μ τ s ((1 - a) * w) + (netFee μ u0 τ s (a * w) +
    q * m * (grossFee μ τ s (a * w) - netFee μ u0 τ s (a * w)))

/-- The cheapest option. -/
noncomputable def cheapFee (μ : Measure Ω) (u0 : Ω → ℝ) (τ m q : ℝ) (s : Ω → ℝ) (w : ℝ) : ℝ :=
  ⨅ a : Icc (0 : ℝ) 1, shareFee μ u0 τ m q s a w

lemma grossFee_eq (s : Ω → ℝ) (τ : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    grossFee μ τ s w = w * (τ * ∫ ω, |s ω| ∂μ) := by
  unfold grossFee
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1; funext ω; rw [abs_mul, abs_of_nonneg hw]; ring

section fee
variable [IsProbabilityMeasure μ] {τ m q : ℝ}

lemma netFee_ge (hm : Measurable u0) (hu0 : Integrable u0 μ) (k : Twin μ) (hk : k.Balanced u0)
    (hτ : 0 ≤ τ) {w : ℝ} (hw : 0 ≤ w) :
    w * (pAtom μ u0 * (τ * ∫ ω, |k.s ω| ∂μ)) ≤ netFee μ u0 τ k.s w := by
  have h := netCost_lower hm hu0 k.integrable_s w
  rw [center_eq, hk.balanced, atomTerm, hk.spread, abs_of_nonneg hw] at h
  rw [netFee_eq hu0 k.integrable_s]
  nlinarith [mul_le_mul_of_nonneg_left h hτ]

lemma shareFee_ge (hm : Measurable u0) (hu0 : Integrable u0 μ) (k : Twin μ) (hk : k.Balanced u0)
    (hp1 : pAtom μ u0 ≤ 1) (hτ : 0 ≤ τ) (hqm : 0 ≤ q * m) {a w : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hw : 0 ≤ w) :
    w * (ell (pAtom μ u0) (min (q * m) 1) * (τ * ∫ ω, |k.s ω| ∂μ)) ≤
      shareFee μ u0 τ m q k.s a w := by
  have haw := mul_nonneg ha.1 hw
  have h1 := netFee_ge hm hu0 k hk hτ haw
  have h2 := netFee_le_grossFee (μ := μ) hu0 k.integrable_s hτ (a * w)
  have hx0 : 0 ≤ min (q * m) 1 := le_min hqm zero_le_one
  have hx1 : min (q * m) 1 ≤ 1 := min_le_right _ _
  have h3 := mul_le_mul_of_nonneg_right (min_le_left (q * m) 1) (sub_nonneg.2 h2)
  have hl := ell_le_one hp1 hx1
  have hT : 0 ≤ τ * ∫ ω, |k.s ω| ∂μ := mul_nonneg hτ k.mu_pos.le
  unfold shareFee
  rw [grossFee_eq k.s τ (mul_nonneg (sub_nonneg.2 ha.2) hw)]
  rw [grossFee_eq k.s τ haw] at h2 h3 ⊢
  set T := τ * ∫ ω, |k.s ω| ∂μ
  set N := netFee μ u0 τ k.s (a * w)
  set x := min (q * m) 1
  set p := pAtom μ u0
  have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hx1)
  have h5 : 0 ≤ (1 - ell p x) * ((1 - a) * w * T) :=
    mul_nonneg (sub_nonneg.2 hl) (mul_nonneg (mul_nonneg (sub_nonneg.2 ha.2) hw) hT)
  have e : w * (ell p x * T) = (1 - x) * (a * w * (p * T)) + x * (a * w * T) +
      ell p x * ((1 - a) * w * T) := by unfold ell; ring
  rw [e]; linarith

omit [IsProbabilityMeasure μ] in
lemma share_zero (s : Ω → ℝ) (w : ℝ) : shareFee μ u0 τ m q s 0 w = grossFee μ τ s w := by
  simp [shareFee, grossFee, netFee]

omit [IsProbabilityMeasure μ] in
lemma share_one (s : Ω → ℝ) (w : ℝ) : shareFee μ u0 τ m q s 1 w =
    netFee μ u0 τ s w + q * m * (grossFee μ τ s w - netFee μ u0 τ s w) := by
  simp [shareFee, grossFee]

/-- **Marginal charge of the cheapest option**: `ℓ(x) τ E|s|`. -/
theorem cheap_deriv (hm : Measurable u0) (hu0 : Integrable u0 μ) (k : Twin μ) (hk : k.Balanced u0)
    (hp1 : pAtom μ u0 ≤ 1) (hτ : 0 ≤ τ) (hqm : 0 ≤ q * m) :
    HasDerivWithinAt (cheapFee μ u0 τ m q k.s)
      (ell (pAtom μ u0) (min (q * m) 1) * (τ * ∫ ω, |k.s ω| ∂μ)) (Ioi 0) 0 := by
  set c := ell (pAtom μ u0) (min (q * m) 1) * (τ * ∫ ω, |k.s ω| ∂μ) with hc
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have h00 : cheapFee μ u0 τ m q k.s 0 = 0 := by
    simp [cheapFee, shareFee, grossFee, netFee]
  -- an option with the right slope
  obtain ⟨b, hb, hU⟩ : ∃ b ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (shareFee μ u0 τ m q k.s b) c (Ioi 0) 0 := by
    rcases le_total (q * m) 1 with h | h
    · refine ⟨1, by norm_num, ?_⟩
      have h1 := balanced_netFee_deriv hm hu0 k hk τ
      have h2 := grossFee_deriv (μ := μ) k.s τ
      have h3 := h1.add ((h2.sub h1).const_mul (q * m))
      refine (h3.congr_deriv ?_).congr (fun w _ => share_one _ _) (share_one _ _)
      rw [hc, min_eq_left h]; unfold ell; ring
    · refine ⟨0, by norm_num, ?_⟩
      refine ((grossFee_deriv (μ := μ) k.s τ).congr_deriv ?_).congr (fun w _ => share_zero _ _)
        (share_zero _ _)
      rw [hc, min_eq_right h]; unfold ell; ring
  have hU0 : shareFee μ u0 τ m q k.s b 0 = 0 := by simp [shareFee, grossFee, netFee]
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hU ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
    rw [slope_def_field, h00, sub_zero, sub_zero, le_div_iff₀ hw, mul_comm]
    exact le_ciInf fun a => shareFee_ge hm hu0 k hk hp1 hτ hqm a.2 hw.le
  · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
    rw [slope_def_field, slope_def_field, h00, hU0, sub_zero, sub_zero]
    refine div_le_div_of_nonneg_right ?_ hw.le
    rw [sub_zero]
    refine ciInf_le (f := fun a : Icc (0 : ℝ) 1 => shareFee μ u0 τ m q k.s a w) ?_ ⟨b, hb⟩
    exact ⟨w * c, by rintro _ ⟨a, rfl⟩; exact shareFee_ge hm hu0 k hk hp1 hτ hqm a.2 hw.le⟩

/-- **(i), lock.** Every balanced spread twin of the class is locked iff `ℓ(x) τ ≥ ḡ`. -/
theorem lock_iff (hm : Measurable u0) (hu0 : Integrable u0 μ) {gbar : ℝ} {K : Set (Twin μ)}
    (hK : SpreadClass μ u0 gbar K) (hp1 : pAtom μ u0 ≤ 1) (hτ : 0 ≤ τ) (hqm : 0 ≤ q * m) :
    (∀ k ∈ K, Locked k (cheapFee μ u0 τ m q k.s)) ↔
      gbar ≤ ell (pAtom μ u0) (min (q * m) 1) * τ := by
  constructor
  · intro h
    obtain ⟨k, hkK, hkg⟩ := hK.ceiling
    have := h k hkK
    rw [locked_iff k (cheap_deriv hm hu0 k (hK.balanced k hkK) hp1 hτ hqm), hkg, ← mul_assoc] at this
    exact le_of_mul_le_mul_right this k.mu_pos
  · intro h k hkK
    rw [locked_iff k (cheap_deriv hm hu0 k (hK.balanced k hkK) hp1 hτ hqm), ← mul_assoc]
    exact (le_abs_self _).trans ((hK.bounded k hkK).trans
      (mul_le_mul_of_nonneg_right h k.mu_pos.le))

end fee

/-! ## (i) Least distortion and the inequality -/

variable {D : ℝ → ℝ} {gbar p : ℝ}

/-- **Least distortion** `D(ḡ/ℓ)` over the locking rates. -/
theorem least_distortion (hD : MonotoneOn D (Ici 0)) (hg : 0 < gbar) {l : ℝ} (hl : 0 < l) :
    IsLeast (D '' {τ | 0 ≤ τ ∧ gbar ≤ l * τ}) (D (gbar / l)) := by
  refine ⟨⟨gbar / l, ⟨by positivity, by rw [mul_div_cancel₀ _ hl.ne']⟩, rfl⟩, ?_⟩
  rintro _ ⟨τ, ⟨h0, h⟩, rfl⟩
  exact hD (by simp only [mem_Ici]; positivity) h0 (by rw [div_le_iff₀ hl]; linarith)

/-- `D` convex with `D 0 = 0` has `D(r)/r` nondecreasing. -/
theorem ratio_mono_of_convex (hD : ConvexOn ℝ (Ici 0) D) (h0 : D 0 = 0) :
    MonotoneOn (fun r => D r / r) (Ioi 0) := by
  intro r (hr : 0 < r) t (ht : 0 < t) hrt
  have ha : r / t ≤ 1 := (div_le_one ht).2 hrt
  have := hD.2 (mem_Ici.2 ht.le) (mem_Ici.2 le_rfl) (by positivity : 0 ≤ r / t) (sub_nonneg.2 ha)
    (by ring)
  simp only [smul_eq_mul, h0, mul_zero, add_zero] at this
  rw [div_mul_cancel₀ _ ht.ne'] at this
  show D r / r ≤ D t / t
  rw [div_le_iff₀ hr]
  calc D r ≤ r / t * D t := this
    _ = D t / t * r := by ring

/-- **Inequality for general losses**: if `D(r)/r` is nondecreasing, locking gives
`ℓ(x) D(τ)/D₀ ≥ 1`. -/
theorem lock_ineq (hr : MonotoneOn (fun r => D r / r) (Ioi 0)) (hg : 0 < gbar)
    (hD0 : 0 < D gbar) {l τ : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (h : gbar ≤ l * τ) :
    1 ≤ l * (D τ / D gbar) := by
  have hτ : 0 < τ := pos_of_mul_pos_right (hg.trans_le h) hl.le
  have hle : gbar ≤ τ := h.trans (by nlinarith)
  have h1 : D gbar / gbar ≤ D τ / τ := hr hg hτ hle
  rw [div_le_div_iff₀ hg hτ] at h1
  rw [← mul_div_assoc, le_div_iff₀ hD0, one_mul]
  refine le_of_mul_le_mul_right ?_ hτ
  have hDτ : 0 < D τ := by
    by_contra hn; push Not at hn
    nlinarith [mul_pos hD0 hτ, mul_nonneg (neg_nonneg.2 hn) hg.le]
  nlinarith [mul_le_mul_of_nonneg_left h hDτ.le]

/-- **Quadratic loss**: locking is equivalent to `ℓ(x)² D(τ)/D₀ ≥ 1`, eq:audit_exact. -/
theorem quad_lock_iff {α : ℝ} (hα : 0 < α) (hg : 0 < gbar) {l τ : ℝ} (hl : 0 < l) (hτ : 0 ≤ τ) :
    gbar ≤ l * τ ↔ 1 ≤ l ^ 2 * ((1 / 2 * α * τ ^ 2) / (1 / 2 * α * gbar ^ 2)) := by
  have e : l ^ 2 * ((1 / 2 * α * τ ^ 2) / (1 / 2 * α * gbar ^ 2)) = (l * τ) ^ 2 / gbar ^ 2 := by
    field_simp
  rw [e, one_le_div (by positivity)]
  exact (sq_le_sq₀ hg.le (by positivity)).symm

lemma ell_sq_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ell p x ^ 2 ≤ x + (1 - x) * p ^ 2 := by
  have : x + (1 - x) * p ^ 2 - ell p x ^ 2 = x * (1 - x) * (1 - p) ^ 2 := by unfold ell; ring
  have h2 : 0 ≤ x * (1 - x) * (1 - p) ^ 2 :=
    mul_nonneg (mul_nonneg hx0 (sub_nonneg.2 hx1)) (sq_nonneg _)
  linarith

/-- The exact form implies `[x + (1-x)p²] R ≥ 1` and the paper's `(mq + p²) R ≥ 1`; `R = D(τ)/D₀`. -/
theorem quad_implies {m q R : ℝ} (hqm : 0 ≤ q * m) (hR : 0 ≤ R)
    (h : 1 ≤ ell p (min (q * m) 1) ^ 2 * R) :
    1 ≤ (min (q * m) 1 + (1 - min (q * m) 1) * p ^ 2) * R ∧ 1 ≤ (m * q + p ^ 2) * R := by
  have hx0 : 0 ≤ min (q * m) 1 := le_min hqm zero_le_one
  have h1 := h.trans (mul_le_mul_of_nonneg_right (ell_sq_le (p := p) hx0 (min_le_right _ _)) hR)
  refine ⟨h1, h1.trans (mul_le_mul_of_nonneg_right ?_ hR)⟩
  nlinarith [min_le_left (q * m) 1, mul_nonneg hx0 (sq_nonneg p)]

/-- The paper's inequality is strict whenever `q > 0`. -/
theorem quad_implies_strict {m q R : ℝ} (hp : 0 < p) (hqm : 0 < q * m) (hR : 0 ≤ R)
    (h : 1 ≤ ell p (min (q * m) 1) ^ 2 * R) : 1 < (m * q + p ^ 2) * R := by
  have h1 := (quad_implies hqm.le hR h).1
  have hR0 : 0 < R := by
    rcases hR.eq_or_lt with e | e
    · rw [← e, mul_zero] at h; linarith
    · exact e
  have hx0 : 0 < min (q * m) 1 := lt_min hqm zero_lt_one
  refine h1.trans_lt (mul_lt_mul_of_pos_right ?_ hR0)
  nlinarith [min_le_left (q * m) 1, mul_pos hx0 (pow_pos hp 2)]

/-- **cor:conservation_law, the equivalence over all audit rates.**  For the quadratic loss a rule
`(τ, q)`, `q ≥ 0`, locks every balanced spread twin iff `[p + (1-p) min{mq,1}]² D(τ)/D₀ ≥ 1`, and then
the paper's inequality holds. -/
theorem conservation_equiv [IsProbabilityMeasure μ] (hm : Measurable u0) (hu0 : Integrable u0 μ)
    {τ m q α : ℝ} {K : Set (Twin μ)} (hK : SpreadClass μ u0 gbar K) (hp : 0 < pAtom μ u0)
    (hp1 : pAtom μ u0 ≤ 1) (hg : 0 < gbar) (hα : 0 < α) (hτ : 0 ≤ τ) (hm0 : 0 < m) (hq : 0 ≤ q) :
    ((∀ k ∈ K, Locked k (cheapFee μ u0 τ m q k.s)) ↔
      1 ≤ ell (pAtom μ u0) (min (q * m) 1) ^ 2 * (Dliq α τ / Dliq α gbar)) ∧
    ((∀ k ∈ K, Locked k (cheapFee μ u0 τ m q k.s)) →
      1 ≤ (m * q + pAtom μ u0 ^ 2) * (Dliq α τ / Dliq α gbar)) := by
  have hqm : 0 ≤ q * m := by positivity
  have hl := ell_pos hp hp1 (le_min hqm zero_le_one)
  have h1 := (lock_iff hm hu0 hK hp1 hτ hqm).trans (quad_lock_iff hα hg hl hτ)
  have hD : 0 ≤ Dliq α τ / Dliq α gbar := by
    unfold Dliq; positivity
  exact ⟨h1, fun h => (quad_implies hqm hD (h1.1 h)).2⟩

/-! ## (ii) Corners and the partial-audit window -/

/-- A rule `(τ, q)` locks the balanced spread twins (`lock_iff`). -/
def Locks (p m gbar τ q : ℝ) : Prop := 0 ≤ τ ∧ gbar ≤ ell p (min (q * m) 1) * τ

/-- **Corners.** For `q ∈ {0} ∪ [1/m, 1]` and any nondecreasing `D`, one of `(ḡ, 1/m)`, `(ḡ/p, 0)`
is best; both lock. -/
theorem corners (hD : MonotoneOn D (Ici 0)) {m c : ℝ} (hm : 1 < m) (hp : 0 < p)
    (hg : 0 < gbar) (hc : 0 ≤ c) :
    Locks p m gbar gbar (1 / m) ∧ Locks p m gbar (gbar / p) 0 ∧
    ∀ τ q, (q = 0 ∨ (1 / m ≤ q ∧ q ≤ 1)) → Locks p m gbar τ q →
      min (D gbar + c * (1 / m)) (D (gbar / p) + c * 0) ≤ D τ + c * q := by
  have hm0 : 0 < m := by linarith
  refine ⟨⟨hg.le, ?_⟩, ⟨by positivity, ?_⟩, ?_⟩
  · rw [one_div_mul_cancel hm0.ne', min_self]; unfold ell; linarith
  · rw [zero_mul, min_eq_left zero_le_one]; unfold ell
    rw [mul_zero, add_zero, mul_div_cancel₀ _ hp.ne']
  · rintro τ q (rfl | ⟨h1, -⟩) ⟨h0, h⟩
    · rw [zero_mul, min_eq_left zero_le_one] at h; unfold ell at h
      refine (min_le_right _ _).trans (add_le_add ?_ le_rfl)
      exact hD (by simp only [mem_Ici]; positivity) h0 (by rw [div_le_iff₀ hp]; linarith)
    · rw [div_le_iff₀ hm0] at h1
      rw [min_eq_right h1] at h; unfold ell at h
      refine (min_le_left _ _).trans (add_le_add (hD hg.le h0 (by linarith)) ?_)
      exact mul_le_mul_of_nonneg_left (by rwa [div_le_iff₀ hm0]) hc

theorem corner_compare (D : ℝ → ℝ) (gbar p c m : ℝ) :
    D gbar + c * (1 / m) < D (gbar / p) + c * 0 ↔ c / m < D (gbar / p) - D gbar := by
  rw [mul_one_div, mul_zero, add_zero, lt_sub_iff_add_lt']

lemma ratio_convex (hp : 0 < p) (hp1 : p < 1) (hg : 0 < gbar) :
    ConvexOn ℝ (Icc 0 1) fun x => gbar / ell p x := by
  have h := (convexOn_zpow (-1 : ℤ) (𝕜 := ℝ)).comp_affineMap
    (AffineMap.lineMap p 1 : ℝ →ᵃ[ℝ] ℝ)
  have hs : Icc (0 : ℝ) 1 ⊆ (AffineMap.lineMap p 1 : ℝ →ᵃ[ℝ] ℝ) ⁻¹' Ioi 0 := by
    intro x hx
    simp only [mem_preimage, AffineMap.lineMap_apply_ring', mem_Ioi]
    nlinarith [hx.1, mul_nonneg hx.1 (sub_nonneg.2 hp1.le)]
  have h2 := (h.subset hs (convex_Icc _ _)).smul hg.le
  refine h2.congr fun x _ => ?_
  simp only [Function.comp, AffineMap.lineMap_apply_ring', smul_eq_mul, zpow_neg, zpow_one, ell]
  rw [div_eq_mul_inv]; congr 2; ring

/-- **Partial audits.** Let `D` be nondecreasing and convex on `[0,∞)`, with derivatives `d₁` at `ḡ`
and `d₂` at `ḡ/p`.  Some locking rule with `q ∈ (0, 1/m)` is strictly better than both corners iff
`ḡ(1-p) d₁ < c/m < ḡ(1-p) p⁻² d₂`. -/
theorem window_iff (hD : MonotoneOn D (Ici 0)) (hDc : ConvexOn ℝ (Ici 0) D) {m c d₁ d₂ : ℝ}
    (hm : 0 < m) (hp : 0 < p) (hp1 : p < 1) (hg : 0 < gbar)
    (h1 : HasDerivAt D d₁ gbar) (h2 : HasDerivAt D d₂ (gbar / p)) :
    (∃ q ∈ Ioo 0 (1 / m), ∃ τ, Locks p m gbar τ q ∧
        D τ + c * q < D gbar + c * (1 / m) ∧ D τ + c * q < D (gbar / p) + c * 0) ↔
      gbar * (1 - p) * d₁ < c / m ∧ c / m < gbar * (1 - p) * (p ^ 2)⁻¹ * d₂ := by
  set Φ : ℝ → ℝ := fun x => D (gbar / ell p x) + c / m * x with hΦ
  have e0 : ell p 0 = p := by simp [ell]
  have e1 : ell p 1 = 1 := by simp [ell]
  have hlp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < ell p x := fun x hx => ell_pos hp hp1.le hx.1
  have hΦ0 : Φ 0 = D (gbar / p) + c * 0 := by simp [hΦ, e0]
  have hΦ1 : Φ 1 = D gbar + c * (1 / m) := by simp only [hΦ, e1, div_one]; ring
  have hconv : ConvexOn ℝ (Icc 0 1) Φ := by
    have hE : ConvexOn ℝ (Icc 0 1) fun x => D (gbar / ell p x) := by
      refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
      have hr := (ratio_convex hp hp1 hg).2 hx hy ha hb hab
      have hz := convex_Icc (0 : ℝ) 1 hx hy ha hb hab
      have px : 0 ≤ gbar / ell p x := (div_pos hg (hlp x hx)).le
      have py : 0 ≤ gbar / ell p y := (div_pos hg (hlp y hy)).le
      refine (hD (div_pos hg (hlp _ hz)).le ?_ hr).trans (hDc.2 px py ha hb hab)
      simp only [smul_eq_mul, mem_Ici]; positivity
    refine hE.add ⟨convex_Icc _ _, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
    simp only [smul_eq_mul]; ring
  have dl : ∀ x, HasDerivAt (ell p) (1 - p) x := fun x => by
    have := ((hasDerivAt_id x).const_mul (1 - p)).const_add p
    rw [mul_one] at this; exact this
  have dΦ : ∀ x d, ell p x ≠ 0 → HasDerivAt D d (gbar / ell p x) →
      HasDerivAt Φ (c / m - gbar * (1 - p) * (ell p x ^ 2)⁻¹ * d) x := by
    intro x d hx hd
    have a1 : HasDerivAt (fun y => gbar / ell p y) (gbar * (-(1 - p) / ell p x ^ 2)) x := by
      simpa [div_eq_mul_inv] using ((dl x).inv hx).const_mul gbar
    have a2 := (HasDerivAt.comp x hd a1).add ((hasDerivAt_id x).const_mul (c / m))
    refine a2.congr_deriv ?_
    rw [div_eq_mul_inv (-(1 - p))]; ring
  have d0 := dΦ 0 d₂ (by rw [e0]; exact hp.ne') (by rw [e0]; exact h2)
  have d1 := dΦ 1 d₁ (by rw [e1]; norm_num) (by rw [e1, div_one]; exact h1)
  rw [e0] at d0
  rw [e1] at d1
  have step : (∃ q ∈ Ioo 0 (1 / m), ∃ τ, Locks p m gbar τ q ∧
        D τ + c * q < D gbar + c * (1 / m) ∧ D τ + c * q < D (gbar / p) + c * 0) ↔
      ∃ x ∈ Ioo (0 : ℝ) 1, Φ x < Φ 1 ∧ Φ x < Φ 0 := by
    rw [hΦ0, hΦ1]
    constructor
    · rintro ⟨q, hq, τ, ⟨hτ, hl⟩, a, b⟩
      have hqm : q * m < 1 := by rw [← lt_div_iff₀ hm]; exact hq.2
      have hqm0 : 0 < q * m := mul_pos hq.1 hm
      rw [min_eq_left hqm.le] at hl
      have hl0 := hlp (q * m) ⟨hqm0.le, hqm.le⟩
      have : Φ (q * m) ≤ D τ + c * q := by
        refine add_le_add (hD (div_pos hg hl0).le hτ (by rw [div_le_iff₀ hl0]; linarith)) ?_
        exact le_of_eq (by field_simp)
      exact ⟨q * m, ⟨hqm0, hqm⟩, this.trans_lt a, this.trans_lt b⟩
    · rintro ⟨x, hx, a, b⟩
      have hl0 := hlp x ⟨hx.1.le, hx.2.le⟩
      have ex : x / m * m = x := div_mul_cancel₀ _ hm.ne'
      have e : D (gbar / ell p x) + c * (x / m) = Φ x := by simp only [hΦ]; ring
      refine ⟨x / m, ⟨div_pos hx.1 hm, div_lt_div_of_pos_right hx.2 hm⟩, gbar / ell p x,
        ⟨(div_pos hg hl0).le, ?_⟩, by rw [e]; exact a, by rw [e]; exact b⟩
      rw [ex, min_eq_left hx.2.le, mul_div_cancel₀ _ hl0.ne']
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  rw [step]
  constructor
  · rintro ⟨x, hx, a, b⟩
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    -- slopes at the two ends, by convexity
    have k0 : c / m - gbar * (1 - p) * (p ^ 2)⁻¹ * d₂ ≤ slope Φ 0 x := by
      refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
        (d0.hasDerivWithinAt (s := Ioi 0))) ?_
      filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
      have := hconv.slope_mono m0 ⟨⟨hy.1.le, hy.2.le.trans hx.2.le⟩, hy.1.ne'⟩ ⟨hxI, hx.1.ne'⟩
        hy.2.le
      exact this
    have k1 : slope Φ 1 x ≤ c / m - gbar * (1 - p) * ((1 : ℝ) ^ 2)⁻¹ * d₁ := by
      refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
        (d1.hasDerivWithinAt (s := Iio 1))) ?_
      filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
      exact hconv.slope_mono m1 ⟨hxI, hx.2.ne⟩ ⟨⟨hx.1.le.trans hy.1.le, hy.2.le⟩, hy.2.ne⟩ hy.1.le
    have s0 : slope Φ 0 x < 0 := by
      rw [slope_def_field, sub_zero]; exact div_neg_of_neg_of_pos (by linarith) hx.1
    have s1 : 0 < slope Φ 1 x := by
      rw [slope_def_field]; exact div_pos_of_neg_of_neg (by linarith) (by linarith [hx.2])
    rw [one_pow, inv_one, mul_one] at k1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨w1, w2⟩
    have hc : ContinuousOn Φ (Icc 0 1) := by
      -- continuity: interior from convexity of `D`, i.e. `D` is continuous on `(0,∞)`
      have hDc' : ContinuousOn D (Ioi 0) :=
        (hDc.subset Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi
      refine ContinuousOn.add (hDc'.comp ?_ fun x hx => div_pos hg (hlp x hx)) (by fun_prop)
      refine continuousOn_const.div (by unfold ell; fun_prop) fun x hx => (hlp x hx).ne'
    obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, m0⟩ hc
    have lt0 : Φ x < Φ 0 := by
      have t := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
        (d0.hasDerivWithinAt (s := Ioi 0))
      obtain ⟨y, hy, hy2⟩ := ((t.eventually (gt_mem_nhds (by linarith :
        c / m - gbar * (1 - p) * (p ^ 2)⁻¹ * d₂ < 0))).and (Ioo_mem_nhdsGT zero_lt_one)).exists
      rw [slope_def_field, sub_zero, div_lt_iff₀ hy2.1, zero_mul] at hy
      exact (hmin ⟨hy2.1.le, hy2.2.le⟩).trans_lt (by linarith)
    have lt1 : Φ x < Φ 1 := by
      have t := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
        (d1.hasDerivWithinAt (s := Iio 1))
      obtain ⟨y, hy, hy2⟩ := ((t.eventually (lt_mem_nhds (by rw [one_pow, inv_one]; linarith :
        0 < c / m - gbar * (1 - p) * ((1 : ℝ) ^ 2)⁻¹ * d₁))).and
          (Ioo_mem_nhdsLT zero_lt_one)).exists
      rw [slope_def_field, lt_div_iff_of_neg (by linarith [hy2.2]), zero_mul] at hy
      exact (hmin ⟨hy2.1.le, hy2.2.le⟩).trans_lt (by linarith)
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun h => ?_, lt_of_le_of_ne hx.2 fun h => ?_⟩, lt1, lt0⟩
    · rw [← h] at lt0; exact lt_irrefl _ lt0
    · rw [h] at lt1; exact lt_irrefl _ lt1

/-! ## (iii) Incumbents who can stop trading -/

/-- `D(r) = ∫_{(0,r]} t (-dX(t))`, with `ν = -dX`. -/
noncomputable def exitLoss (ν : Measure ℝ) (r : ℝ) : ℝ := ∫ t in Ioc 0 r, t ∂ν

/-- If `ν (a,b] = X a - X b` for a nonnegative `X`, the mass of `(ε,∞)` is finite. -/
theorem demand_tail {ν : Measure ℝ} {X : ℝ → ℝ} (hX : ∀ x, 0 < x → 0 ≤ X x)
    (hν : ∀ a b, 0 < a → a ≤ b → ν (Ioc a b) = ENNReal.ofReal (X a - X b)) {ε : ℝ} (hε : 0 < ε) :
    ν (Ioi ε) < ⊤ := by
  have hU : Ioi ε = ⋃ n : ℕ, Ioc ε (ε + n) := by
    ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    refine ⟨fun h => ?_, fun ⟨n, h⟩ => h.1⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (x - ε)
    exact ⟨n, h, by linarith⟩
  have hmono : Monotone fun n : ℕ => Ioc ε (ε + n) := fun _ _ hab =>
    Ioc_subset_Ioc_right (by gcongr)
  rw [hU, hmono.measure_iUnion]
  refine (iSup_le fun n => ?_ : _ ≤ ENNReal.ofReal (X ε)).trans_lt ENNReal.ofReal_lt_top
  rw [hν _ _ hε (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                    linarith)]
  exact ENNReal.ofReal_le_ofReal (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [hX (ε + n) (by linarith)])

section exit
variable {ν : Measure ℝ} (hfin : ∀ ε, 0 < ε → ν (Ioi ε) < ⊤)
  (hint : ∀ r, IntegrableOn (fun t => t) (Ioc 0 r) ν)
include hint

lemma exitLoss_mono : Monotone (exitLoss ν) := fun _ b hab =>
  setIntegral_mono_set (hint b)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun _ h => h.1.le))
    (Ioc_subset_Ioc_right hab).eventuallyLE

include hfin

/-- `D(r)/r → 0`. -/
theorem ratio_tendsto_zero : Tendsto (fun r => exitLoss ν r / r) atTop (𝓝 0) := by
  have : IsFiniteMeasure (ν.restrict (Ioi 1)) := ⟨by simpa using hfin 1 one_pos⟩
  have h1 : Tendsto (fun r : ℝ => ∫ t in Ioi 1, (Iic r).indicator (fun t => t / r) t ∂ν) atTop
      (𝓝 (∫ _ in Ioi (1 : ℝ), (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun r =>
        ((measurable_id.div_const r).indicator measurableSet_Iic).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with r hr
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 1 < t) => ?_)
      by_cases h : t ≤ r
      · rw [indicator_of_mem (show t ∈ Iic r from h), Real.norm_eq_abs,
          abs_of_nonneg (by positivity), div_le_one hr]
        exact h
      · rw [indicator_of_notMem (show t ∉ Iic r from h)]; simp
    · refine Eventually.of_forall fun t => ?_
      refine (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun r : ℝ => t / r) _ _).congr' ?_
      filter_upwards [eventually_ge_atTop t] with r hr
      rw [indicator_of_mem (show t ∈ Iic r from hr)]
  have h2 : Tendsto (fun r : ℝ => exitLoss ν 1 / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h3 := h2.add h1
  simp only [integral_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hU : Ioc (0 : ℝ) r = Ioc 0 1 ∪ Ioc 1 r := (Ioc_union_Ioc_eq_Ioc zero_le_one hr).symm
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioc 1 r) :=
    Set.disjoint_left.2 fun _ a b => absurd a.2 (not_le.2 b.1)
  have e : ∫ t in Ioi 1, (Iic r).indicator (fun t => t / r) t ∂ν = (∫ t in Ioc 1 r, t ∂ν) / r := by
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, integral_div]
  rw [e, ← add_div]
  congr 1
  unfold exitLoss
  rw [hU, setIntegral_union hd measurableSet_Ioc ((hint r).mono_set (by rw [hU]; exact subset_union_left))
    ((hint r).mono_set (by rw [hU]; exact subset_union_right))]

/-- The least unaudited distortion `D(ḡ/p)` is `o(1/p)` as `p ↓ 0`. -/
theorem unaudited_little_o (hg : 0 < gbar) :
    (fun p => exitLoss ν (gbar / p)) =o[𝓝[>] 0] fun p : ℝ => 1 / p := by
  have h : Tendsto (fun p : ℝ => gbar / p) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hg
  have h2 := ((ratio_tendsto_zero hfin hint).comp h).mul_const gbar
  rw [zero_mul] at h2
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 (h2.congr' ?_)
  · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p) h
    exact absurd h (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    simp only [Function.comp]
    field_simp

omit hfin hint in
/-- The distortion never exceeds the total gain from trade `D(∞) = ∫_{(0,∞)} t (-dX)`. -/
theorem loss_le_total (htot : IntegrableOn (fun t => t) (Ioi 0) ν) (r : ℝ) :
    exitLoss ν r ≤ ∫ t in Ioi 0, t ∂ν :=
  setIntegral_mono_set htot
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun _ h => le_of_lt h))
    Ioc_subset_Ioi_self.eventuallyLE

omit hfin hint in
/-- If `c/m ≥ D(∞) - D₀` the audited corner is better at no `p`. -/
theorem audit_never_better (htot : IntegrableOn (fun t => t) (Ioi 0) ν) {c m : ℝ}
    (h : ∫ t in Ioi 0, t ∂ν - exitLoss ν gbar ≤ c / m) (p : ℝ) :
    ¬ exitLoss ν gbar + c * (1 / m) < exitLoss ν (gbar / p) + c * 0 := by
  rw [corner_compare]
  have := loss_le_total htot (gbar / p)
  linarith

end exit

/-! ## (iv) A convex fee with a kink at every lot -/

/-- The convex fee with slope `(2j+1) ḡ` on `(j, j+1)`. -/
noncomputable def stair (gbar x : ℝ) : ℝ := gbar * ((2 * ⌊x⌋ + 1) * x - ⌊x⌋ * (⌊x⌋ + 1))

/-- On `[j, j+1]` the fee is affine. -/
lemma stair_on (gbar : ℝ) (j : ℤ) {x : ℝ} (h1 : (j : ℝ) ≤ x) (h2 : x ≤ j + 1) :
    stair gbar x = gbar * ((2 * j + 1) * x - j * (j + 1)) := by
  rcases h2.lt_or_eq with h | h
  · have : ⌊x⌋ = j := Int.floor_eq_iff.2 ⟨h1, h⟩
    unfold stair; rw [this]
  · have : ⌊x⌋ = j + 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    unfold stair; rw [this, h]; push_cast; ring

/-- The fee is the maximum of its affine pieces. -/
lemma stair_ge (hg : 0 ≤ gbar) (j : ℤ) (x : ℝ) :
    gbar * ((2 * j + 1) * x - j * (j + 1)) ≤ stair gbar x := by
  unfold stair
  refine mul_le_mul_of_nonneg_left ?_ hg
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  rcases lt_trichotomy j ⌊x⌋ with h | h | h
  · have : (j : ℝ) + 1 ≤ ⌊x⌋ := by exact_mod_cast h
    nlinarith
  · rw [h]
  · have : (⌊x⌋ : ℝ) + 1 ≤ j := by exact_mod_cast h
    nlinarith

theorem stair_convex (hg : 0 ≤ gbar) : ConvexOn ℝ univ (stair gbar) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  set j := ⌊a * x + b * y⌋ with hj
  have e : stair gbar (a * x + b * y) =
      gbar * ((2 * j + 1) * (a * x + b * y) - j * (j + 1)) := rfl
  have h1 := mul_le_mul_of_nonneg_left (stair_ge hg j x) ha
  have h2 := mul_le_mul_of_nonneg_left (stair_ge hg j y) hb
  rw [e]
  linear_combination h1 + h2 + gbar * (j * (j + 1)) * hab

lemma stair_bounds (hg : 0 ≤ gbar) (x : ℝ) :
    gbar * x ^ 2 ≤ stair gbar x ∧ stair gbar x ≤ gbar * (x ^ 2 + 1) := by
  unfold stair
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  constructor <;> refine mul_le_mul_of_nonneg_left ?_ hg <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le)]

/-- Trades of less than one lot pay the marginal rate `ḡ`. -/
theorem stair_small {x : ℝ} (hx : |x| ≤ 1) : stair gbar x = gbar * |x| := by
  rw [abs_le] at hx
  rcases le_total 0 x with h | h
  · rw [stair_on gbar 0 (by simpa using h) (by simpa using hx.2), abs_of_nonneg h]; push_cast; ring
  · rw [stair_on gbar (-1) (by simpa using hx.1) (by simpa using h), abs_of_nonpos h]
    push_cast; ring

/-- Slope on `(j, j+1)`: above `ḡ` in size for `j ≥ 1` and `j ≤ -2`. -/
theorem stair_large (gbar : ℝ) (j : ℤ) {x : ℝ} (h1 : (j : ℝ) < x) (h2 : x < j + 1) :
    HasDerivAt (stair gbar) ((2 * j + 1) * gbar) x := by
  have h : HasDerivAt (fun x : ℝ => gbar * ((2 * j + 1) * x - j * (j + 1)))
      ((2 * j + 1) * gbar) x := by
    refine ((((hasDerivAt_id x).const_mul (2 * (j : ℝ) + 1)).sub_const _).const_mul gbar).congr_deriv
      (by ring)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with y hy using stair_on gbar j hy.1.le hy.2.le

theorem stair_rd (gbar : ℝ) (n : ℤ) : V77Jump.rd (stair gbar) n = (2 * n + 1) * gbar := by
  have h : HasDerivWithinAt (fun x : ℝ => gbar * ((2 * n + 1) * x - n * (n + 1)))
      ((2 * n + 1) * gbar) (Ioi (n : ℝ)) n :=
    (((((hasDerivAt_id (n : ℝ)).const_mul (2 * (n : ℝ) + 1)).sub_const _).const_mul
      gbar).congr_deriv (by ring)).hasDerivWithinAt
  refine (h.congr_of_eventuallyEq ?_ (stair_on gbar n le_rfl (by linarith))).derivWithin
    (uniqueDiffWithinAt_Ioi _)
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (n : ℝ) < n + 1)] with y hy
    using stair_on gbar n hy.1.le hy.2.le

theorem stair_ld (gbar : ℝ) (n : ℤ) : V77Jump.ld (stair gbar) n = (2 * n - 1) * gbar := by
  have h : HasDerivWithinAt
      (fun x : ℝ => gbar * ((2 * (n - 1 : ℤ) + 1) * x - (n - 1 : ℤ) * ((n - 1 : ℤ) + 1)))
      ((2 * n - 1) * gbar) (Iio (n : ℝ)) n :=
    (((((hasDerivAt_id (n : ℝ)).const_mul (2 * ((n - 1 : ℤ) : ℝ) + 1)).sub_const _).const_mul
      gbar).congr_deriv (by push_cast; ring)).hasDerivWithinAt
  refine (h.congr_of_eventuallyEq ?_ (stair_on gbar (n - 1) (by push_cast; linarith)
    (by push_cast; linarith))).derivWithin (uniqueDiffWithinAt_Iio _)
  filter_upwards [Ioo_mem_nhdsLT (by linarith : (n : ℝ) - 1 < n)] with y hy
    using stair_on gbar (n - 1) (by push_cast; exact hy.1.le) (by push_cast; linarith [hy.2])

/-- The jump is `2ḡ` at every lot. -/
theorem stair_jump (gbar : ℝ) (n : ℤ) : V77Jump.J (stair gbar) n = 2 * gbar := by
  unfold V77Jump.J; rw [stair_rd, stair_ld]; ring

section stair
variable [IsProbabilityMeasure μ] {n : Ω → ℤ} {s : Ω → ℝ} {N : ℝ}

lemma stair_dR (gbar : ℝ) (k : ℤ) (x : ℝ) :
    V77Jump.dR (stair gbar) k x = gbar * (2 * (k * x) + |x|) := by
  unfold V77Jump.dR
  rw [stair_rd, stair_ld]
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring

omit [IsProbabilityMeasure μ] in
lemma lot_mul_int (hn : Measurable n) (hN : ∀ ω, |(n ω : ℝ)| ≤ N) (hs : Integrable s μ) :
    Integrable (fun ω => (n ω : ℝ) * s ω) μ :=
  hs.bdd_mul ((measurable_of_countable fun k : ℤ => (k : ℝ)).comp hn).aestronglyMeasurable
    (Eventually.of_forall hN)

lemma stair_setup (hg : 0 ≤ gbar) (hn : Measurable n) (hN : ∀ ω, |(n ω : ℝ)| ≤ N)
    (hs : Integrable s μ) (hs2 : Integrable (fun ω => s ω ^ 2) μ) :
    V77Jump.Setup μ (stair gbar) (fun ω => (n ω : ℝ)) s 1 := by
  have hu : AEMeasurable (fun ω => (n ω : ℝ)) μ :=
    ((measurable_of_countable fun k : ℤ => (k : ℝ)).comp hn).aemeasurable
  have key : ∀ w : ℝ, |w| = 1 → Integrable (V77Jump.incr (stair gbar) (fun ω => (n ω : ℝ)) s w) μ := by
    intro w hw
    refine (((hs2.const_mul 2).add (integrable_const (3 * N ^ 2 + 2))).const_mul gbar).mono'
      (V77Jump.incr_meas (stair_convex hg) hu hs.aemeasurable w) (Eventually.of_forall fun ω => ?_)
    have hw2 : w ^ 2 = 1 := by rw [← sq_abs, hw, one_pow]
    have b1 := stair_bounds hg ((n ω : ℝ) + w * s ω)
    have b2 := stair_bounds hg (n ω : ℝ)
    have hn2 : (n ω : ℝ) ^ 2 ≤ N ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hN ω) 2
    have h3 : ((n ω : ℝ) + w * s ω) ^ 2 ≤ 2 * N ^ 2 + 2 * s ω ^ 2 := by
      nlinarith [sq_nonneg ((n ω : ℝ) - w * s ω)]
    have p1 : 0 ≤ stair gbar ((n ω : ℝ) + w * s ω) := (by positivity : 0 ≤ gbar * _).trans b1.1
    have p2 : 0 ≤ stair gbar (n ω : ℝ) := (by positivity : 0 ≤ gbar * _).trans b2.1
    have q1 := b1.2.trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg N] :
      ((n ω : ℝ) + w * s ω) ^ 2 + 1 ≤ 2 * s ω ^ 2 + (3 * N ^ 2 + 2)) hg)
    have q2 := b2.2.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (s ω)] :
      (n ω : ℝ) ^ 2 + 1 ≤ 2 * s ω ^ 2 + (3 * N ^ 2 + 2)) hg)
    show ‖stair gbar ((n ω : ℝ) + w * s ω) - stair gbar (n ω : ℝ)‖ ≤
      gbar * (2 * s ω ^ 2 + (3 * N ^ 2 + 2))
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  exact ⟨stair_convex hg, hu, hs.aemeasurable, one_pos, key 1 (by simp), key (-1) (by simp)⟩

omit [IsProbabilityMeasure μ] in
lemma stair_int (hn : Measurable n) (hN : ∀ ω, |(n ω : ℝ)| ≤ N) (hs : Integrable s μ)
    (h0 : ∫ ω, (n ω : ℝ) * s ω ∂μ = 0) :
    Integrable (fun ω => V77Jump.dR (stair gbar) (n ω : ℝ) (s ω)) μ ∧
      ∫ ω, V77Jump.dR (stair gbar) (n ω : ℝ) (s ω) ∂μ = gbar * ∫ ω, |s ω| ∂μ := by
  have hi := (lot_mul_int hn hN hs).const_mul 2
  simp only [stair_dR]
  refine ⟨(hi.add hs.abs).const_mul gbar, ?_⟩
  rw [integral_const_mul, integral_add hi hs.abs, integral_const_mul, h0, mul_zero, zero_add]

/-- **Marginal charge of a netted twin**: `ḡ E|s|`, the same as billed alone (`stair_alone`). -/
theorem stair_marginal (hg : 0 ≤ gbar) (hn : Measurable n) (hN : ∀ ω, |(n ω : ℝ)| ≤ N)
    (hs : Integrable s μ) (hs2 : Integrable (fun ω => s ω ^ 2) μ)
    (h0 : ∫ ω, (n ω : ℝ) * s ω ∂μ = 0) :
    HasDerivWithinAt (V77Jump.charge μ (stair gbar) (fun ω => (n ω : ℝ)) s)
      (gbar * ∫ ω, |s ω| ∂μ) (Ioi 0) 0 := by
  have := (stair_setup hg hn hN hs hs2).right_deriv
  rwa [(stair_int (gbar := gbar) hn hN hs h0).2] at this

theorem stair_alone (hg : 0 ≤ gbar) (hs : Integrable s μ) (hs2 : Integrable (fun ω => s ω ^ 2) μ) :
    HasDerivWithinAt (V77Jump.charge μ (stair gbar) (fun _ => 0) s)
      (gbar * ∫ ω, |s ω| ∂μ) (Ioi 0) 0 := by
  simpa using stair_marginal (n := fun _ => 0) (N := 0) hg measurable_const (by simp) hs hs2
    (by simp)

omit [IsProbabilityMeasure μ] in
/-- **Lock at every size, without `E s² < ∞`.**  Whatever share `a` is netted, the charge of
exposure `w` is at least `ḡ E|s| w` whenever it is finite. -/
theorem stair_charge_ge (hg : 0 ≤ gbar) (hn : Measurable n) (hN : ∀ ω, |(n ω : ℝ)| ≤ N)
    (hs : Integrable s μ) (h0 : ∫ ω, (n ω : ℝ) * s ω ∂μ = 0) {a w : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hw : 0 ≤ w) (h1 : Integrable (V77Jump.incr (stair gbar) (fun ω => (n ω : ℝ)) s (a * w)) μ)
    (h2 : Integrable (V77Jump.incr (stair gbar) (fun _ => 0) s ((1 - a) * w)) μ) :
    gbar * (∫ ω, |s ω| ∂μ) * w ≤ V77Jump.charge μ (stair gbar) (fun ω => (n ω : ℝ)) s (a * w) +
      V77Jump.charge μ (stair gbar) (fun _ => 0) s ((1 - a) * w) := by
  have k1 := integral_mono ((stair_int (gbar := gbar) hn hN hs h0).1.const_mul (a * w)) h1
    fun ω => V77Jump.right_le (u := fun ω => (n ω : ℝ)) (s := s) (stair_convex hg) ω
      (mul_nonneg ha.1 hw)
  have z := stair_int (gbar := gbar) (n := fun _ : Ω => 0) (N := 0) measurable_const (by simp) hs
    (by simp)
  simp only [Int.cast_zero] at z
  have k2 := integral_mono (z.1.const_mul ((1 - a) * w)) h2
    fun ω => V77Jump.right_le (u := fun _ => 0) (s := s) (stair_convex hg) ω
      (mul_nonneg (sub_nonneg.2 ha.2) hw)
  rw [integral_const_mul, (stair_int (gbar := gbar) hn hN hs h0).2] at k1
  rw [integral_const_mul, z.2] at k2
  unfold V77Jump.charge
  linarith

/-- `E[s | u₀] = 0` gives the orthogonality used above. -/
theorem orth_of_condExp (hn : Measurable n) (hN : ∀ ω, |(n ω : ℝ)| ≤ N) (hs : Integrable s μ)
    (h : μ[s | MeasurableSpace.comap n inferInstance] =ᵐ[μ] 0) :
    ∫ ω, (n ω : ℝ) * s ω ∂μ = 0 := by
  have hle : MeasurableSpace.comap n inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hn.comap_le
  have hsm : StronglyMeasurable[MeasurableSpace.comap n inferInstance] fun ω => (n ω : ℝ) :=
    ((measurable_of_countable fun k : ℤ => (k : ℝ)).comp (comap_measurable n)).stronglyMeasurable
  have h1 := condExp_mul_of_stronglyMeasurable_left hsm (lot_mul_int hn hN hs) hs
  rw [← integral_condExp hle]
  have h2 : μ[fun ω => (n ω : ℝ) * s ω | MeasurableSpace.comap n inferInstance] =ᵐ[μ] 0 := by
    refine h1.trans ?_
    filter_upwards [h] with ω hω
    simp only [Pi.mul_apply, Pi.zero_apply] at hω ⊢
    rw [hω, mul_zero]
  rw [integral_congr_ae h2]; simp

/-- **It does not lock `s = -sgn(u₀)`**: its marginal charge is at most `-ḡ P(u₀ ≠ 0) < 0`. -/
theorem stair_sign_twin (hg : 0 < gbar) (hn : Measurable n) (hN : ∀ ω, |(n ω : ℝ)| ≤ N)
    (hp : 0 < μ.real {ω | n ω ≠ 0}) :
    ∃ d, HasDerivWithinAt (V77Jump.charge μ (stair gbar) (fun ω => (n ω : ℝ))
        fun ω => -Real.sign (n ω)) d (Ioi 0) 0 ∧ d ≤ -(gbar * μ.real {ω | n ω ≠ 0}) ∧ d < 0 := by
  have hm : Measurable fun ω => -Real.sign (n ω : ℝ) :=
    (measurable_real_sign.comp ((measurable_of_countable fun k : ℤ => (k : ℝ)).comp hn)).neg
  have hb : ∀ ω, |-Real.sign (n ω : ℝ)| ≤ 1 := fun ω => by
    rcases Real.sign_apply_eq (n ω : ℝ) with h | h | h <;> rw [h] <;> norm_num
  have hs : Integrable (fun ω => -Real.sign (n ω : ℝ)) μ :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have hs2 : Integrable (fun ω => (-Real.sign (n ω : ℝ)) ^ 2) μ :=
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hb ω))
  have S := stair_setup hg.le hn hN hs hs2
  have hset : MeasurableSet {ω | n ω ≠ 0} := (hn (measurableSet_singleton 0)).compl
  have hle : ∫ ω, V77Jump.dR (stair gbar) (n ω : ℝ) (-Real.sign (n ω)) ∂μ ≤
      -(gbar * μ.real {ω | n ω ≠ 0}) := by
    have e : ∫ ω, {ω | n ω ≠ 0}.indicator (fun _ => -gbar) ω ∂μ =
        -(gbar * μ.real {ω | n ω ≠ 0}) := by
      rw [integral_indicator_const _ hset, smul_eq_mul]; ring
    rw [← e]
    refine integral_mono S.dR_integrable ((integrable_const _).indicator hset) fun ω => ?_
    show V77Jump.dR (stair gbar) (n ω : ℝ) (-Real.sign (n ω)) ≤ _
    rw [stair_dR]
    rcases lt_trichotomy (n ω) 0 with h | h | h
    · have h' : (n ω : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      rw [indicator_of_mem (show ω ∈ {ω | n ω ≠ 0} from h.ne), Real.sign_of_neg (by linarith)]
      norm_num
      nlinarith
    · rw [indicator_of_notMem (by simp [h])]; simp [h]
    · have h' : (1 : ℝ) ≤ n ω := by exact_mod_cast h
      rw [indicator_of_mem (show ω ∈ {ω | n ω ≠ 0} from h.ne'), Real.sign_of_pos (by linarith)]
      norm_num
      nlinarith
  exact ⟨_, S.right_deriv, hle, hle.trans_lt (by have := mul_pos hg hp; linarith)⟩

end stair

end V77Audit

#print axioms V77Audit.cheap_deriv
#print axioms V77Audit.lock_iff
#print axioms V77Audit.least_distortion
#print axioms V77Audit.lock_ineq
#print axioms V77Audit.quad_lock_iff
#print axioms V77Audit.quad_implies_strict
#print axioms V77Audit.conservation_equiv
#print axioms V77Audit.corners
#print axioms V77Audit.window_iff
#print axioms V77Audit.demand_tail
#print axioms V77Audit.ratio_tendsto_zero
#print axioms V77Audit.unaudited_little_o
#print axioms V77Audit.audit_never_better
#print axioms V77Audit.stair_convex
#print axioms V77Audit.stair_marginal
#print axioms V77Audit.stair_alone
#print axioms V77Audit.stair_charge_ge
#print axioms V77Audit.orth_of_condExp
#print axioms V77Audit.stair_sign_twin
#print axioms V77Audit.stair_large
