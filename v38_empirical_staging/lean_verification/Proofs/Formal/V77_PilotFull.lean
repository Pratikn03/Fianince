import Proofs.Formal.V77_HaltSample
import Proofs.Formal.V77_UnitRate
import Proofs.Formal.V77_LagCoefGeneral

/-!
# Online Supplement Theorem `thm:pilot_full` (What a pilot reveals), parts (i)-(iii)

The population is `M_R + M_S`; the restriction halts `M_R` and leaves `M_S`.  Tap records are `k_m` plus independent
`N(0, σ²)` noise; passive records are stationary records of the pricing error, whatever their joint law.

* `before_pilot` (i): the matched pair of `V77_HaltSample`, now also for tap records.
* `taps_split`, `effect_eq`, `effect_resets`, `effect_passive` (ii).
* `composition_resets`, `composition_passive`, `one_group_resets` (iii).

Part (iv) is in `V77_PilotRepricingFull`.

Differences from print.
* (i) The pair contains the Gauss rule and the statement is for spacing below some `Δ₀`, as in `V77_HaltSample`.
* (iii) "Compact class" is: weights at least `ω > 0`, total weight at most `W`, memories in `[0, 1]`, distances at least
  `ϑ Δ`.  Recovery is up to `ε Δ` in memory and `ε` in weight, after matching the groups.
* (iii) For resets the order is as printed.  For passive records the proof needs a factor `log²(1/Δ)`, which the print
  does not mention.
-/

namespace V77Pilot

open Finset MeasureTheory ProbabilityTheory V77Price V77Target V77Cost V77GaussRadau V77Halt V77Passive V77Lags
open scoped NNReal ENNReal

/-! ## (i) Before the pilot -/

theorem before_pilot {K : ℕ} (hK : 2 ≤ K) :
    ∃ w s w' s' : Fin K → ℝ, Matched K w s w' s' ∧ (IsGauss K w s ∨ IsGauss K w' s') ∧
      ∀ c W a κ : ℝ, 0 < c → c < 1 → 0 < W → 0 ≤ a → 0 < κ → a + κ * W / (1 - c) < 1 →
      ∃ Δ₀ > 0, ∃ g > 0, ∃ γ > 0, ∀ Δ, 0 < Δ → Δ < Δ₀ →
      let M₁ := pop W c Δ w s
      let M₂ := pop W c Δ w' s'
      Admissible a κ M₁ ∧ Admissible a κ M₂ ∧ M₁.support.card = K ∧ M₂.support.card = K ∧
      (∃ r, IsLargest M₁ r) ∧ (∃ r, IsLargest M₂ r) ∧
      ∀ r₁ r₂, IsLargest M₁ r₁ → IsLargest M₂ r₂ →
        haltBudget a κ M₂ r₂ + g ≤ haltBudget a κ M₁ r₁ ∧
        ∀ sbar, haltBudget a κ M₂ r₂ < sbar → sbar < haltBudget a κ M₁ r₁ → sbar < 1 ∧
          (∀ (σ : ℝ), 0 < σ → ∀ (N L : ℕ) (E : Set (Fin N × Fin L → ℝ)), MeasurableSet E →
            (resetLaw N L (kern M₁) σ).real E ≤ 1 / 4 → (resetLaw N L (kern M₂) σ).real Eᶜ ≤ 1 / 4 →
            γ * σ ^ 2 / Δ ^ (4 * K - 2) ≤ N) ∧
          (∀ (v : ℝ≥0), v ≠ 0 → ∀ (T : ℕ) (E : Set (Fin T → ℝ)), MeasurableSet E →
            (passiveLaw (coef a κ M₁) v T).real E ≤ 1 / 4 →
            (passiveLaw (coef a κ M₂) v T).real Eᶜ ≤ 1 / 4 → γ / Δ ^ (4 * K - 2) ≤ T) := by
  obtain ⟨w, s, w', s', hm, hG, H⟩ := halt_sample_size hK
  refine ⟨w, s, w', s', hm, hG, fun c W a κ hc hc1 hW ha hκ hs => ?_⟩
  obtain ⟨Δ₀, hΔ₀, g, hg, γ, hγ, H⟩ := H c W a κ hc hc1 hW ha hκ hs
  have hu : 0 < (1 - c) / 2 := by linarith
  set D := 2 * W * (1 / ((1 - c) / 2) ^ (2 * K)) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨min Δ₀ ((1 - c) / 2), lt_min hΔ₀ hu, g, hg, min γ (1 / D ^ 2), by positivity, fun Δ hΔ hΔ1 => ?_⟩
  obtain ⟨d1, d2⟩ := lt_min_iff.1 hΔ1
  obtain ⟨A1, A2, c1, c2, l1, l2, H⟩ := H Δ hΔ d1
  refine ⟨A1, A2, c1, c2, l1, l2, fun r₁ r₂ h₁ h₂ => ⟨(H r₁ r₂ h₁ h₂).1, fun sbar b1 b2 => ?_⟩⟩
  obtain ⟨b3, -, hp⟩ := (H r₁ r₂ h₁ h₂).2 sbar b1 b2
  have hΔp : 0 < Δ ^ (4 * K - 2) := by positivity
  refine ⟨b3, fun σ hσ N L E hE e0 e1 => ?_, fun v hv T E hE e0 e1 => le_trans ?_ (hp v hv T E hE e0 e1)⟩
  · have h2 := reset_two_point hσ hE e0 e1
    have hker : ∀ N, ∑ m ∈ range N, |kern (pop W c Δ w s) m - kern (pop W c Δ w' s') m| ≤ D * Δ ^ (2 * K - 1) :=
      fun N => by
        refine (kern_gap_l1 hm.rule hm.rule' hW.le hc.le hΔ.le (by linarith) hm.mom N).trans ?_
        rw [show 2 * K - 1 + 1 = 2 * K by omega, hD]
        have : 1 / (1 - (c + Δ)) ^ (2 * K) ≤ 1 / ((1 - c) / 2) ^ (2 * K) :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hu.le (by linarith) _)
        calc _ ≤ 2 * W * Δ ^ (2 * K - 1) * (1 / ((1 - c) / 2) ^ (2 * K)) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
    have h3 := sq_sum_le_of_l1 hker L
    have hpow : (Δ ^ (2 * K - 1)) ^ 2 = Δ ^ (4 * K - 2) := by rw [← pow_mul]; congr 1; omega
    rw [mul_pow, hpow] at h3
    have h4 : σ ^ 2 ≤ N * (D ^ 2 * Δ ^ (4 * K - 2)) := by
      refine h2.le.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h3) (Nat.cast_nonneg N))
      exact sum_congr rfl fun t _ => by ring
    rw [div_le_iff₀ hΔp]
    calc _ ≤ 1 / D ^ 2 * σ ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg σ)
      _ ≤ 1 / D ^ 2 * (N * (D ^ 2 * Δ ^ (4 * K - 2))) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by field_simp
  · exact div_le_div_of_nonneg_right (min_le_left _ _) hΔp.le

/-! ## (ii) The effect -/

lemma kern_add (M N : ℝ →₀ ℝ) (m : ℕ) : kern (M + N) m = kern M m + kern N m := by
  unfold kern
  exact Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by ring

/-- The taps before minus the taps during the pilot are the moments of `M_R`. -/
theorem taps_split (MR MS : ℝ →₀ ℝ) (m : ℕ) : kern (MR + MS) m - kern MS m = MR.sum fun r w => w * r ^ m := by
  rw [kern_add, add_sub_cancel_right]; rfl

/-- The budget effect. -/
noncomputable def effect (κ : ℝ) (MR : ℝ →₀ ℝ) : ℝ := κ * MR.sum fun r w => w / (1 - r)

theorem effect_eq (a κ : ℝ) (MR MS : ℝ →₀ ℝ) : budget a κ (MR + MS) - budget a κ MS = effect κ MR := by
  unfold budget effect
  rw [Finsupp.sum_add_index' (h := fun r w => w / (1 - r)) (fun _ => by simp) fun _ _ _ => by ring]; ring

lemma effect_tail {κ rbar Wbar : ℝ} (hκ : 0 ≤ κ) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) {M : ℝ →₀ ℝ} (hw : ∀ r, 0 ≤ M r)
    (hr : ∀ r ∈ M.support, 0 ≤ r ∧ r ≤ rbar) (hW : (M.sum fun _ w => w) ≤ Wbar) (L : ℕ) :
    |effect κ M - κ * ∑ m ∈ range L, kern M m| ≤ κ * (Wbar / (1 - rbar)) * rbar ^ L := by
  have e : effect κ M - κ * ∑ m ∈ range L, kern M m = κ * ∑ r ∈ M.support, M r * (r ^ L / (1 - r)) := by
    unfold effect kern Finsupp.sum
    rw [sum_comm, ← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun r hr' => ?_
    have h1 : 1 - r ≠ 0 := by linarith [(hr r hr').2]
    have h2 : r - 1 ≠ 0 := by intro h; exact h1 (by linarith)
    rw [← mul_sum, geom_sum_eq (fun h => h2 (by linarith))]
    field_simp; ring
  rw [e, abs_mul, abs_of_nonneg hκ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  rw [abs_of_nonneg (sum_nonneg fun r hr' => mul_nonneg (hw r)
    (div_nonneg (pow_nonneg (hr r hr').1 _) (by linarith [(hr r hr').2])))]
  unfold Finsupp.sum at hW
  calc _ ≤ ∑ r ∈ M.support, M r * (rbar ^ L / (1 - rbar)) := sum_le_sum fun r hr' => by
        obtain ⟨a, b⟩ := hr r hr'
        exact mul_le_mul_of_nonneg_left (div_le_div₀ (pow_nonneg (a.trans b) _) (pow_le_pow_left₀ a b L)
          (by linarith) (by linarith)) (hw r)
    _ = (∑ r ∈ M.support, M r) * (rbar ^ L / (1 - rbar)) := by rw [sum_mul]
    _ ≤ Wbar * (rbar ^ L / (1 - rbar)) :=
        mul_le_mul_of_nonneg_right hW (div_nonneg (pow_nonneg hr0 _) (by linarith))
    _ = _ := by ring

section noise
variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- Independent `N(0, σ²)` errors, indexed by regime (`true` before, `false` during), record and tap. -/
structure Noise (Pr : Measure Ω) (σ : ℝ) (e : Bool × ℕ × ℕ → Ω → ℝ) : Prop where
  indep : iIndepFun e Pr
  meas : ∀ i, Measurable (e i)
  law : ∀ i, Pr.map (e i) = gaussianReal 0 (σ ^ 2).toNNReal

/-- Average over `N` records of tap `m` in regime `b`, when the taps are `k b`. -/
noncomputable def avg (k : Bool → ℕ → ℝ) (e : Bool × ℕ × ℕ → Ω → ℝ) (N : ℕ) (b : Bool) (m : ℕ) (ω : Ω) : ℝ :=
  (∑ n ∈ range N, (k b m + e (b, n, m) ω)) / N

omit [MeasurableSpace Ω] in
lemma avg_sub (k : Bool → ℕ → ℝ) (e : Bool × ℕ × ℕ → Ω → ℝ) {N : ℕ} (hN : 1 ≤ N) (b : Bool) (m : ℕ) (ω : Ω) :
    avg k e N b m ω - k b m = (∑ n ∈ range N, e (b, n, m) ω) / N := by
  have : (N : ℝ) ≠ 0 := by positivity
  unfold avg; rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; field_simp; ring

/-- Estimated budget effect from the first `L` taps. -/
noncomputable def effHat (κ : ℝ) (k : Bool → ℕ → ℝ) (e : Bool × ℕ × ℕ → Ω → ℝ) (N L : ℕ) (ω : Ω) : ℝ :=
  κ * ∑ m ∈ range L, (avg k e N true m ω - avg k e N false m ω)

/-- **(ii), resets.**  `N₀ = N₁ = N`.  `C` depends on `r̄` only and `ε₀` on `(r̄, κ, W̄)`; the number and the spacing of the
groups do not enter. -/
theorem effect_resets {κ rbar Wbar : ℝ} (hκ : 0 < κ) (hr0 : 0 < rbar) (hr1 : rbar < 1) (hW : 0 < Wbar) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ L : ℕ, ∀ β, 0 < β → β ≤ 1 → ∀ σ, 0 < σ → ∀ N : ℕ, 1 ≤ N →
      C * (σ ^ 2 * κ ^ 2 * (1 / ε ^ 2) * Real.log (1 / ε) * Real.log (1 / β)) ≤ N →
      ∀ MR MS : ℝ →₀ ℝ, (∀ r, 0 ≤ MR r) → (∀ r ∈ MR.support, 0 ≤ r ∧ r ≤ rbar) → (MR.sum fun _ w => w) ≤ Wbar →
      ∀ e : Bool × ℕ × ℕ → Ω → ℝ, Noise Pr σ e →
        Pr.real {ω | ε < |effHat κ (fun b => if b then kern (MR + MS) else kern MS) e N L ω - effect κ MR|} ≤ β := by
  classical
  set l := -Real.log rbar with hl
  have hl0 : 0 < l := by rw [hl]; exact neg_pos.2 (Real.log_neg hr0 hr1)
  have h1r : 0 < 1 - rbar := by linarith
  set Q := κ * (Wbar / (1 - rbar)) with hQ
  have hQ0 : 0 < Q := by positivity
  set C₁ := 2 / l + 2 with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨16 * C₁, min (Real.exp (-1)) (1 / (2 * Q)), by positivity, by positivity, fun ε hε hε0 => ?_⟩
  have hεe : ε ≤ Real.exp (-1) := hε0.trans (min_le_left _ _)
  have hεQ : ε * (2 * Q) ≤ 1 := by
    have := hε0.trans (min_le_right _ _); rwa [le_div_iff₀ (by positivity)] at this
  have hlog : 1 ≤ Real.log (1 / ε) := by
    rw [one_div, Real.log_inv, le_neg, ← Real.log_exp (-1)]
    exact Real.log_le_log hε hεe
  set lg := Real.log (1 / ε) with hlg
  set L := ⌈2 * lg / l⌉₊ + 1 with hLdef
  have eL : (L : ℝ) = ⌈2 * lg / l⌉₊ + 1 := by rw [hLdef]; push_cast; rfl
  have hLlo : 2 * lg / l ≤ L := by rw [eL]; have := Nat.le_ceil (2 * lg / l); linarith
  have hLhi : (L : ℝ) ≤ C₁ * lg := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 2 * lg / l by positivity)).le
    rw [eL, hC₁, add_mul, div_mul_eq_mul_div]; linarith
  have hL0 : (0 : ℝ) < L := by rw [eL]; positivity
  have hrL : rbar ^ L ≤ ε ^ 2 := by
    have h1 : rbar ^ L = Real.exp (-(l * L)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr0, hl]; congr 1; ring
    have h2 : ε ^ 2 = Real.exp (-(2 * lg)) := by
      rw [hlg, one_div, Real.log_inv, show -(2 * -Real.log ε) = Real.log ε + Real.log ε by ring, Real.exp_add,
        Real.exp_log hε, sq]
    rw [h1, h2]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_iff₀ hl0] at hLlo; linarith
  refine ⟨L, fun β hβ hβ1 σ hσ N hN hNC MR MS hw hr hWM e he => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set k : Bool → ℕ → ℝ := fun b => if b then kern (MR + MS) else kern MS with hk
  let s : Finset (Bool × ℕ × ℕ) := univ ×ˢ (range N ×ˢ range L)
  have hcard : (s.card : ℝ) = 2 * (N * L) := by simp [s, card_product]
  set t := N * ε / (2 * κ) with ht
  have ht0 : 0 < t := by positivity
  have tail := V77KinkGroups.signed_tail hσ he.indep he.meas he.law (fun i => i.1) s
    (by have : (0 : ℝ) < s.card := by rw [hcard]; positivity
        exact_mod_cast this) ht0.le
  have hsum : ∀ ω, ∑ i ∈ s, (if i.1 = true then 1 else -1) * e i ω =
      N * ∑ m ∈ range L, ((avg k e N true m ω - k true m) - (avg k e N false m ω - k false m)) := fun ω => by
    simp only [avg_sub k e hN, s, sum_product, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, one_mul]
    rw [mul_sum, sum_comm, sum_comm (s := range N) (t := range L) (f := fun n m => -1 * e (false, n, m) ω),
      ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [← mul_sum]; field_simp; ring
  have hsub : {ω | ε < |effHat κ k e N L ω - effect κ MR|} ⊆
      {ω | t ≤ |∑ i ∈ s, (if i.1 = true then 1 else -1) * e i ω|} := by
    intro ω hω
    have hω' : ε < |effHat κ k e N L ω - effect κ MR| := hω
    show t ≤ _
    rw [hsum]
    set Z := ∑ m ∈ range L, ((avg k e N true m ω - k true m) - (avg k e N false m ω - k false m)) with hZ
    have e1 : effHat κ k e N L ω - effect κ MR = κ * Z - (effect κ MR - κ * ∑ m ∈ range L, kern MR m) := by
      have h3 : Z = ∑ m ∈ range L, (avg k e N true m ω - avg k e N false m ω) - ∑ m ∈ range L, kern MR m := by
        rw [hZ, ← sum_sub_distrib]
        refine sum_congr rfl fun m _ => ?_
        simp only [hk, ite_true, Bool.false_eq_true, ite_false, kern_add]; ring
      rw [h3]; unfold effHat; ring
    have h4 := effect_tail hκ.le hr0.le hr1 hw hr hWM L
    have h5 : Q * rbar ^ L ≤ ε / 2 := by
      calc _ ≤ Q * ε ^ 2 := mul_le_mul_of_nonneg_left hrL hQ0.le
        _ = ε * (2 * Q) * ε / 2 := by ring
        _ ≤ 1 * ε / 2 := by gcongr
        _ = _ := by ring
    have h6 : ε / 2 < κ * |Z| := by
      rw [e1] at hω'
      have h7 := abs_sub (κ * Z) (effect κ MR - κ * ∑ m ∈ range L, kern MR m)
      rw [abs_mul κ Z, abs_of_pos hκ] at h7
      linarith
    rw [abs_mul, abs_of_pos hN0, ht, div_le_iff₀ (by positivity)]
    nlinarith
  refine (measureReal_mono hsub).trans (tail.trans ?_)
  have hlb : 0 ≤ Real.log (1 / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  have e2 : -t ^ 2 / (2 * (s.card * σ ^ 2)) = -(N * ε ^ 2 / (16 * κ ^ 2 * L * σ ^ 2)) := by
    rw [hcard, ht]; field_simp; ring
  have h8 : Real.log (1 / β) ≤ N * ε ^ 2 / (16 * κ ^ 2 * L * σ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h9 : 16 * C₁ * (σ ^ 2 * κ ^ 2 * (1 / ε ^ 2) * lg * Real.log (1 / β)) * ε ^ 2 ≤ N * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hNC (sq_nonneg _)
    refine le_trans ?_ h9
    calc _ = 16 * κ ^ 2 * σ ^ 2 * Real.log (1 / β) * L := by ring
      _ ≤ 16 * κ ^ 2 * σ ^ 2 * Real.log (1 / β) * (C₁ * lg) := by gcongr
      _ = _ := by field_simp
  rw [e2]
  calc _ ≤ Real.exp (-Real.log (1 / β)) := Real.exp_le_exp.2 (neg_le_neg h8)
    _ = β := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hβ]

/-- The retained population is again stable. -/
lemma retained {a κ : ℝ} {MR MS : ℝ →₀ ℝ} (h : Admissible a κ (MR + MS)) (hR : ∀ r, 0 ≤ MR r) (hS : ∀ r, 0 ≤ MS r) :
    (∀ r ∈ MR.support, r ∈ (MR + MS).support) ∧ (∀ r ∈ MS.support, r ∈ (MR + MS).support) ∧
      Admissible a κ MS ∧ budget a κ MS ≤ budget a κ (MR + MS) := by
  have s1 : ∀ r ∈ MR.support, r ∈ (MR + MS).support := fun r hr => by
    rw [Finsupp.mem_support_iff] at hr ⊢
    have := lt_of_le_of_ne (hR r) (Ne.symm hr)
    exact (add_pos_of_pos_of_nonneg this (hS r)).ne'
  have s2 : ∀ r ∈ MS.support, r ∈ (MR + MS).support := fun r hr => by
    rw [Finsupp.mem_support_iff] at hr ⊢
    have := lt_of_le_of_ne (hS r) (Ne.symm hr)
    exact (add_pos_of_nonneg_of_pos (hR r) this).ne'
  have hb : budget a κ MS ≤ budget a κ (MR + MS) := by
    have h1 := effect_eq a κ MR MS
    have h2 : 0 ≤ effect κ MR := mul_nonneg h.κ_pos.le
      (sum_nonneg fun r hr => div_nonneg (hR r) (by linarith [(h.rate r (s1 r hr)).2]))
    linarith
  exact ⟨s1, s2, ⟨h.a_nonneg, h.κ_pos, fun r hr => h.rate r (s2 r hr), hS, hb.trans_lt h.stable⟩, hb⟩

omit [IsProbabilityMeasure Pr] in
lemma of_law {T : ℕ} {X : Ω → Fin T → ℝ} (hX : Measurable X) {μ : Measure (Fin T → ℝ)} (h : Pr.map X = μ)
    {p : (Fin T → ℝ) → Prop} {b : ℝ≥0∞} (hp : μ {x | ¬ p x} ≤ b) : Pr {ω | ¬ p (X ω)} ≤ b := by
  rw [← h] at hp
  exact (Measure.le_map_apply hX.aemeasurable {x | ¬ p x}).trans hp

omit [IsProbabilityMeasure Pr] in
/-- Two events of probability at most `2β`. -/
lemma two_bad {p q r : Ω → Prop} {β : ℝ} (hβ : 0 ≤ β) (hp : Pr {ω | ¬ p ω} ≤ ENNReal.ofReal (2 * β))
    (hq : Pr {ω | ¬ q ω} ≤ ENNReal.ofReal (2 * β)) (h : ∀ ω, p ω → q ω → r ω) :
    Pr {ω | ¬ r ω} ≤ ENNReal.ofReal (4 * β) := by
  calc _ ≤ Pr ({ω | ¬ p ω} ∪ {ω | ¬ q ω}) := measure_mono fun ω hω => by
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
        exact hω (h ω hcon.1 hcon.2)
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * β) + ENNReal.ofReal (2 * β) := add_le_add hp hq
    _ = _ := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

omit [IsProbabilityMeasure Pr] in
/-- **(ii), passive records.**  One stationary record per regime, of lengths `T₀, T₁ ≥ C ε⁻² β⁻¹ log²(1/ε)`, with any joint
law: the difference of the two budget estimates is within `ε` of the effect with probability at least `1 - 4β`. -/
theorem effect_passive {κ rbar Wbar m : ℝ} (hκ : 0 < κ) (hr0 : 0 < rbar) (hr1 : rbar < 1) (hW : 0 < Wbar)
    (hm : 0 < m) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ L : ℕ, ∀ β, 0 < β → β ≤ 1 → ∀ T₀ T₁ : ℕ,
      C * (1 / ε ^ 2) * (1 / β) * Real.log (1 / ε) ^ 2 ≤ T₀ → C * (1 / ε ^ 2) * (1 / β) * Real.log (1 / ε) ^ 2 ≤ T₁ →
      ∀ (a : ℝ) (MR MS : ℝ →₀ ℝ), Admissible a κ (MR + MS) → (∀ r, 0 ≤ MR r) → (∀ r, 0 ≤ MS r) →
      (∀ r ∈ (MR + MS).support, r ≤ rbar) → ((MR + MS).sum fun _ w => w) ≤ Wbar → budget a κ (MR + MS) ≤ 1 - m →
      ∀ v : ℝ≥0, v ≠ 0 → ∀ (X₀ : Ω → Fin T₀ → ℝ) (X₁ : Ω → Fin T₁ → ℝ), Measurable X₀ → Measurable X₁ →
      Pr.map X₀ = passiveLaw (coef a κ (MR + MS)) v T₀ → Pr.map X₁ = passiveLaw (coef a κ MS) v T₁ →
        Pr {ω | ¬ |budgetHat L T₀ (X₀ ω) - budgetHat L T₁ (X₁ ω) - effect κ MR| ≤ ε} ≤ ENNReal.ofReal (4 * β) := by
  have h1r : 0 < 1 - rbar := by linarith
  obtain ⟨C, ε₀, hC, hε₀, hεe, H⟩ := coef_len hm hr0 hr1 (Q := κ * Wbar / (1 - rbar)) (by positivity)
  refine ⟨16 * C, min ε₀ (1 / 2), by positivity, by positivity, fun ε hε hε1 => ⟨lagsE rbar (ε / 2), ?_⟩⟩
  intro β hβ hβ1 T₀ T₁ hT₀ hT₁ a MR MS hA hR hS hr hWM hb v hv X₀ X₁ m₀ m₁ l₀ l₁
  obtain ⟨s1, s2, hAS, hbS⟩ := retained hA hR hS
  have hWS : (MS.sum fun _ w => w) ≤ Wbar := by
    have h1 : (MR + MS).sum (fun _ w => w) = MR.sum (fun _ w => w) + MS.sum fun _ w => w :=
      Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl
    have h2 : 0 ≤ MR.sum fun _ w => w := sum_nonneg fun r _ => hR r
    linarith
  have hlen : ∀ T : ℕ, 16 * C * (1 / ε ^ 2) * (1 / β) * Real.log (1 / ε) ^ 2 ≤ T →
      C * (1 / (ε / 2) ^ 2) * (1 / β) * Real.log (1 / (ε / 2)) ^ 2 ≤ T := fun T hT => by
    refine le_trans ?_ hT
    have h1 : Real.log (1 / (ε / 2)) ≤ 2 * Real.log (1 / ε) := by
      rw [show 2 * Real.log (1 / ε) = Real.log ((1 / ε) ^ 2) by rw [Real.log_pow]; norm_num]
      refine Real.log_le_log (by positivity) ?_
      have h2 : ε ≤ 1 / 2 := hε1.trans (min_le_right _ _)
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : 0 ≤ Real.log (1 / (ε / 2)) := Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]; linarith [hε1.trans (min_le_right _ _)])
    have h3 := pow_le_pow_left₀ h2 h1 2
    calc _ ≤ C * (1 / (ε / 2) ^ 2) * (1 / β) * (2 * Real.log (1 / ε)) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  have hε2 : ε / 2 ≤ ε₀ := by linarith [hε1.trans (min_le_left _ _)]
  have b₀ := of_law m₀ l₀ (H (ε / 2) (by positivity) hε2 β hβ hβ1 T₀ (hlen T₀ hT₀) _ _
    (inClass_coef hA hr0 hr1 hr hWM hb) v hv)
  have b₁ := of_law m₁ l₁ (H (ε / 2) (by positivity) hε2 β hβ hβ1 T₁ (hlen T₁ hT₁) _ _
    (inClass_coef hAS hr0 hr1 (fun r h => hr r (s2 r h)) hWS (hbS.trans hb)) v hv)
  refine two_bad hβ.le b₀ b₁ fun ω h₀ h₁ => ?_
  rw [← effect_eq a κ MR MS]
  have := abs_sub (budgetHat (lagsE rbar (ε / 2)) T₀ (X₀ ω) - budget a κ (MR + MS))
    (budgetHat (lagsE rbar (ε / 2)) T₁ (X₁ ω) - budget a κ MS)
  calc _ = |budgetHat (lagsE rbar (ε / 2)) T₀ (X₀ ω) - budget a κ (MR + MS) -
        (budgetHat (lagsE rbar (ε / 2)) T₁ (X₁ ω) - budget a κ MS)| := by congr 1; ring
    _ ≤ _ := by linarith [h₀.2, h₁.2]

end noise

/-! ## (iii) Composition across the cut -/

/-- `K` groups `(r, w)`: weights at least `ω`, total at most `W`, memories in `[0,1]`, at distance at least `ϑ Δ`. -/
structure Sep (K : ℕ) (om W th Δ : ℝ) (p : (Fin K → ℝ) × (Fin K → ℝ)) : Prop where
  rate : ∀ i, 0 ≤ p.1 i ∧ p.1 i ≤ 1
  weight : ∀ i, om ≤ p.2 i
  total : ∑ i, p.2 i ≤ W
  apart : ∀ i j, i ≠ j → th * Δ ≤ |p.1 i - p.1 j|

/-- Moment of order `j`. -/
def mom {K : ℕ} (p : (Fin K → ℝ) × (Fin K → ℝ)) (j : ℕ) : ℝ := ∑ i, p.2 i * p.1 i ^ j

lemma kern_groups {K : ℕ} (p : (Fin K → ℝ) × (Fin K → ℝ)) (j : ℕ) : kern (ofGroups p.2 p.1) j = mom p j :=
  sum_ofGroups p.2 p.1 fun r => r ^ j

/-- `q` matches `p`, group by group, up to `ε Δ` in memory and `ε` in weight. -/
def Near {K : ℕ} (ε Δ : ℝ) (q p : (Fin K → ℝ) × (Fin K → ℝ)) : Prop :=
  ∃ π : Equiv.Perm (Fin K), ∀ i, |q.1 (π i) - p.1 i| ≤ ε * Δ ∧ |q.2 (π i) - p.2 i| ≤ ε

/-- Triangular test function at `c`. -/
lemma adm_tent {h : ℝ} (h1 : h ≤ 1) (c : ℝ) : V77Unit.Adm fun x => max (h - |x - c|) 0 := by
  constructor
  · intro x
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [abs_nonneg (x - c)]) zero_le_one
  · intro x y
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show h - |x - c| - (h - |y - c|) = |y - c| - |x - c| by ring]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [show y - c - (x - c) = -(x - y) by ring, abs_neg]

/-- One half of the matching: an atom of `p` has an atom of `q` near it. -/
lemma half_match {K : ℕ} {om W th Δ h t : ℝ} (hom : 0 < om) (hh0 : 0 < h) (hh1 : h ≤ 1) (hth : 2 * h ≤ th * Δ)
    {p q : (Fin K → ℝ) × (Fin K → ℝ)} (hp : Sep K om W th Δ p) (hq : Sep K om W th Δ q)
    (hrho : V77Unit.rho (V77Unit.atoms p.1 p.2) (V77Unit.atoms q.1 q.2) ≤ t) (ht : t < om * h) (i : Fin K) :
    ∃ j, |q.1 j - p.1 i| < h ∧ p.2 i * h ≤ q.2 j * (h - |q.1 j - p.1 i|) + t := by
  have pw : ∀ i, 0 ≤ p.2 i := fun i => hom.le.trans (hp.weight i)
  have qw : ∀ i, 0 ≤ q.2 i := fun i => hom.le.trans (hq.weight i)
  have key := (V77Unit.le_rho ⟨p.1, p.2, hp.rate, pw, hp.total, rfl⟩ ⟨q.1, q.2, hq.rate, qw, hq.total, rfl⟩
    (adm_tent hh1 (p.1 i))).trans hrho
  rw [V77Unit.integral_atoms pw, V77Unit.integral_atoms qw] at key
  have h1 : p.2 i * h ≤ ∑ k, p.2 k * max (h - |p.1 k - p.1 i|) 0 := by
    have := single_le_sum (f := fun k => p.2 k * max (h - |p.1 k - p.1 i|) 0)
      (fun k _ => mul_nonneg (pw k) (le_max_right _ _)) (mem_univ i)
    simpa [hh0.le] using this
  have h2 : om * h ≤ p.2 i * h := mul_le_mul_of_nonneg_right (hp.weight i) hh0.le
  have hex : ∃ j, |q.1 j - p.1 i| < h := by
    by_contra hcon
    push Not at hcon
    have : ∑ k, q.2 k * max (h - |q.1 k - p.1 i|) 0 = 0 := sum_eq_zero fun k _ => by
      rw [max_eq_right (by linarith [hcon k]), mul_zero]
    rw [this] at key; linarith
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, hj, ?_⟩
  have h3 : ∑ k, q.2 k * max (h - |q.1 k - p.1 i|) 0 = q.2 j * (h - |q.1 j - p.1 i|) := by
    rw [sum_eq_single j, max_eq_left (by linarith)]
    · intro k _ hkj
      have h4 := hq.apart k j hkj
      have h5 : |q.1 k - q.1 j| ≤ |q.1 k - p.1 i| + |q.1 j - p.1 i| := by
        rw [abs_sub_comm (q.1 j)]; exact abs_sub_le _ _ _
      rw [max_eq_right (by linarith), mul_zero]
    · simp
  rw [h3] at key; linarith

/-- Close in the bounded-Lipschitz distance, hence matched. -/
lemma near_of_rho {K : ℕ} {om W th Δ h t ε : ℝ} (hom : 0 < om) (hh0 : 0 < h) (hh1 : h ≤ 1) (hth : 2 * h ≤ th * Δ)
    {p q : (Fin K → ℝ) × (Fin K → ℝ)} (hp : Sep K om W th Δ p) (hq : Sep K om W th Δ q)
    (hpq : V77Unit.rho (V77Unit.atoms p.1 p.2) (V77Unit.atoms q.1 q.2) ≤ t)
    (hqp : V77Unit.rho (V77Unit.atoms q.1 q.2) (V77Unit.atoms p.1 p.2) ≤ t) (ht : t < om * h)
    (t1 : t ≤ om * (ε * Δ)) (t2 : t ≤ ε * h) : Near ε Δ q p := by
  choose f f1 f2 using half_match hom hh0 hh1 hth hp hq hpq ht
  choose g g1 g2 using half_match hom hh0 hh1 hth hq hp hqp ht
  have hgf : ∀ i, g (f i) = i := fun i => by
    by_contra hne
    have h1 := hp.apart _ _ hne
    have h2 : |p.1 (g (f i)) - p.1 i| ≤ |p.1 (g (f i)) - q.1 (f i)| + |q.1 (f i) - p.1 i| := abs_sub_le _ _ _
    linarith [g1 (f i), f1 i]
  have hinj : Function.Injective f := Function.LeftInverse.injective hgf
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun i => ?_⟩
  simp only [Equiv.ofBijective_apply]
  have a1 := f2 i
  have a2 := g2 (f i)
  rw [hgf, abs_sub_comm (p.1 i)] at a2
  set d := |q.1 (f i) - p.1 i|
  have hd : 0 ≤ d := abs_nonneg _
  have w1 := hp.weight i
  have w2 := hq.weight (f i)
  constructor
  · have h3 : om * d ≤ om * (ε * Δ) := by
      have h4 := mul_le_mul_of_nonneg_right w1 hd
      have h5 := mul_le_mul_of_nonneg_right w2 hd
      nlinarith
    exact le_of_mul_le_mul_left h3 hom
  · have b1 : q.2 (f i) * d ≥ 0 := mul_nonneg (hom.le.trans w2) hd
    have b2 : p.2 i * d ≥ 0 := mul_nonneg (hom.le.trans w1) hd
    rw [abs_le]
    constructor
    · refine le_of_mul_le_mul_right ?_ hh0; nlinarith
    · refine le_of_mul_le_mul_right ?_ hh0; nlinarith

open Classical in
/-- The estimator: any member of the class whose first `2K` moments are within `η` of the estimated taps. -/
noncomputable def pick (K : ℕ) (om W th Δ η : ℝ) (kh : ℕ → ℝ) : (Fin K → ℝ) × (Fin K → ℝ) :=
  if h : ∃ q, Sep K om W th Δ q ∧ ∀ j < 2 * K, |mom q j - kh j| ≤ η then h.choose else (fun _ => 0, fun _ => 0)

/-- **Recovery from `2K` taps**, deterministic: tap errors of order `Δ^(2K-1)` suffice. -/
theorem recover {K : ℕ} (hK : 1 ≤ K) {om W th ε : ℝ} (hom : 0 < om) (hW : 0 < W) (hth : 0 < th) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ Δ, 0 < Δ → Δ ≤ 1 → ∀ p, Sep K om W th Δ p → ∀ kh : ℕ → ℝ,
      (∀ j < 2 * K, |kh j - mom p j| ≤ c * Δ ^ (2 * K - 1)) →
      Near ε Δ (pick K om W th Δ (c * Δ ^ (2 * K - 1)) kh) p := by
  set h₀ := min th 1 / 2 with hh₀
  have h₀pos : 0 < h₀ := by positivity
  have h₀le : h₀ ≤ 1 := by have := min_le_right th 1; rw [hh₀]; linarith
  have h₀th : 2 * h₀ ≤ th := by have := min_le_left th 1; rw [hh₀]; linarith
  have hC5 : 0 < V77Unit.C5 K W := by unfold V77Unit.C5; positivity
  set g := min (om * h₀ / 2) (min (om * ε) (ε * h₀)) with hg
  have hg0 : 0 < g := by positivity
  set b := min 1 (g / V77Unit.C5 K W) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := min_le_left _ _
  have hbg : V77Unit.C5 K W * b ≤ g := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (g / V77Unit.C5 K W)) hC5.le
    rwa [mul_div_cancel₀ _ hC5.ne'] at this
  have hp1 : b ^ (2 * K - 1) ≤ 1 := pow_le_one₀ hb0.le hb1
  refine ⟨b ^ (2 * K - 1) / 2, by positivity, by linarith, fun Δ hΔ hΔ1 p hp kh hkh => ?_⟩
  set η := b ^ (2 * K - 1) / 2 * Δ ^ (2 * K - 1) with hη
  have hex : ∃ q, Sep K om W th Δ q ∧ ∀ j < 2 * K, |mom q j - kh j| ≤ η :=
    ⟨p, hp, fun j hj => by rw [abs_sub_comm]; exact hkh j hj⟩
  obtain ⟨hq, hqm⟩ : Sep K om W th Δ (pick K om W th Δ η kh) ∧
      ∀ j < 2 * K, |mom (pick K om W th Δ η kh) j - kh j| ≤ η := by
    unfold pick; rw [dite_eq_left hex]; exact hex.choose_spec
  set q := pick K om W th Δ η kh
  have hbΔ : 0 < b * Δ := by positivity
  have hbΔ1 : b * Δ ≤ 1 := by nlinarith
  have pw : ∀ i, 0 ≤ p.2 i := fun i => hom.le.trans (hp.weight i)
  have qw : ∀ i, 0 ≤ q.2 i := fun i => hom.le.trans (hq.weight i)
  have cp : V77Unit.Cls K W 1 (V77Unit.atoms p.1 p.2) := ⟨p.1, p.2, hp.rate, pw, hp.total, rfl⟩
  have cq : V77Unit.Cls K W 1 (V77Unit.atoms q.1 q.2) := ⟨q.1, q.2, hq.rate, qw, hq.total, rfl⟩
  have hd : ∀ j < 2 * K, |mom p j - mom q j| ≤ (b * Δ) ^ (2 * K - 1) := fun j hj => by
    have h1 := abs_sub_le (mom p j) (kh j) (mom q j)
    have h2 := hkh j hj
    have h3 := hqm j hj
    rw [abs_sub_comm] at h2 h3
    rw [mul_pow]
    rw [hη] at h3
    linarith
  have hpow : ((b * Δ) ^ (2 * K - 1)) ^ (1 / (2 * K - 1 : ℝ)) = b * Δ := by
    have h1 : (2 * K - 1 : ℝ) = ((2 * K - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1, one_div]
    exact Real.pow_rpow_inv_natCast hbΔ.le (by omega)
  have mk : ∀ {μ ν : (Fin K → ℝ) × (Fin K → ℝ)}, (∀ i, 0 ≤ μ.2 i) → (∀ i, 0 ≤ ν.2 i) →
      V77Unit.Cls K W 1 (V77Unit.atoms μ.1 μ.2) → V77Unit.Cls K W 1 (V77Unit.atoms ν.1 ν.2) →
      (∀ j < 2 * K, |mom μ j - mom ν j| ≤ (b * Δ) ^ (2 * K - 1)) →
      V77Unit.rho (V77Unit.atoms μ.1 μ.2) (V77Unit.atoms ν.1 ν.2) ≤ g * Δ := fun {μ ν} h1 h2 c1 c2 h3 => by
    have := V77Unit.moments_to_measure hK c1 c2 (δ := (b * Δ) ^ (2 * K - 1)) (by positivity)
      (pow_le_one₀ hbΔ.le hbΔ1) fun j hj => by
        rw [V77Unit.integral_atoms h1, V77Unit.integral_atoms h2]; exact h3 j hj
    rw [hpow] at this
    calc _ ≤ _ := this
      _ = V77Unit.C5 K W * b * Δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbg hΔ.le
  have g1 : g ≤ om * h₀ / 2 := min_le_left _ _
  have g2 : g ≤ om * ε := (min_le_right _ _).trans (min_le_left _ _)
  have g3 : g ≤ ε * h₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hoh : 0 < om * h₀ := by positivity
  refine near_of_rho (h := h₀ * Δ) (t := g * Δ) hom (by positivity) (by nlinarith) ?_ hp hq (mk pw qw cp cq hd)
    (mk qw pw cq cp fun j hj => by rw [abs_sub_comm]; exact hd j hj) ?_ ?_ ?_
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₀th hΔ.le
  · rw [← mul_assoc]; exact mul_lt_mul_of_pos_right (by linarith) hΔ
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right g2 hΔ.le
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right g3 hΔ.le

/-- **Both sides at once**, deterministic.  `kh true`, `kh false` are estimated taps before and during the pilot. -/
theorem recover_both {KR KS : ℕ} (hKR : 1 ≤ KR) (hKS : 1 ≤ KS) {om W th ε : ℝ} (hom : 0 < om) (hW : 0 < W)
    (hth : 0 < th) (hε : 0 < ε) :
    ∃ cR cS c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ Δ, 0 < Δ → Δ ≤ 1 → ∀ pR pS, Sep KR om W th Δ pR → Sep KS om W th Δ pS →
      ∀ kh : Bool → ℕ → ℝ, (∀ j < 2 * max KR KS, |kh true j - (mom pR j + mom pS j)| ≤ c * Δ ^ (2 * max KR KS - 1)) →
      (∀ j < 2 * max KR KS, |kh false j - mom pS j| ≤ c * Δ ^ (2 * max KR KS - 1)) →
      Near ε Δ (pick KS om W th Δ (cS * Δ ^ (2 * KS - 1)) (kh false)) pS ∧
      Near ε Δ (pick KR om W th Δ (cR * Δ ^ (2 * KR - 1)) fun j => kh true j - kh false j) pR := by
  obtain ⟨cR, hR0, hR1, HR⟩ := recover hKR hom hW hth hε
  obtain ⟨cS, hS0, hS1, HS⟩ := recover hKS hom hW hth hε
  refine ⟨cR, cS, min cR cS / 2, by positivity, by linarith [min_le_left cR cS], fun Δ hΔ hΔ1 pR pS hpR hpS kh h1 h2 => ?_⟩
  set K := max KR KS
  have bR : Δ ^ (2 * K - 1) ≤ Δ ^ (2 * KR - 1) :=
    pow_le_pow_of_le_one hΔ.le hΔ1 (by have : KR ≤ K := le_max_left _ _
                                       omega)
  have bS : Δ ^ (2 * K - 1) ≤ Δ ^ (2 * KS - 1) :=
    pow_le_pow_of_le_one hΔ.le hΔ1 (by have : KS ≤ K := le_max_right _ _
                                       omega)
  have hP : 0 < Δ ^ (2 * K - 1) := by positivity
  have uR : min cR cS / 2 * Δ ^ (2 * K - 1) ≤ cR * Δ ^ (2 * KR - 1) / 2 := by
    have := mul_le_mul (min_le_left cR cS) bR hP.le hR0.le; linarith
  have uS : min cR cS / 2 * Δ ^ (2 * K - 1) ≤ cS * Δ ^ (2 * KS - 1) / 2 := by
    have := mul_le_mul (min_le_right cR cS) bS hP.le hS0.le; linarith
  have pS0 : 0 < cS * Δ ^ (2 * KS - 1) := by positivity
  refine ⟨HS Δ hΔ hΔ1 pS hpS _ fun j hj => ?_, HR Δ hΔ hΔ1 pR hpR _ fun j hj => ?_⟩
  · have hj' : j < 2 * K := lt_of_lt_of_le hj (by have : KS ≤ K := le_max_right _ _
                                                  omega)
    linarith [h2 j hj']
  · have hj' : j < 2 * K := lt_of_lt_of_le hj (by have : KR ≤ K := le_max_left _ _
                                                  omega)
    have h3 := abs_sub (kh true j - (mom pR j + mom pS j)) (kh false j - mom pS j)
    rw [show kh true j - (mom pR j + mom pS j) - (kh false j - mom pS j) = kh true j - kh false j - mom pR j by ring] at h3
    linarith [h1 j hj', h2 j hj']

section
variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- All `2J` tap averages are within `t` with probability at least `1 - β`. -/
lemma taps_good {σ : ℝ} (hσ : 0 < σ) {e : Bool × ℕ × ℕ → Ω → ℝ} (he : Noise Pr σ e) (k : Bool → ℕ → ℝ) {N J : ℕ}
    (hN : 1 ≤ N) (hJ : 1 ≤ J) {t β : ℝ} (ht : 0 < t) (hβ : 0 < β)
    (h : 2 * σ ^ 2 * Real.log (2 * J / β) / t ^ 2 ≤ N) :
    Pr.real {ω | ¬ ∀ b, ∀ m < J, |avg k e N b m ω - k b m| ≤ t} ≤ β := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have one : ∀ i : Bool × Fin J, Pr.real {ω | N * t ≤ |∑ n ∈ range N, e (i.1, n, (i.2 : ℕ)) ω|} ≤ β / (2 * J) := by
    rintro ⟨b, m⟩
    have h1 := V77KinkGroups.signed_tail hσ (he.indep.precomp (g := fun n : ℕ => (b, n, (m : ℕ)))
      fun x y hxy => by simpa using hxy) (fun n => he.meas _) (fun n => he.law _) (fun _ => true) (range N)
      (by rw [card_range]; omega) (t := N * t) (by positivity)
    simp only [ite_true, one_mul, card_range] at h1
    refine h1.trans ?_
    have h2 : Real.log (2 * J / β) ≤ N * t ^ 2 / (2 * σ ^ 2) := by
      rw [div_le_iff₀ (by positivity)] at h
      rw [le_div_iff₀ (by positivity)]; linarith
    calc _ = Real.exp (-(N * t ^ 2 / (2 * σ ^ 2))) := by congr 1; field_simp
      _ ≤ Real.exp (-Real.log (2 * J / β)) := Real.exp_le_exp.2 (neg_le_neg h2)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hsub : {ω | ¬ ∀ b, ∀ m < J, |avg k e N b m ω - k b m| ≤ t} ⊆
      ⋃ i : Bool × Fin J, {ω | N * t ≤ |∑ n ∈ range N, e (i.1, n, (i.2 : ℕ)) ω|} := by
    intro ω hω
    have hω' : ¬ ∀ b, ∀ m < J, |avg k e N b m ω - k b m| ≤ t := hω
    push Not at hω'
    obtain ⟨b, m, hm, h3⟩ := hω'
    refine Set.mem_iUnion.2 ⟨(b, ⟨m, hm⟩), ?_⟩
    rw [avg_sub k e hN, abs_div, abs_of_pos hN0, lt_div_iff₀ hN0] at h3
    show N * t ≤ _
    linarith
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ ∑ i : Bool × Fin J, Pr.real {ω | N * t ≤ |∑ n ∈ range N, e (i.1, n, (i.2 : ℕ)) ω|} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Bool × Fin J, β / (2 * J) := sum_le_sum fun i _ => one i
    _ = β := by simp; field_simp

lemma exp_max (KR KS : ℕ) (hKR : 1 ≤ KR) : 4 * max KR KS - 2 = max (4 * KR - 2) (4 * KS - 2) := by omega

/-- **(iii), resets.**  Of the order of `Δ^{-max(4K_R-2, 4K_S-2)}` records per regime recover `M_S` from the pilot and
`M_R` from the differences, up to `ε Δ` in memory and `ε` in weight, with probability at least `1 - β`. -/
theorem composition_resets {KR KS : ℕ} (hKR : 1 ≤ KR) (hKS : 1 ≤ KS) {om W th ε : ℝ} (hom : 0 < om) (hW : 0 < W)
    (hth : 0 < th) (hε : 0 < ε) :
    ∃ cR cS C : ℝ, 0 < C ∧ ∀ Δ, 0 < Δ → Δ ≤ 1 → ∀ β, 0 < β → β ≤ 1 → ∀ σ, 0 < σ → ∀ N : ℕ, 1 ≤ N →
      C * σ ^ 2 * Real.log (C / β) * (1 / Δ ^ max (4 * KR - 2) (4 * KS - 2)) ≤ N →
      ∀ pR pS, Sep KR om W th Δ pR → Sep KS om W th Δ pS → ∀ e : Bool × ℕ × ℕ → Ω → ℝ, Noise Pr σ e →
        let kh := fun b j ω => avg (fun b j => if b then mom pR j + mom pS j else mom pS j) e N b j ω
        Pr.real {ω | ¬ (Near ε Δ (pick KS om W th Δ (cS * Δ ^ (2 * KS - 1)) fun j => kh false j ω) pS ∧
          Near ε Δ (pick KR om W th Δ (cR * Δ ^ (2 * KR - 1)) fun j => kh true j ω - kh false j ω) pR)} ≤ β := by
  obtain ⟨cR, cS, c, hc, -, H⟩ := recover_both hKR hKS hom hW hth hε
  set K := max KR KS with hK
  have hK1 : 1 ≤ K := hKR.trans (le_max_left _ _)
  set C := 2 * (2 * K : ℕ) + 2 / c ^ 2 with hC
  have hKr : (1 : ℝ) ≤ (2 * K : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * K)
  have hC0 : 0 < C := by positivity
  refine ⟨cR, cS, C, hC0, fun Δ hΔ hΔ1 β hβ hβ1 σ hσ N hN hNC pR pS hpR hpS e he => ?_⟩
  intro kh
  set t := c * Δ ^ (2 * K - 1) with ht
  have hP : 0 < Δ ^ (4 * K - 2) := by positivity
  have ht2 : t ^ 2 = c ^ 2 * Δ ^ (4 * K - 2) := by rw [ht, mul_pow, ← pow_mul]; congr 2; omega
  have good := taps_good hσ he (fun b j => if b then mom pR j + mom pS j else mom pS j) hN (J := 2 * K) (by omega)
    (t := t) (β := β) (by positivity) hβ (by
      refine le_trans ?_ hNC
      rw [← exp_max KR KS hKR, ht2]
      have h1 : Real.log (2 * (2 * K : ℕ) / β) ≤ Real.log (C / β) := by
        refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hβ.le)
        rw [hC]; have : 0 < 2 / c ^ 2 := by positivity
        linarith
      have h0 : 0 ≤ Real.log (2 * (2 * K : ℕ) / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
      have h2 : 2 / c ^ 2 ≤ C := by rw [hC]; have : (0 : ℝ) ≤ 2 * (2 * K : ℕ) := by positivity
                                    linarith
      calc _ = 2 / c ^ 2 * σ ^ 2 * Real.log (2 * (2 * K : ℕ) / β) * (1 / Δ ^ (4 * K - 2)) := by field_simp
        _ ≤ _ := by gcongr)
  refine (measureReal_mono fun ω hω => ?_).trans good
  intro hg
  refine hω (H Δ hΔ hΔ1 pR pS hpR hpS (fun b j => kh b j ω) (fun j hj => ?_) fun j hj => ?_)
  · simpa using hg true j hj
  · simpa using hg false j hj

/-- **(iii), one group per side.**  Direct estimates `k̂₀` and `k̂₁/k̂₀` of weight and memory, from
`128 log(4/β) σ² ε⁻² max{1, w_min⁻²}` records per regime; `Δ` does not enter. -/
theorem one_group_resets {ε wmin β σ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : 0 < wmin) (hβ : 0 < β) (hσ : 0 < σ)
    {N : ℕ} (hN : 1 ≤ N) (hNC : 128 * Real.log (4 / β) * (σ ^ 2 * (1 / ε ^ 2) * max 1 (1 / wmin ^ 2)) ≤ N)
    {rR wR rS wS : ℝ} (hrR : 0 ≤ rR ∧ rR ≤ 1) (hrS : 0 ≤ rS ∧ rS ≤ 1) (hwR : wmin ≤ wR) (hwS : wmin ≤ wS)
    {e : Bool × ℕ × ℕ → Ω → ℝ} (he : Noise Pr σ e) :
    let kh := fun b j ω => avg (fun b j => if b then wR * rR ^ j + wS * rS ^ j else wS * rS ^ j) e N b j ω
    Pr.real {ω | ¬ (|kh false 0 ω - wS| ≤ ε ∧ |kh false 1 ω / kh false 0 ω - rS| ≤ ε ∧
      |kh true 0 ω - kh false 0 ω - wR| ≤ ε ∧
      |(kh true 1 ω - kh false 1 ω) / (kh true 0 ω - kh false 0 ω) - rR| ≤ ε)} ≤ β := by
  intro kh
  set u := min 1 wmin with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := min_le_left _ _
  have huw : u ≤ wmin := min_le_right _ _
  have hmax : max 1 (1 / wmin ^ 2) = 1 / u ^ 2 := by
    rw [hu]
    rcases le_total 1 wmin with h | h
    · rw [min_eq_left h, max_eq_left]
      · norm_num
      · rw [div_le_one (by positivity)]; exact one_le_pow₀ h
    · rw [min_eq_right h, max_eq_right]
      rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hw.le h
  set t := ε * u / 8 with ht
  have ht0 : 0 < t := by positivity
  have good := taps_good hσ he (fun b j => if b then wR * rR ^ j + wS * rS ^ j else wS * rS ^ j) hN (J := 2)
    (by norm_num) (t := t) (β := β) ht0 hβ (by
      refine le_trans (le_of_eq ?_) hNC
      rw [hmax, ht]; norm_num; field_simp; ring)
  -- one side: errors at most `2t`
  have side : ∀ {x y w r : ℝ}, 0 ≤ r ∧ r ≤ 1 → wmin ≤ w → |x - w| ≤ 2 * t → |y - w * r| ≤ 2 * t →
      |x - w| ≤ ε ∧ |y / x - r| ≤ ε := fun {x y w r} hr hw' h0 h1 => by
    have huw' : u ≤ w := huw.trans hw'
    have h2t : 2 * t ≤ ε * w / 4 := by rw [ht]; nlinarith
    have h2t' : 2 * t ≤ ε := by rw [ht]; nlinarith
    have hw0 : 0 < w := hw.trans_le hw'
    have hx : w / 2 ≤ x := by have := (abs_le.1 h0).1; nlinarith
    have hx0 : 0 < x := by linarith
    refine ⟨h0.trans h2t', ?_⟩
    rw [show y / x - r = (y - r * x) / x by field_simp, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
    have h3 : |y - r * x| ≤ 2 * t + 2 * t := by
      calc _ = |(y - w * r) - r * (x - w)| := by congr 1; ring
        _ ≤ |y - w * r| + |r * (x - w)| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg hr.1]
          exact add_le_add h1 ((mul_le_of_le_one_left (abs_nonneg _) hr.2).trans h0)
    nlinarith
  refine (measureReal_mono fun ω hω => ?_).trans good
  intro hg
  have a0 := hg true 0 (by norm_num)
  have a1 := hg true 1 (by norm_num)
  have b0 := hg false 0 (by norm_num)
  have b1 := hg false 1 (by norm_num)
  simp only [ite_true, Bool.false_eq_true, ite_false, pow_zero, pow_one, mul_one] at a0 a1 b0 b1
  have s1 := side hrS hwS (b0.trans (by linarith)) (b1.trans (by linarith))
  have c0 : |kh true 0 ω - kh false 0 ω - wR| ≤ 2 * t := by
    have := abs_sub (kh true 0 ω - (wR + wS)) (kh false 0 ω - wS)
    rw [show kh true 0 ω - (wR + wS) - (kh false 0 ω - wS) = kh true 0 ω - kh false 0 ω - wR by ring] at this
    linarith
  have c1 : |kh true 1 ω - kh false 1 ω - wR * rR| ≤ 2 * t := by
    have := abs_sub (kh true 1 ω - (wR * rR + wS * rS)) (kh false 1 ω - wS * rS)
    rw [show kh true 1 ω - (wR * rR + wS * rS) - (kh false 1 ω - wS * rS) = kh true 1 ω - kh false 1 ω - wR * rR by
      ring] at this
    linarith
  have s2 := side hrR hwR c0 c1
  exact hω ⟨s1.1, s1.2, s2.1, s2.2⟩

/-- Estimated tap `j` of an economy with known `(a, κ)` from a passive record. -/
noncomputable def tapHat (a κ : ℝ) (L T : ℕ) (x : Fin T → ℝ) (j : ℕ) : ℝ :=
  ((if h : j < L then coefHat L T x ⟨j, h⟩ else 0) - if j = 0 then a else 0) / κ

lemma tapHat_err {a κ η : ℝ} (hκ : 0 < κ) {L T : ℕ} {x : Fin T → ℝ} {M : ℝ →₀ ℝ}
    (h : ∀ i, |coefHat L T x i - coef a κ M i| ≤ η) {j : ℕ} (hj : j < L) :
    |tapHat a κ L T x j - kern M j| ≤ η / κ := by
  have h1 := h ⟨j, hj⟩
  unfold tapHat
  rw [dite_eq_left hj]
  have e : (coefHat L T x ⟨j, hj⟩ - if j = 0 then a else 0) / κ - kern M j = (coefHat L T x ⟨j, hj⟩ - coef a κ M j) / κ := by
    unfold coef; field_simp; ring
  rw [e, abs_div, abs_of_pos hκ]
  exact div_le_div_of_nonneg_right h1 hκ.le

omit [IsProbabilityMeasure Pr] in
/-- **(iii), passive records.**  One stationary record per regime, any joint law, of length at least
`C β⁻¹ log²(C/Δ) Δ^{-max(4K_R-2, 4K_S-2)}`: recovery as in `composition_resets` with probability at least `1 - 4β`. -/
theorem composition_passive {KR KS : ℕ} (hKR : 1 ≤ KR) (hKS : 1 ≤ KS) {om W th ε : ℝ} (hom : 0 < om) (hW : 0 < W)
    (hth : 0 < th) (hε : 0 < ε) {κ rbar m : ℝ} (hκ : 0 < κ) (hr0 : 0 < rbar) (hr1 : rbar < 1) (hm : 0 < m) :
    ∃ cR cS C : ℝ, 0 < C ∧ ∀ Δ, 0 < Δ → Δ ≤ 1 → ∃ L : ℕ, ∀ β, 0 < β → β ≤ 1 → ∀ T₀ T₁ : ℕ,
      C * (1 / β) * Real.log (C / Δ) ^ 2 * (1 / Δ ^ max (4 * KR - 2) (4 * KS - 2)) ≤ T₀ →
      C * (1 / β) * Real.log (C / Δ) ^ 2 * (1 / Δ ^ max (4 * KR - 2) (4 * KS - 2)) ≤ T₁ →
      ∀ a pR pS, Sep KR om W th Δ pR → Sep KS om W th Δ pS →
      Admissible a κ (ofGroups pR.2 pR.1 + ofGroups pS.2 pS.1) →
      (∀ r ∈ (ofGroups pR.2 pR.1 + ofGroups pS.2 pS.1).support, r ≤ rbar) →
      budget a κ (ofGroups pR.2 pR.1 + ofGroups pS.2 pS.1) ≤ 1 - m →
      ∀ v : ℝ≥0, v ≠ 0 → ∀ (X₀ : Ω → Fin T₀ → ℝ) (X₁ : Ω → Fin T₁ → ℝ), Measurable X₀ → Measurable X₁ →
      Pr.map X₀ = passiveLaw (coef a κ (ofGroups pR.2 pR.1 + ofGroups pS.2 pS.1)) v T₀ →
      Pr.map X₁ = passiveLaw (coef a κ (ofGroups pS.2 pS.1)) v T₁ →
        Pr {ω | ¬ (Near ε Δ (pick KS om W th Δ (cS * Δ ^ (2 * KS - 1)) (tapHat a κ L T₁ (X₁ ω))) pS ∧
          Near ε Δ (pick KR om W th Δ (cR * Δ ^ (2 * KR - 1))
            fun j => tapHat a κ L T₀ (X₀ ω) j - tapHat a κ L T₁ (X₁ ω) j) pR)} ≤ ENNReal.ofReal (4 * β) := by
  have h1r : 0 < 1 - rbar := by linarith
  obtain ⟨cR, cS, c, hc, hc1, H⟩ := recover_both hKR hKS hom hW hth hε
  obtain ⟨C, ε₀, hC, hε₀, hεe, HL⟩ := coef_len hm hr0 hr1 (Q := κ * (2 * W) / (1 - rbar)) (by positivity)
  set K := max KR KS with hK
  have hK1 : 1 ≤ K := hKR.trans (le_max_left _ _)
  set c' := min (min ε₀ (κ * c)) (min 1 (rbar ^ (2 * K))) with hc'
  have hc'0 : 0 < c' := by positivity
  have hc'1 : c' ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have q1 : c' ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have q2 : c' ≤ κ * c := (min_le_left _ _).trans (min_le_right _ _)
  have q3 : c' ≤ rbar ^ (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
  set C₂ := C / c' ^ 2 * (2 * K) ^ 2 + 1 / c' with hC₂
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨cR, cS, C₂, hC₂0, fun Δ hΔ hΔ1 => ?_⟩
  have hP : 0 < Δ ^ (2 * K - 1) := by positivity
  have hP1 : Δ ^ (2 * K - 1) ≤ 1 := pow_le_one₀ hΔ.le hΔ1
  set η := c' * Δ ^ (2 * K - 1) with hη
  have hη0 : 0 < η := by positivity
  have hηc : η ≤ c' := mul_le_of_le_one_right hc'0.le hP1
  have hη1 : η ≤ 1 := hηc.trans hc'1
  refine ⟨lagsE rbar η, fun β hβ hβ1 T₀ T₁ hT₀ hT₁ a pR pS hpR hpS hA hr hb v hv X₀ X₁ m₀ m₁ l₀ l₁ => ?_⟩
  have hLK : 2 * K ≤ lagsE rbar η := lagsE_ge hr0 hr1 hη0 (by
    calc η ^ 4 ≤ η ^ 1 := pow_le_pow_of_le_one hη0.le hη1 (by norm_num)
      _ ≤ _ := by rw [pow_one]; exact hηc.trans q3)
  have hlen : ∀ T : ℕ, C₂ * (1 / β) * Real.log (C₂ / Δ) ^ 2 * (1 / Δ ^ max (4 * KR - 2) (4 * KS - 2)) ≤ T →
      C * (1 / η ^ 2) * (1 / β) * Real.log (1 / η) ^ 2 ≤ T := fun T hT => by
    refine le_trans ?_ hT
    rw [← exp_max KR KS hKR, ← hK]
    have e1 : η ^ 2 = c' ^ 2 * Δ ^ (4 * K - 2) := by rw [hη, mul_pow, ← pow_mul]; congr 2; omega
    have h0 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
    have hcΔ : 1 ≤ 1 / (c' * Δ) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have h1 : Real.log (1 / η) ≤ 2 * K * Real.log (C₂ / Δ) := by
      have h2 : 1 / η ≤ (1 / (c' * Δ)) ^ (2 * K) := by
        rw [div_pow, one_pow, hη]
        refine one_div_le_one_div_of_le (by positivity) ?_
        rw [mul_pow]
        exact mul_le_mul (by simpa using pow_le_pow_of_le_one hc'0.le hc'1 (show 1 ≤ 2 * K by omega))
          (pow_le_pow_of_le_one hΔ.le hΔ1 (by omega)) (by positivity) hc'0.le
      refine (Real.log_le_log (by positivity) h2).trans ?_
      rw [Real.log_pow]; push_cast
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
      rw [show 1 / (c' * Δ) = 1 / c' / Δ by field_simp]
      refine div_le_div_of_nonneg_right ?_ hΔ.le
      rw [hC₂]; have : 0 < C / c' ^ 2 * (2 * K : ℝ) ^ 2 := by positivity
      linarith
    have h3 := pow_le_pow_left₀ h0 h1 2
    have h4 : C / c' ^ 2 * (2 * K) ^ 2 ≤ C₂ := by rw [hC₂]; have : 0 < 1 / c' := by positivity
                                                  linarith
    rw [e1]
    calc _ ≤ C * (1 / (c' ^ 2 * Δ ^ (4 * K - 2))) * (1 / β) * (2 * K * Real.log (C₂ / Δ)) ^ 2 := by gcongr
      _ = C / c' ^ 2 * (2 * K) ^ 2 * (1 / β) * Real.log (C₂ / Δ) ^ 2 * (1 / Δ ^ (4 * K - 2)) := by field_simp
      _ ≤ _ := by gcongr
  have nn : ∀ {n : ℕ} {p : (Fin n → ℝ) × (Fin n → ℝ)}, Sep n om W th Δ p → (∀ r, 0 ≤ ofGroups p.2 p.1 r) ∧
      ((ofGroups p.2 p.1).sum fun _ w => w) ≤ W := fun {n p} hp => by
    constructor
    · intro r
      unfold ofGroups
      rw [Finsupp.finsetSum_apply]
      refine sum_nonneg fun i _ => ?_
      rw [Finsupp.single_apply]; split_ifs
      exacts [hom.le.trans (hp.weight i), le_rfl]
    · have := sum_ofGroups p.2 p.1 fun _ => 1
      simp only [mul_one] at this
      rw [this]; exact hp.total
  obtain ⟨s1, s2, hAS, hbS⟩ := retained hA (nn hpR).1 (nn hpS).1
  have hWM : ((ofGroups pR.2 pR.1 + ofGroups pS.2 pS.1).sum fun _ w => w) ≤ 2 * W := by
    have h1 : (ofGroups pR.2 pR.1 + ofGroups pS.2 pS.1).sum (fun _ w => w) =
        (ofGroups pR.2 pR.1).sum (fun _ w => w) + (ofGroups pS.2 pS.1).sum fun _ w => w :=
      Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl
    linarith [(nn hpR).2, (nn hpS).2]
  have b₀ := of_law m₀ l₀ (HL η hη0 (hηc.trans q1) β hβ hβ1 T₀ (hlen T₀ hT₀) _ _
    (inClass_coef hA hr0 hr1 hr hWM hb) v hv)
  have b₁ := of_law m₁ l₁ (HL η hη0 (hηc.trans q1) β hβ hβ1 T₁ (hlen T₁ hT₁) _ _
    (inClass_coef hAS hr0 hr1 (fun r h => hr r (s2 r h)) (by linarith [(nn hpS).2]) (hbS.trans hb)) v hv)
  refine two_bad hβ.le b₀ b₁ fun ω h₀ h₁ => ?_
  have hηκ : η / κ ≤ c * Δ ^ (2 * K - 1) := by
    rw [div_le_iff₀ hκ, hη]
    calc _ ≤ κ * c * Δ ^ (2 * K - 1) := mul_le_mul_of_nonneg_right q2 hP.le
      _ = _ := by ring
  refine H Δ hΔ hΔ1 pR pS hpR hpS (fun b => if b then tapHat a κ (lagsE rbar η) T₀ (X₀ ω) else
    tapHat a κ (lagsE rbar η) T₁ (X₁ ω)) (fun j hj => ?_) fun j hj => ?_
  · have := tapHat_err hκ h₀.1 (hj.trans_le hLK)
    rw [kern_add, kern_groups, kern_groups] at this
    exact this.trans hηκ
  · have := tapHat_err hκ h₁.1 (hj.trans_le hLK)
    rw [kern_groups] at this
    exact this.trans hηκ

end

end V77Pilot

#print axioms V77Pilot.before_pilot
#print axioms V77Pilot.taps_split
#print axioms V77Pilot.effect_eq
#print axioms V77Pilot.effect_resets
#print axioms V77Pilot.effect_passive
#print axioms V77Pilot.composition_resets
#print axioms V77Pilot.one_group_resets
#print axioms V77Pilot.composition_passive
