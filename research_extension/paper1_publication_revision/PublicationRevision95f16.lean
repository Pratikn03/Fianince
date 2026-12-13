import PublicationRevision95f10

/-!
# Paper 1, Revision 95f16: buying after the prices are read, and the largest added value (Main Section 7.7)

* Part 1: the largest value that two reports add to `N` price responses rounds to `0.00405`, the value at `N = 78,000`.
* Part 2: the value of two reports at the probability `p` of market 1; they are bought exactly when `p` lies between
  `0.2492` and `0.9585` (fee `0.0018`).
* Part 3: at `10⁶` responses the supervisor buys with probability `0.39`.
-/

namespace Paper1Revision95F

open MeasureTheory ProbabilityTheory Set Paper1Revision81 Paper1Revision52 Paper1Revision87
open scoped Nat

/-! ## Part 1: the largest added value -/

/-- A second independent score does not raise the risk. -/
theorem gaussRisk_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : gaussRisk b0 b1 y ≤ gaussRisk b0 b1 x := by
  have hc : |(0 : ℝ)| < 1 := by norm_num
  have hv : 0 ≤ y ^ 2 - x ^ 2 := by nlinarith
  obtain ⟨k1, -, -, k4, -⟩ := two_scores_risk x (√(y ^ 2 - x ^ 2)) hc b0_pos b1_pos
  have k := lawRisk_map_ge measurable_fst b0_pos.le b1_pos.le (scoreLaw x (√(y ^ 2 - x ^ 2)) 0)
  change _ ≤ lawRisk b0 b1 (priceLaw (scoreLaw x (√(y ^ 2 - x ^ 2)) 0)) at k
  rw [k1, k4 rfl, Real.sq_sqrt hv, abs_of_nonneg hx, show x ^ 2 + (y ^ 2 - x ^ 2) = y ^ 2 by ring,
    Real.sqrt_sq (hx.trans hxy)] at k
  exact k

theorem gaussRisk_le_half {x : ℝ} (hx : 0 ≤ x) : gaussRisk b0 b1 x ≤ b1 / 2 := by
  have k := gaussRisk_anti le_rfl hx
  have e : gaussRisk b0 b1 0 = b1 / 2 := by rw [gaussRisk, ite_eq_left rfl, min_gap]
  linarith

/-- Value that two reports add to a price score with separation `d`. -/
noncomputable def addedVal (d : ℝ) : ℝ := gaussRisk b0 b1 d - gaussRisk b0 b1 (√(d ^ 2 + (2 : ℕ) * 2.5 ^ 2))

def Iv.riskAt (D : Iv) : Iv := risk 45 b0J b1J LJ D

def Iv.bothAt (D : Iv) : Iv := riskAt (sqrt (add (pow D 2) (mul (frac (2 : ℕ) 1) (pow (frac (25 : ℕ) (10 ^ 1)) 2))))

theorem riskAt_enc {d : ℝ} {D : Iv} (h : In d D) (hd : 0 < d) : In (gaussRisk b0 b1 d) (Iv.riskAt D) :=
  In.risk b0_enc b1_enc logRatio_enc h hd.ne' 45

theorem bothAt_enc {d : ℝ} {D : Iv} (h : In d D) : In (gaussRisk b0 b1 (√(d ^ 2 + (2 : ℕ) * 2.5 ^ 2))) (Iv.bothAt D) :=
  riskAt_enc ((h.pow 2).add ((In.natCast 2).mul ((In.sci 25 1).pow 2))).sqrt (by positivity)

/-- On each cell `[x, y]` of the list (units `1/20000`) the risk at `x` minus the joint risk at `y` is at most
`0.004055`, and
at the last point the risk itself is. -/
def cellChk : ℕ → List ℕ → Bool
  | x, [] => decide (0 < x) && (Iv.riskAt (Iv.frac x 20000)).below (Iv.frac (4055 : ℕ) (10 ^ 6))
  | x, y :: l => decide (0 < x) && (Iv.sub (Iv.riskAt (Iv.frac x 20000)) (Iv.bothAt (Iv.frac y 20000))).below
      (Iv.frac (4055 : ℕ) (10 ^ 6)) && cellChk y l

theorem cellChk_nil (x : ℕ) : cellChk x [] = (decide (0 < x) &&
    (Iv.riskAt (Iv.frac x 20000)).below (Iv.frac (4055 : ℕ) (10 ^ 6))) := rfl

theorem cellChk_cons (x y : ℕ) (l : List ℕ) : cellChk x (y :: l) = (decide (0 < x) &&
    (Iv.sub (Iv.riskAt (Iv.frac x 20000)) (Iv.bothAt (Iv.frac y 20000))).below (Iv.frac (4055 : ℕ) (10 ^ 6)) &&
      cellChk y l) := rfl

/-- The cells from `0.5` to `1.4952`. -/
def cells : List ℕ := [11620, 12086, 12361, 12562, 12728, 12879, 13027, 13182, 13355, 13561, 13825, 14194, 14764, 15771,
  17907, 21906, 25905, 29904]

theorem cells_ok : cellChk 10000 cells = true := by decide +kernel

theorem cell_bound : ∀ (l : List ℕ) (x : ℕ), cellChk x l = true → ∀ d : ℝ,
    (x : ℝ) / 20000 ≤ d → addedVal d ≤ 0.004055 := by
  have cast : ∀ x : ℕ, In ((x : ℝ) / 20000) (Iv.frac x 20000) := fun x => by simpa using In.frac (x : ℤ) 20000
  have nn : ∀ d : ℝ, 0 ≤ d → 0 ≤ gaussRisk b0 b1 d := by
    intro d hd
    by_cases h : d = 0
    · rw [h, gaussRisk, ite_eq_left rfl, min_gap]
      linarith [b1_pos]
    · rw [gaussRisk, ite_eq_right h]
      have a := mul_nonneg b0_pos.le (stdCdf_nonneg (-haltThreshold b0 b1 d))
      have b := mul_nonneg b1_pos.le (stdCdf_nonneg (haltThreshold b0 b1 d - d))
      linarith
  intro l
  induction l with
  | nil =>
    intro x h d hd
    rw [cellChk_nil, Bool.and_eq_true, decide_eq_true_eq] at h
    have hx : (0 : ℝ) < (x : ℝ) / 20000 := div_pos (by exact_mod_cast h.1) (by norm_num)
    have k1 := gaussRisk_anti hx.le hd
    have k2 := (riskAt_enc (cast x) hx).le (In.sci 4055 6) h.2
    have k3 := nn (√(d ^ 2 + (2 : ℕ) * 2.5 ^ 2)) (Real.sqrt_nonneg _)
    unfold addedVal
    linarith
  | cons y l ih =>
    intro x h d hd
    rw [cellChk_cons, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have hx : (0 : ℝ) < (x : ℝ) / 20000 := div_pos (by exact_mod_cast h.1.1) (by norm_num)
    rcases le_total ((y : ℝ) / 20000) d with hy | hy
    · exact ih y h.2 d hy
    · have k1 := gaussRisk_anti hx.le hd
      have k2 := ((riskAt_enc (cast x) hx).sub (bothAt_enc (cast y))).le (In.sci 4055 6) h.1.2
      have k3 := gaussRisk_anti (Real.sqrt_nonneg (d ^ 2 + (2 : ℕ) * 2.5 ^ 2))
        (Real.sqrt_le_sqrt (add_le_add_left (pow_le_pow_left₀ (hx.le.trans hd) hy 2) ((2 : ℕ) * 2.5 ^ 2)))
      unfold addedVal
      linarith

/-- **The added value is largest near `7.8 × 10⁴` responses.** For every number of responses it is at most `0.004055`,
and at
`78,000` it is `0.00405` (rounded). -/
theorem largest_added_value :
    (∀ N : ℕ, lawRisk b0 b1 (priceRec N) - lawRisk b0 b1 (bothRec N 2) ≤ 0.004055) ∧
    |lawRisk b0 b1 (priceRec 78000) - lawRisk b0 b1 (bothRec 78000 2) - 0.00405| ≤ 0.000005 := by
  constructor
  · intro N
    obtain ⟨k1, -, k3⟩ := record_risks N 2
    have e : lawRisk b0 b1 (priceRec N) - lawRisk b0 b1 (bothRec N 2) = addedVal (√N * sepOne) := by
      rw [k1, k3, addedVal, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    rw [e]
    have d0 : 0 ≤ √(N : ℝ) * sepOne := mul_nonneg (Real.sqrt_nonneg _) sepOne_pos.le
    rcases le_total ((10000 : ℕ) / 20000 : ℝ) (√N * sepOne) with h | h
    · exact cell_bound cells 10000 cells_ok _ h
    · have a1 := gaussRisk_le_half d0
      have a2 := gaussRisk_anti (Real.sqrt_nonneg ((√(N : ℝ) * sepOne) ^ 2 + (2 : ℕ) * 2.5 ^ 2))
        (Real.sqrt_le_sqrt (add_le_add_left (pow_le_pow_left₀ d0 h 2) ((2 : ℕ) * 2.5 ^ 2)))
      have a3 := bothAt_enc (d := (10000 : ℕ) / 20000) (by simpa using In.frac ((10000 : ℕ) : ℤ) 20000)
      have a4 := ((b1_enc.div (In.ofNat 2)).sub a3).le (In.sci 4055 6) (by decide +kernel)
      unfold addedVal
      linarith
  · have h1 := price_risk_enc (N := 78000) (by norm_num) 50
    have h3 := both_risk_enc 78000 50
    cert

/-! ## Part 2: the value of the reports at a given probability of market 1 -/

/-- Value of two reports when market 1 has probability `p`: the least expected excess loss without them minus that with
them. -/
noncomputable def worth (p : ℝ) : ℝ := min ((1 - p) * b0) (p * b1) - bestLoss p (excess feeLoss) (reportRec 2)

instance (k : ℕ) (i : Fin 2) : IsProbabilityMeasure (reportRec k i) := by unfold reportRec noisy; infer_instance

theorem bestLoss_concave {p q s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s * bestLoss p (excess feeLoss) (reportRec 2) + t * bestLoss q (excess feeLoss) (reportRec 2) ≤
      bestLoss (s * p + t * q) (excess feeLoss) (reportRec 2) := by
  obtain ⟨κ, hκ, e⟩ := (bestLoss_mem (reportRec 2) (s * p + t * q) (excess feeLoss)).1
  have k1 := mul_le_mul_of_nonneg_left (bestLoss_le (reportRec 2) p (excess feeLoss) κ) hs
  have k2 := mul_le_mul_of_nonneg_left (bestLoss_le (reportRec 2) q (excess feeLoss) κ) ht
  rw [e]
  refine (add_le_add k1 k2).trans (le_of_eq ?_)
  unfold expectedLoss
  have ht' : t = 1 - s := by linarith
  subst ht'
  ring

theorem bestLoss_report {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : bestLoss p (excess feeLoss) (reportRec 2) =
    lawRisk (2 * (1 - p) * b0) (2 * p * b1) (reportRec 2) := bestLoss_excess_prior (reportRec 2) hp b0_pos.le b1_pos.le

theorem bestLoss_report_nonneg {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : 0 ≤ bestLoss p (excess feeLoss) (reportRec 2) := by
  rw [bestLoss_report hp]
  exact lawRisk_nonneg (mul_nonneg (by linarith [hp.2]) b0_pos.le) (mul_nonneg (by linarith [hp.1]) b1_pos.le) _

/-- The probability at which both actions are equally good without a report. -/
noncomputable def peak : ℝ := b0 / (b0 + b1)

theorem peak_facts : 0 < peak ∧ peak < 1 ∧ (∀ p ≤ peak, min ((1 - p) * b0) (p * b1) = p * b1) ∧
    ∀ p, peak ≤ p → min ((1 - p) * b0) (p * b1) = (1 - p) * b0 := by
  have h0 := b0_pos
  have h1 := b1_pos
  have hs : 0 < b0 + b1 := by linarith
  refine ⟨div_pos h0 hs, (div_lt_one hs).2 (by linarith), fun p hp => min_eq_right ?_, fun p hp => min_eq_left ?_⟩
  · have := (le_div_iff₀ hs).1 hp
    nlinarith
  · have := (div_le_iff₀ hs).1 hp
    nlinarith

/-- `worth` is convex on each side of `peak`. -/
theorem worth_convex {p q s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (h : (p ≤ peak ∧ q ≤ peak) ∨ (peak ≤ p ∧ peak ≤ q)) : worth (s * p + t * q) ≤ s * worth p + t * worth q := by
  obtain ⟨-, -, f1, f2⟩ := peak_facts
  have k := bestLoss_concave (p := p) (q := q) hs ht hst
  have ht' : t = 1 - s := by linarith
  unfold worth
  rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · have m : s * p + t * q ≤ peak :=
      (add_le_add (mul_le_mul_of_nonneg_left hp hs) (mul_le_mul_of_nonneg_left hq ht)).trans
        (by rw [← add_mul, hst, one_mul])
    rw [f1 _ hp, f1 _ hq, f1 _ m]
    subst ht'
    linarith
  · have m : peak ≤ s * p + t * q := le_trans (by rw [← add_mul, hst, one_mul])
      (add_le_add (mul_le_mul_of_nonneg_left hp hs) (mul_le_mul_of_nonneg_left hq ht))
    rw [f2 _ hp, f2 _ hq, f2 _ m]
    subst ht'
    linarith

theorem worth_ends : worth 0 ≤ 0 ∧ worth 1 ≤ 0 := by
  obtain ⟨h0, h1, f1, f2⟩ := peak_facts
  have a := bestLoss_report_nonneg (p := 0) (by norm_num)
  have b := bestLoss_report_nonneg (p := 1) (by norm_num)
  unfold worth
  rw [f1 0 h0.le, f2 1 h1.le]
  constructor <;> linarith

def Iv.worthL (P : Iv) : Iv :=
  let c0 := mul (mul (frac (2 : ℕ) 1) (sub (frac 1 1) P)) b0J
  let c1 := mul (mul (frac (2 : ℕ) 1) P) b1J
  risk 60 c0 c1 (if c1.hi ≤ c0.lo then log 300 (div c0 c1) else neg (log 300 (div c1 c0))) (mul (sqrt (frac
      (2 : ℕ) 1)) (frac (25 : ℕ) (10 ^ 1)))

theorem report_at_enc {p : ℝ} {P : Iv} (hp : In p P) (h : p ∈ Ioo (0 : ℝ) 1) :
    In (bestLoss p (excess feeLoss) (reportRec 2)) (Iv.worthL P) := by
  have c0 : 0 < 2 * (1 - p) * b0 := mul_pos (by linarith [h.2]) b0_pos
  have c1 : 0 < 2 * p * b1 := mul_pos (by linarith [h.1]) b1_pos
  have e : lawRisk (2 * (1 - p) * b0) (2 * p * b1) (reportRec 2) =
      gaussRisk (2 * (1 - p) * b0) (2 * p * b1) (√((2 : ℕ) : ℝ) * 2.5) := by
    refine noisy_risk' (fun i _ => contrib i) c0 c1 (by positivity) ?_
    rw [(dist_sq 0 2).2, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [bestLoss_report ⟨h.1.le, h.2.le⟩, e]
  have C0 := ((In.ofNat 2).mul (In.one.sub hp)).mul b0_enc
  have C1 := ((In.ofNat 2).mul hp).mul b1_enc
  refine In.risk C0 C1 ?_ ((In.natCast 2).sqrt.mul (In.sci 25 1)) (by positivity) 60
  split_ifs
  · exact (C0.div C1).log 300
  · exact ((C1.div C0).log 300).neg.congr (by rw [← Real.log_inv, inv_div])

theorem worth_continuous : ContinuousOn worth (Ioo 0 1) := by
  have k : ConcaveOn ℝ (Ioo (0 : ℝ) 1) fun p => bestLoss p (excess feeLoss) (reportRec 2) :=
    ⟨convex_Ioo 0 1, fun x _ y _ a b ha hb hab => bestLoss_concave ha hb hab⟩
  exact ContinuousOn.sub (by fun_prop) (k.continuousOn isOpen_Ioo)

/-- **The band of posterior probabilities.** At the fee `0.0018` the two reports are worth their fee exactly when the
probability of market 1 lies between `p₁` and `p₂`, with `p₁ = 0.2492` and `p₂ = 0.9585` (rounded). -/
theorem purchase_band : ∃ p1 p2 : ℝ, p1 ∈ Ioo (0.24915 : ℝ) 0.24916 ∧ p2 ∈ Ioo (0.95851 : ℝ) 0.95852 ∧
    |p1 - 0.2492| ≤ 0.00005 ∧ |p2 - 0.9585| ≤ 0.00005 ∧ ∀ p ∈ Icc (0 : ℝ) 1, 0.0018 < worth p ↔ p1 < p ∧ p < p2 := by
  obtain ⟨h0, h1, f1, f2⟩ := peak_facts
  obtain ⟨e0, e1⟩ := worth_ends
  have pk : In peak _ := b0_enc.div (b0_enc.add b1_enc)
  have q1 : (0.24916 : ℝ) < peak := (In.sci 24916 5).lt pk (by decide +kernel)
  have q2 : peak < (0.95851 : ℝ) := pk.lt (In.sci 95851 5) (by decide +kernel)
  have v1 : worth 0.24915 < 0.0018 := by
    unfold worth
    rw [f1 _ (by linarith)]
    exact (((In.sci 24915 5).mul b1_enc).sub (report_at_enc (In.sci 24915 5) (by norm_num))).lt (In.sci 18 4)
      (by decide +kernel)
  have v2 : 0.0018 < worth 0.24916 := by
    unfold worth
    rw [f1 _ q1.le]
    exact (In.sci 18 4).lt (((In.sci 24916 5).mul b1_enc).sub (report_at_enc (In.sci 24916 5) (by norm_num)))
      (by decide +kernel)
  have v3 : 0.0018 < worth 0.95851 := by
    unfold worth
    rw [f2 _ q2.le]
    exact (In.sci 18 4).lt (((In.one.sub (In.sci 95851 5)).mul b0_enc).sub (report_at_enc (In.sci 95851 5)
        (by norm_num)))
      (by decide +kernel)
  have v4 : worth 0.95852 < 0.0018 := by
    unfold worth
    rw [f2 _ (by linarith)]
    exact (((In.one.sub (In.sci 95852 5)).mul b0_enc).sub (report_at_enc (In.sci 95852 5) (by norm_num))).lt
        (In.sci 18 4)
      (by decide +kernel)
  obtain ⟨p1, hp1, z1⟩ := intermediate_value_Ioo (by norm_num : (0.24915 : ℝ) ≤ 0.24916)
    (worth_continuous.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) (show (0.0018 : ℝ) ∈ Ioo _ _ from
        ⟨v1, v2⟩)
  obtain ⟨p2, hp2, z2⟩ := intermediate_value_Ioo' (by norm_num : (0.95851 : ℝ) ≤ 0.95852)
    (worth_continuous.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) (show (0.0018 : ℝ) ∈ Ioo _ _ from
        ⟨v4, v3⟩)
  have a1 : 0 < p1 := by linarith [hp1.1]
  have a2 : p2 < 1 := by linarith [hp2.2]
  -- convexity between three points on one side of the peak
  have three : ∀ {x y z : ℝ}, x < y → y < z → ((x ≤ peak ∧ z ≤ peak) ∨ (peak ≤ x ∧ peak ≤ z)) →
      (z - x) * worth y ≤ (z - y) * worth x + (y - x) * worth z := by
    intro x y z hxy hyz h
    have hd : 0 < z - x := by linarith
    have k := worth_convex (p := x) (q := z) (s := (z - y) / (z - x)) (t := (y - x) / (z - x))
      (div_nonneg (by linarith) hd.le) (div_nonneg (by linarith) hd.le) (by field_simp; ring) h
    have e : (z - y) / (z - x) * x + (y - x) / (z - x) * z = y := by field_simp; ring
    rw [e] at k
    have := mul_le_mul_of_nonneg_left k hd.le
    refine this.trans (le_of_eq ?_)
    field_simp
  refine ⟨p1, p2, hp1, hp2, ?_, ?_, fun p hp => ?_⟩
  · rw [abs_le]; constructor <;> linarith [hp1.1, hp1.2]
  · rw [abs_le]; constructor <;> linarith [hp2.1, hp2.2]
  · have left : ∀ p, 0 ≤ p → p ≤ peak → (0.0018 < worth p ↔ p1 < p) := by
      intro p hp0 hpk
      rcases lt_trichotomy p p1 with h | h | h
      · refine ⟨fun hw => ?_, fun hw => absurd hw (not_lt.2 h.le)⟩
        exfalso
        rcases hp0.eq_or_lt with e | hp0
        · rw [← e] at hw; linarith
        · have := three hp0 h (Or.inl ⟨h0.le, by linarith [hp1.2]⟩)
          rw [z1] at this
          nlinarith
      · rw [h, z1]
        simp
      · refine ⟨fun _ => h, fun _ => ?_⟩
        have := three a1 h (Or.inl ⟨h0.le, hpk⟩)
        rw [z1] at this
        by_contra hn
        have hn' := not_lt.1 hn
        nlinarith
    have right : ∀ p, p ≤ 1 → peak ≤ p → (0.0018 < worth p ↔ p < p2) := by
      intro p hp0 hpk
      rcases lt_trichotomy p p2 with h | h | h
      · refine ⟨fun _ => h, fun _ => ?_⟩
        have := three h a2 (Or.inr ⟨hpk, h1.le⟩)
        rw [z2] at this
        by_contra hn
        have hn' := not_lt.1 hn
        nlinarith
      · rw [h, z2]
        simp
      · refine ⟨fun hw => ?_, fun hw => absurd hw (not_lt.2 h.le)⟩
        exfalso
        rcases hp0.eq_or_lt with e | hp0
        · rw [e] at hw; linarith
        · have := three h hp0 (Or.inr ⟨by linarith [hp2.1], h1.le⟩)
          rw [z2] at this
          nlinarith
    rcases le_total p peak with h | h
    · rw [left p hp.1 h]
      exact ⟨fun k => ⟨k, by linarith [hp2.1]⟩, fun k => k.1⟩
    · rw [right p hp.2 h]
      exact ⟨fun k => ⟨by linarith [hp1.2], k⟩, fun k => k.2⟩

/-! ## Part 3: the probability of a purchase -/

/-- Probability of market 1 given the price score `z`, which is `N(0, 1)` in market 0 and `N(d, 1)` in market 1. -/
noncomputable def postOf (d z : ℝ) : ℝ :=
  gaussianPDFReal d 1 z / (gaussianPDFReal 0 1 z + gaussianPDFReal d 1 z)

theorem postOf_eq (d z : ℝ) : postOf d z = 1 / (1 + Real.exp (d ^ 2 / 2 - d * z)) := by
  have h0 := gaussianPDFReal_pos 0 1 z one_ne_zero
  have h1 := gaussianPDFReal_pos d 1 z one_ne_zero
  have e : gaussianPDFReal 0 1 z = gaussianPDFReal d 1 z * Real.exp (d ^ 2 / 2 - d * z) := by
    simp only [gaussianPDFReal, NNReal.coe_one]
    rw [mul_assoc (√(2 * Real.pi * 1))⁻¹, ← Real.exp_add]
    congr 2
    ring
  unfold postOf
  rw [e, show gaussianPDFReal d 1 z * Real.exp (d ^ 2 / 2 - d * z) + gaussianPDFReal d 1 z =
    gaussianPDFReal d 1 z * (1 + Real.exp (d ^ 2 / 2 - d * z)) by ring, ← div_div, div_self h1.ne']

/-- The score at which the probability of market 1 is `p`. -/
noncomputable def scoreAt (d p : ℝ) : ℝ := d / 2 + Real.log (p / (1 - p)) / d

theorem postOf_lt_iff {d p : ℝ} (hd : 0 < d) (hp : p ∈ Ioo (0 : ℝ) 1) (z : ℝ) :
    (p < postOf d z ↔ scoreAt d p < z) ∧ (postOf d z < p ↔ z < scoreAt d p) := by
  have hq : 0 < p / (1 - p) := div_pos hp.1 (by linarith [hp.2])
  have q1 : 0 < 1 - p := by linarith [hp.2]
  have pe := Real.exp_pos (d ^ 2 / 2 - d * z)
  have hl : Real.log ((1 - p) / p) = -Real.log (p / (1 - p)) := by rw [← Real.log_inv, inv_div]
  have s : scoreAt d p * d = d ^ 2 / 2 + Real.log (p / (1 - p)) := by
    unfold scoreAt
    field_simp
  constructor
  · rw [postOf_eq, lt_div_iff₀ (by linarith)]
    have a : p * (1 + Real.exp (d ^ 2 / 2 - d * z)) < 1 ↔ Real.exp (d ^ 2 / 2 - d * z) < (1 - p) / p := by
      rw [lt_div_iff₀ hp.1]
      constructor <;> intro h <;> linarith
    rw [a, ← Real.lt_log_iff_exp_lt (div_pos q1 hp.1), hl]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith [mul_lt_mul_of_pos_right h hd]
  · rw [postOf_eq, div_lt_iff₀ (by linarith)]
    have a : 1 < p * (1 + Real.exp (d ^ 2 / 2 - d * z)) ↔ (1 - p) / p < Real.exp (d ^ 2 / 2 - d * z) := by
      rw [div_lt_iff₀ hp.1]
      constructor <;> intro h <;> linarith
    rw [a, ← Real.log_lt_iff_lt_exp (div_pos q1 hp.1), hl]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith [mul_lt_mul_of_pos_right h hd]

theorem gaussian_Ioo (m : ℝ) {a b : ℝ} (hab : a < b) : (gaussianReal m 1).real (Ioo a b) = stdCdf (b - m) - stdCdf
    (a - m) := by
  have k := gaussianReal_tails m (v := 1) one_pos (by norm_num)
  have e : (gaussianReal m 1).real (Ioo a b) = (gaussianReal m 1).real (Iic b) - (gaussianReal m 1).real (Iic a) := by
    have := nullSingletonClass_gaussianReal (μ := m) (v := 1) one_ne_zero
    rw [measureReal_congr (Ioo_ae_eq_Ioc (μ := gaussianReal m 1)), ← Iic_sdiff_Iic,
      measureReal_sdiff (Iic_subset_Iic.2 hab.le) measurableSet_Iic]
  rw [e, (k b).2, (k a).2, div_one, div_one]

/-- **The supervisor buys with probability `0.39`** at `10⁶` price responses and the fee `0.0018`: the probability,
over the
two markets and the price score, that two reports are worth more than the fee given the prices. -/
theorem purchase_probability : let d := √((1000000 : ℕ) : ℝ) * sepOne
    let buy := {z : ℝ | 0.0018 < worth (postOf d z)}
    |1 / 2 * ((gaussianReal 0 1).real buy + (gaussianReal d 1).real buy) - 0.39| ≤ 0.005 := by
  intro d buy
  obtain ⟨p1, p2, h1, h2, -, -, band⟩ := purchase_band
  have hd : 0 < d := mul_pos (Real.sqrt_pos.2 (by norm_num)) sepOne_pos
  have dI : In d _ := (In.natCast 1000000).sqrt.mul sepOne_enc
  have P1 : In p1 _ := (In.sci 24915 5).between (In.sci 24916 5) h1.1.le h1.2.le
  have P2 : In p2 _ := (In.sci 95851 5).between (In.sci 95852 5) h2.1.le h2.2.le
  have m1 : p1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have m2 : p2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have inv1 : In (Real.log (p1 / (1 - p1))) _ :=
    (((In.one.sub P1).div P1).log 120).neg.congr (by rw [← Real.log_inv, inv_div])
  have inv2 : In (Real.log (p2 / (1 - p2))) _ := ((In.ofNat 2).mul (((P2.div (In.one.sub P2)).sqrt).log 120)).congr (by
    rw [Real.log_sqrt (div_nonneg m2.1.le (by linarith [m2.2]))]
    ring)
  have S1 : In (scoreAt d p1) _ := (dI.div (In.ofNat 2)).add (inv1.div dI)
  have S2 : In (scoreAt d p2) _ := (dI.div (In.ofNat 2)).add (inv2.div dI)
  have hlt : scoreAt d p1 < scoreAt d p2 := S1.lt S2 (by decide +kernel)
  have e : buy = Ioo (scoreAt d p1) (scoreAt d p2) := by
    ext z
    have r : postOf d z ∈ Icc (0 : ℝ) 1 := by
      rw [postOf_eq]
      have := Real.exp_pos (d ^ 2 / 2 - d * z)
      exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
    show 0.0018 < worth (postOf d z) ↔ _
    rw [band _ r, (postOf_lt_iff hd m1 z).1, (postOf_lt_iff hd m2 z).2]
    rfl
  rw [e, gaussian_Ioo 0 hlt, gaussian_Ioo d hlt, sub_zero, sub_zero]
  have F1 := S1.phi 40
  have F2 := S2.phi 40
  have F3 := (S1.sub dI).phi 40
  have F4 := (S2.sub dI).phi 40
  cert

end Paper1Revision95F
