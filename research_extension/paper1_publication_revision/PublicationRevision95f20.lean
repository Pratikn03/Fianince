import PublicationRevision95c9
import PublicationRevision95c10

/-!
# Paper 1, Revision 95f20: closed-form tables of the Technical Appendix

* Part 1: Table tab:auditfine, the value of class tags with audits and fines as a share of the audit-trail value, from
  `Paper1Revision95C.appendix_T19_1_ii` and `appendix_T19_1_iii`.
* Part 2: Table tab:mindiscount, the smallest discount factor of `Paper1Revision95C.appendix_T19_2_ii`.
* Part 3: the columns `ρ` and `R²_n` of Table tab:aggregation.
* Part 4: the weights, contributions and budgets of Table tab:hetimpact.
-/

namespace Paper1Revision95F

open Set Paper1Revision95C

/-! ## Part 1: audits and fines -/

/-- Share of the audit-trail value that class tags attain at the expected fine `π`, with `n_H = -1` and `b_H = 0.5`. -/
noncomputable def tagShare (χ nB c π : ℝ) : ℝ := VC χ (-1) nB (1 / 2) c π / VA χ (-1) nB

/-- One row: the four entries below the threshold, and the value one at and above it. -/
def TagRow (χ nB c p0 p1 p2 p3 : ℝ) : Prop :=
  0 < tagShare χ nB c 0 ∧ |tagShare χ nB c 0 - p0| ≤ 0.0005 ∧ |tagShare χ nB c (1 / 8) - p1| ≤ 0.0005 ∧
  |tagShare χ nB c (1 / 4) - p2| ≤ 0.0005 ∧ |tagShare χ nB c (3 / 8) - p3| ≤ 0.0005 ∧
  tagShare χ nB c (1 / 2) = 1 ∧ tagShare χ nB c (5 / 8) = 1

theorem game1 : TagGame (3 / 10) (-1) 1 (1 / 2) := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem game2 : TagGame (3 / 5) (-1) (1 / 2) (1 / 2) := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

theorem share_above {χ nB c π : ℝ} (hG : TagGame χ (-1) nB (1 / 2)) (hc : 0 < c) (hπ : 1 / 2 ≤ π) :
    tagShare χ nB c π = 1 := by
  unfold tagShare
  rw [(appendix_T19_1_ii hG hc (by linarith)).1.2 hπ]
  exact div_self (VA_pos hG).ne'

/-- Economy 1 (`n̄ ≥ 0`) below the threshold. -/
theorem share_high {c π : ℝ} (hc : 0 < c) (h0 : 0 ≤ π) (h1 : π < 1 / 2) : tagShare (3 / 10) 1 c π =
    π / (1 / 2) + (1 - π / c) * eHigh (-1) (1 / 2) c π - eHigh (-1) (1 / 2) c π ^ 2 / (2 * gPar (-1) (1 / 2) c) := by
  have e := ((appendix_T19_1_iii game1 hc h0 h1).1 (by norm_num)).2.2.1
  unfold tagShare
  rw [e, show VA (3 / 10) (-1) 1 = 3 / 10 by norm_num [VA, cutValue]]
  ring

/-- Economy 2 (`n̄ < 0`) below the threshold. -/
theorem share_low {c π : ℝ} (hc : 0 < c) (h0 : 0 ≤ π) (h1 : π < 1 / 2) : tagShare (3 / 5) (1 / 2) c π =
    π / (1 / 2) + (1 - 3 * π / c) * eLow (3 / 5) (-1) (1 / 2) (1 / 2) c π -
      3 * eLow (3 / 5) (-1) (1 / 2) (1 / 2) c π ^ 2 / (2 * gPar (-1) (1 / 2) c) := by
  have e := ((appendix_T19_1_iii game2 hc h0 h1).2 (by norm_num)).2.2.1
  unfold tagShare
  rw [e, show VA (3 / 5) (-1) (1 / 2) = 1 / 5 by norm_num [VA, cutValue]]
  ring

/-- **Table tab:auditfine, Economy 1**, at the routing costs `10⁻⁴`, `10⁻²`, `1`, `100`. -/
theorem audit_table_1 : TagRow (3 / 10) 1 (1 / 10000) 0 0.250 0.500 0.750 ∧
    TagRow (3 / 10) 1 (1 / 100) 0.004 0.250 0.500 0.750 ∧
    TagRow (3 / 10) 1 (1) 0.400 0.556 0.719 0.867 ∧
    TagRow (3 / 10) 1 (100) 0.994 0.996 0.997 0.999 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, share_above game1 (by norm_num) le_rfl, share_above game1 (by norm_num) (by norm_num)⟩
  all_goals
    rw [share_high (by norm_num) (by norm_num) (by norm_num)]
    norm_num [eHigh, gPar, abs_le, min_def, max_def]

/-- **Table tab:auditfine, Economy 2**, at the routing costs `10⁻⁴`, `10⁻²`, `1`, `100`. -/
theorem audit_table_2 : TagRow (3 / 5) (1 / 2) (1 / 10000) 0 0.250 0.500 0.750 ∧
    TagRow (3 / 5) (1 / 2) (1 / 100) 0.001 0.250 0.500 0.750 ∧
    TagRow (3 / 5) (1 / 2) (1) 0.133 0.302 0.508 0.750 ∧
    TagRow (3 / 5) (1 / 2) (100) 0.981 0.987 0.992 0.996 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, share_above game2 (by norm_num) le_rfl, share_above game2 (by norm_num) (by norm_num)⟩
  all_goals
    rw [share_low (by norm_num) (by norm_num) (by norm_num)]
    norm_num [eLow, gPar, abs_le, min_def, max_def]

/-! ## Part 2: the smallest discount factor -/

/-- The condition of Proposition T19.2(ii) for separation, with the loss `B = β L`. -/
def Separates (β L : ℝ) (T : ℕ∞) (δ : ℝ) : Prop := L ≤ δ * annuity δ T * (β * L - L)

/-- `p` is the smallest discount factor at which the group separates, to three digits. -/
def Smallest (β : ℝ) (T : ℕ∞) (p : ℝ) : Prop :=
  ∃ d ∈ Ioo (0 : ℝ) 1, |d - p| ≤ 0.0005 ∧ ∀ L : ℝ, 0 < L → ∀ δ ∈ Ioo (0 : ℝ) 1, Separates β L T δ ↔ d ≤ δ

theorem annuity_sum {δ : ℝ} (h : δ < 1) (T : ℕ) : annuity δ (T : ℕ∞) = ∑ s ∈ Finset.range T, δ ^ s := by
  unfold annuity skip
  rw [ite_eq_right (ENat.natCast_ne_top T), ENat.toNat_natCast, geom_sum_eq h.ne, ← neg_div_neg_eq]
  congr 1 <;> ring

theorem separates_iff {β L δ : ℝ} (hL : 0 < L) (h : δ < 1) (T : ℕ) :
    Separates β L (T : ℕ∞) δ ↔ 1 ≤ δ * (∑ s ∈ Finset.range T, δ ^ s) * (β - 1) := by
  unfold Separates
  rw [annuity_sum h]
  constructor
  · intro k
    refine le_of_mul_le_mul_right ?_ hL
    linarith
  · intro k
    have := mul_le_mul_of_nonneg_right k hL.le
    linarith

theorem smallest_finite {β p l u : ℝ} {T : ℕ} (hT : 0 < T) (hβ : 1 < β) (hl : 0 < l) (hlu : l < u) (hu : u < 1)
    (h0 : l * (∑ s ∈ Finset.range T, l ^ s) * (β - 1) < 1) (h1 : 1 < u * (∑ s ∈ Finset.range T, u ^ s) * (β - 1))
    (hp : |l - p| ≤ 0.0005) (hp' : |u - p| ≤ 0.0005) : Smallest β (T : ℕ∞) p := by
  set f : ℝ → ℝ := fun x => x * (∑ s ∈ Finset.range T, x ^ s) * (β - 1) with hf
  have mono : StrictMonoOn f (Ici 0) := by
    intro x hx y hy hxy
    have hx0 : (0 : ℝ) ≤ x := hx
    have s1 : ∑ s ∈ Finset.range T, x ^ s ≤ ∑ s ∈ Finset.range T, y ^ s :=
      Finset.sum_le_sum fun s _ => pow_le_pow_left₀ hx0 hxy.le s
    have s0 : 0 < ∑ s ∈ Finset.range T, y ^ s := by
      refine Finset.sum_pos' (fun s _ => pow_nonneg (hx0.trans hxy.le) s) ⟨0, Finset.mem_range.2 hT, by simp⟩
    have k : x * ∑ s ∈ Finset.range T, x ^ s < y * ∑ s ∈ Finset.range T, y ^ s :=
      (mul_le_mul_of_nonneg_left s1 hx0).trans_lt (mul_lt_mul_of_pos_right hxy s0)
    exact mul_lt_mul_of_pos_right k (by linarith)
  have cont : Continuous f := by fun_prop
  obtain ⟨d, hd, e⟩ := intermediate_value_Ioo hlu.le cont.continuousOn (show (1 : ℝ) ∈ Ioo (f l) (f u) from ⟨h0, h1⟩)
  have a := abs_le.1 hp
  have b := abs_le.1 hp'
  refine ⟨d, ⟨hl.trans hd.1, hd.2.trans hu⟩, abs_le.2 ⟨by linarith [hd.1], by linarith [hd.2]⟩, fun L hL δ hδ => ?_⟩
  rw [separates_iff hL hδ.2]
  change 1 ≤ f δ ↔ _
  rw [← e]
  exact mono.le_iff_le (hl.trans hd.1).le hδ.1.le

theorem smallest_permanent {β p : ℝ} (hβ : 1 < β) (hp : |1 / β - p| ≤ 0.0005) : Smallest β ⊤ p := by
  have b0 : 0 < β := by linarith
  refine ⟨1 / β, ⟨by positivity, (div_lt_one b0).2 hβ⟩, hp, fun L hL δ hδ => ?_⟩
  have h1 : 0 < 1 - δ := sub_pos.2 hδ.2
  unfold Separates annuity skip
  rw [ite_eq_left rfl, sub_zero, div_le_iff₀ b0, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ h1]
  constructor
  · intro k
    refine le_of_mul_le_mul_right ?_ hL
    linarith
  · intro k
    have := mul_le_mul_of_nonneg_right k hL.le
    linarith

theorem never_one {β L δ : ℝ} (hL : 0 < L) (hβ : β ≤ 2) (hδ : δ ∈ Ioo (0 : ℝ) 1) : ¬ Separates β L
    ((1 : ℕ) : ℕ∞) δ := by
  rw [separates_iff hL hδ.2, not_le]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
  nlinarith [hδ.1, hδ.2]

/-- **Table tab:mindiscount**: at `B/L = 1.5`: none, `0.709`, `0.667`, `0.667`; at `2`: none, `0.509`, `0.500`,
`0.500`; at
`4`: `0.333`, `0.250`, `0.250`, `0.250`, for restrictions of `1`, `5`, `20` periods and permanent ones. -/
theorem discount_table :
    ((∀ L : ℝ, 0 < L → ∀ δ ∈ Ioo (0 : ℝ) 1, ¬ Separates 1.5 L ((1 : ℕ) : ℕ∞) δ) ∧ Smallest 1.5 ((5 : ℕ) : ℕ∞) 0.709 ∧
      Smallest 1.5 ((20 : ℕ) : ℕ∞) 0.667 ∧ Smallest 1.5 ⊤ 0.667) ∧
    ((∀ L : ℝ, 0 < L → ∀ δ ∈ Ioo (0 : ℝ) 1, ¬ Separates 2 L ((1 : ℕ) : ℕ∞) δ) ∧ Smallest 2 ((5 : ℕ) : ℕ∞) 0.509 ∧
      Smallest 2 ((20 : ℕ) : ℕ∞) 0.500 ∧ Smallest 2 ⊤ 0.500) ∧
    (Smallest 4 ((1 : ℕ) : ℕ∞) 0.333 ∧ Smallest 4 ((5 : ℕ) : ℕ∞) 0.250 ∧ Smallest 4 ((20 : ℕ) : ℕ∞) 0.250 ∧
      Smallest 4 ⊤ 0.250) := by
  refine ⟨⟨fun L hL δ hδ => never_one hL (by norm_num) hδ, ?_, ?_, ?_⟩,
    ⟨fun L hL δ hδ => never_one hL le_rfl hδ, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact smallest_finite (l := 0.7089) (u := 0.7091) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) (by norm_num [abs_le])
      (by norm_num [abs_le])
  · exact smallest_finite (l := 0.6667) (u := 0.6668) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) (by norm_num [abs_le])
      (by norm_num [abs_le])
  · exact smallest_permanent (by norm_num) (by norm_num [abs_le])
  · exact smallest_finite (l := 0.5086) (u := 0.5087) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) (by norm_num [abs_le])
      (by norm_num [abs_le])
  · exact smallest_finite (l := 0.4999) (u := 0.5001) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) (by norm_num [abs_le])
      (by norm_num [abs_le])
  · exact smallest_permanent (by norm_num) (by norm_num [abs_le])
  · exact smallest_finite (l := 0.3333) (u := 0.3334) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) (by norm_num [abs_le])
      (by norm_num [abs_le])
  · exact smallest_finite (l := 0.2501) (u := 0.2502) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) (by norm_num [abs_le])
      (by norm_num [abs_le])
  · exact smallest_finite (l := 0.2499) (u := 0.2501) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) (by norm_num [abs_le])
      (by norm_num [abs_le])
  · exact smallest_permanent (by norm_num) (by norm_num [abs_le])

/-! ## Part 3: persistence and predictable share of the one-class minute economy -/

/-- Impulse response `ψ_m = ∑_{j=1}^m c_j ψ_{m-j}` with `c_j = S (1 - r) r^(j-1)` (one class, `a = 0`). -/
def IsMinuteResponse (S r : ℝ) (ψ : ℕ → ℝ) : Prop :=
  ψ 0 = 1 ∧ ∀ m, ψ (m + 1) = ∑ j ∈ Finset.range (m + 1), S * (1 - r) * r ^ j * ψ (m - j)

/-- The persistence `ρ = 1 - (1 - S)(1 - r)` (`Paper1Revision76.one_class_root`). -/
def persist (S r : ℝ) : ℝ := 1 - (1 - S) * (1 - r)

theorem minute_response {S r : ℝ} {ψ : ℕ → ℝ} (h : IsMinuteResponse S r ψ) :
    ∀ m, ψ (m + 1) = S * (1 - r) * persist S r ^ m := by
  have step : ∀ m, ψ (m + 2) = persist S r * ψ (m + 1) := by
    intro m
    rw [h.2 (m + 1), Finset.sum_range_succ']
    have e : ∑ j ∈ Finset.range (m + 1), S * (1 - r) * r ^ (j + 1) * ψ (m + 1 - (j + 1)) = r * ψ (m + 1) := by
      rw [h.2 m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_sub_add_right, pow_succ]
      ring
    rw [e, Nat.sub_zero, pow_zero]
    unfold persist
    ring
  intro m
  induction m with
  | zero => rw [h.2 0]; simp [h.1]
  | succ m ih => rw [step, ih, pow_succ]; ring

/-- `R²_n = ∑_{m ≥ n} ψ_m² / ∑_{m ≥ 0} ψ_m²`. -/
noncomputable def shareR (ψ : ℕ → ℝ) (n : ℕ) : ℝ := (∑' m, ψ (n + m) ^ 2) / ∑' m, ψ m ^ 2

/-- Closed form for one class. -/
theorem shareR_eq {S r : ℝ} {ψ : ℕ → ℝ} (h : IsMinuteResponse S r ψ) (hp0 : 0 ≤ persist S r) (hp1 : persist S r < 1)
    (n : ℕ) : shareR ψ (n + 1) = (S * (1 - r)) ^ 2 * (persist S r ^ 2) ^ n / (1 - persist S r ^ 2 + (S *
        (1 - r)) ^ 2) := by
  set p := persist S r
  have q1 : p ^ 2 < 1 := by nlinarith
  have hs : HasSum (fun m => (p ^ 2) ^ m) (1 - p ^ 2)⁻¹ := hasSum_geometric_of_lt_one (sq_nonneg p) q1
  have t : ∀ k, HasSum (fun m => ψ (k + 1 + m) ^ 2) ((S * (1 - r)) ^ 2 * (p ^ 2) ^ k * (1 - p ^ 2)⁻¹) := by
    intro k
    refine (hs.mul_left ((S * (1 - r)) ^ 2 * (p ^ 2) ^ k)).congr_fun ?_ |> id
    intro m
    rw [show k + 1 + m = k + m + 1 by ring, minute_response h, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    ring
  have all : HasSum (fun m => ψ m ^ 2) ((S * (1 - r)) ^ 2 * (1 - p ^ 2)⁻¹ + 1) := by
    have k := t 0
    simp only [zero_add, pow_zero, mul_one] at k
    have k' : HasSum (fun m => ψ (m + 1) ^ 2) ((S * (1 - r)) ^ 2 * (1 - p ^ 2)⁻¹) := by
      simpa only [add_comm 1] using k
    have := (hasSum_nat_add_iff (f := fun m => ψ m ^ 2) 1).1 k'
    simpa [h.1] using this
  have d : 0 < 1 - p ^ 2 := by linarith
  unfold shareR
  rw [(t n).tsum_eq, all.tsum_eq]
  field_simp
  rw [add_comm]

/-- A memory with the half-life `h`: `r ≥ 0` and `r^h = 1/2`. -/
def HalfLife (h : ℕ) (r : ℝ) : Prop := 0 ≤ r ∧ r ^ h = 1 / 2

theorem halfLife_between {h : ℕ} (hh : h ≠ 0) {r l u : ℝ} (hr : HalfLife h r) (hl : l ^ h ≤ 1 / 2) (hu0 : 0 ≤ u)
    (hu : 1 / 2 ≤ u ^ h) : l ≤ r ∧ r ≤ u := by
  constructor
  · by_contra hn
    have := pow_lt_pow_left₀ (not_le.1 hn) hr.1 hh
    rw [hr.2] at this
    linarith
  · by_contra hn
    have := pow_lt_pow_left₀ (not_le.1 hn) hu0 hh
    rw [hr.2] at this
    linarith

/-- Bounds on the two columns from bounds on the memory, at `S = 0.75` and `n = k + 1`. -/
theorem minute_row (k : ℕ) {r l u p e q eq : ℝ} {ψ : ℕ → ℝ} (h : IsMinuteResponse (3 / 4) r ψ) (hl : 0 ≤ l)
    (h1 : l ≤ r) (h2 : r ≤ u)
    (hu : u < 1) (p1 : p - e ≤ persist (3 / 4) l) (p2 : persist (3 / 4) u ≤ p + e)
    (q1 : (q - eq) * (1 - persist (3 / 4) l ^ 2 + (3 / 4 * (1 - l)) ^ 2) ≤
      (3 / 4 * (1 - u)) ^ 2 * (persist (3 / 4) l ^ 2) ^ k) (hq : 0 ≤ q - eq)
    (q2 : (3 / 4 * (1 - l)) ^ 2 * (persist (3 / 4) u ^ 2) ^ k ≤
      (q + eq) * (1 - persist (3 / 4) u ^ 2 + (3 / 4 * (1 - u)) ^ 2)) :
    |persist (3 / 4) r - p| ≤ e ∧ |shareR ψ (k + 1) - q| ≤ eq := by
  have m1 : persist (3 / 4) l ≤ persist (3 / 4) r := by unfold persist; linarith
  have m2 : persist (3 / 4) r ≤ persist (3 / 4) u := by unfold persist; linarith
  have m0 : 0 ≤ persist (3 / 4) l := by unfold persist; linarith
  have m3 : persist (3 / 4) u < 1 := by unfold persist; linarith
  have r0 := m0.trans m1
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  rw [shareR_eq h r0 (m2.trans_lt m3) k]
  set x := persist (3 / 4) r
  set xl := persist (3 / 4) l
  set xu := persist (3 / 4) u
  have s1 : xl ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ m0 m1 2
  have s2 : x ^ 2 ≤ xu ^ 2 := pow_le_pow_left₀ r0 m2 2
  have s3 : xu ^ 2 < 1 := by nlinarith
  have c1 : (3 / 4 * (1 - u)) ^ 2 ≤ (3 / 4 * (1 - r)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have c2 : (3 / 4 * (1 - r)) ^ 2 ≤ (3 / 4 * (1 - l)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have t1 : (xl ^ 2) ^ k ≤ (x ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg _) s1 k
  have t2 : (x ^ 2) ^ k ≤ (xu ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg _) s2 k
  have dpos : 0 < 1 - x ^ 2 + (3 / 4 * (1 - r)) ^ 2 := by
    have := sq_nonneg (3 / 4 * (1 - r))
    linarith
  have qe : 0 ≤ q + eq := by
    have a : 0 ≤ (3 / 4 * (1 - l)) ^ 2 * (xu ^ 2) ^ k := by positivity
    have b : 0 < 1 - xu ^ 2 + (3 / 4 * (1 - u)) ^ 2 := by
      have := sq_nonneg (3 / 4 * (1 - u))
      linarith
    exact nonneg_of_mul_nonneg_left (a.trans q2) b
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ dpos]
    calc (q - eq) * (1 - x ^ 2 + (3 / 4 * (1 - r)) ^ 2) ≤ (q - eq) * (1 - xl ^ 2 + (3 / 4 * (1 - l)) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hq
      _ ≤ (3 / 4 * (1 - u)) ^ 2 * (xl ^ 2) ^ k := q1
      _ ≤ _ := mul_le_mul c1 t1 (by positivity) (by positivity)
  · rw [sub_le_iff_le_add, add_comm eq q, div_le_iff₀ dpos]
    calc (3 / 4 * (1 - r)) ^ 2 * (x ^ 2) ^ k ≤ (3 / 4 * (1 - l)) ^ 2 * (xu ^ 2) ^ k :=
          mul_le_mul c2 t2 (by positivity) (by positivity)
      _ ≤ (q + eq) * (1 - xu ^ 2 + (3 / 4 * (1 - u)) ^ 2) := q2
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) qe

set_option exponentiation.threshold 2000 in
/-- **Columns `ρ` and `R²_n` of Table tab:aggregation** (`S = 0.75`, `n = 390`, half-lives of `1` to `1,950` minutes):
five and
two digits. -/
theorem aggregation_table {r : ℝ} {ψ : ℕ → ℝ} (h : IsMinuteResponse (3 / 4) r ψ) :
    (HalfLife 1 r → |persist (3 / 4) r - 0.87500| ≤ 0.000005 ∧ |shareR ψ 390 - (29 / 10 ^ 47)| ≤ (1 / (2 * 10 ^ 47))) ∧
    (HalfLife 5 r → |persist (3 / 4) r - 0.96764| ≤ 0.000005 ∧ |shareR ψ 390 - (99 / 10 ^ 14)| ≤ (1 / (2 * 10 ^ 14))) ∧
    (HalfLife 15 r → |persist (3 / 4) r - 0.98871| ≤ 0.000005 ∧ |shareR ψ 390 - (71 / 10 ^ 7)| ≤ (1 / (2 * 10 ^ 7))) ∧
    (HalfLife 30 r → |persist (3 / 4) r - 0.99429| ≤ 0.000005 ∧ |shareR ψ 390 - (29 / 10 ^ 5)| ≤ (1 / (2 * 10 ^ 5))) ∧
    (HalfLife 60 r → |persist (3 / 4) r - 0.99713| ≤ 0.000005 ∧ |shareR ψ 390 - (14 / 10 ^ 4)| ≤ (1 / (2 * 10 ^ 4))) ∧
    (HalfLife 120 r → |persist (3 / 4) r - 0.99856| ≤ 0.000005 ∧ |shareR ψ 390 - (21 / 10 ^ 4)| ≤ (1 / (2 * 10 ^ 4))) ∧
    (HalfLife 240 r → |persist (3 / 4) r - 0.99928| ≤ 0.000005 ∧ |shareR ψ 390 - (18 / 10 ^ 4)| ≤ (1 / (2 * 10 ^ 4))) ∧
    (HalfLife 390 r → |persist (3 / 4) r - 0.99956| ≤ 0.000005 ∧ |shareR ψ 390 - (14 / 10 ^ 4)| ≤ (1 / (2 * 10 ^ 4))) ∧
    (HalfLife 780 r → |persist (3 / 4) r - 0.99978| ≤ 0.000005 ∧ |shareR ψ 390 - (84 / 10 ^ 5)| ≤ (1 / (2 * 10 ^ 5))) ∧
    (HalfLife 1950 r → |persist (3 / 4) r - 0.99991| ≤ 0.000005 ∧ |shareR ψ 390 - (37 / 10 ^ 5)| ≤ (1 /
        (2 * 10 ^ 5))) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_,
      fun k => ?_, fun k => ?_⟩
  · obtain ⟨a, b⟩ := halfLife_between (h := 1) (l := 1 / 2) (u := 1 / 2) (by norm_num) k (by norm_num)
      (by norm_num) (by norm_num)
    exact minute_row 389 h (by norm_num) a b (by norm_num) (by norm_num [persist]) (by norm_num [persist])
      (by norm_num [persist]) (by norm_num) (by norm_num [persist])
  · obtain ⟨a, b⟩ := halfLife_between (h := 5) (l := 870550563296 / 1000000000000) (u := 870550563297 / 1000000000000)
      (by norm_num) k (by norm_num)
      (by norm_num) (by norm_num)
    exact minute_row 389 h (by norm_num) a b (by norm_num) (by norm_num [persist]) (by norm_num [persist])
      (by norm_num [persist]) (by norm_num) (by norm_num [persist])
  · obtain ⟨a, b⟩ := halfLife_between (h := 15) (l := 954841603910 / 1000000000000)
      (u := 954841603911 / 1000000000000) (by norm_num) k (by norm_num)
      (by norm_num) (by norm_num)
    exact minute_row 389 h (by norm_num) a b (by norm_num) (by norm_num [persist]) (by norm_num [persist])
      (by norm_num [persist]) (by norm_num) (by norm_num [persist])
  · obtain ⟨a, b⟩ := halfLife_between (h := 30) (l := 977159968434 / 1000000000000)
      (u := 977159968435 / 1000000000000) (by norm_num) k (by norm_num)
      (by norm_num) (by norm_num)
    exact minute_row 389 h (by norm_num) a b (by norm_num) (by norm_num [persist]) (by norm_num [persist])
      (by norm_num [persist]) (by norm_num) (by norm_num [persist])
  · obtain ⟨a, b⟩ := halfLife_between (h := 60) (l := 988514020352 / 1000000000000)
      (u := 988514020353 / 1000000000000) (by norm_num) k (by norm_num)
      (by norm_num) (by norm_num)
    exact minute_row 389 h (by norm_num) a b (by norm_num) (by norm_num [persist]) (by norm_num [persist])
      (by norm_num [persist]) (by norm_num) (by norm_num [persist])
  · obtain ⟨a, b⟩ := halfLife_between (h := 120) (l := 994240423817 / 1000000000000)
      (u := 994240423818 / 1000000000000) (by norm_num) k (by norm_num)
      (by norm_num) (by norm_num)
    exact minute_row 389 h (by norm_num) a b (by norm_num) (by norm_num [persist]) (by norm_num [persist])
      (by norm_num [persist]) (by norm_num) (by norm_num [persist])
  · obtain ⟨a, b⟩ := halfLife_between (h := 240) (l := 997116053334 / 1000000000000)
      (u := 997116053335 / 1000000000000) (by norm_num) k (by norm_num)
      (by norm_num) (by norm_num)
    exact minute_row 389 h (by norm_num) a b (by norm_num) (by norm_num [persist]) (by norm_num [persist])
      (by norm_num [persist]) (by norm_num) (by norm_num [persist])
  · obtain ⟨a, b⟩ := halfLife_between (h := 390) (l := 998224278000 / 1000000000000)
      (u := 998224278001 / 1000000000000) (by norm_num) k (by norm_num)
      (by norm_num) (by norm_num)
    exact minute_row 389 h (by norm_num) a b (by norm_num) (by norm_num [persist]) (by norm_num [persist])
      (by norm_num [persist]) (by norm_num) (by norm_num [persist])
  · obtain ⟨a, b⟩ := halfLife_between (h := 780) (l := 999111744501 / 1000000000000)
      (u := 999111744502 / 1000000000000) (by norm_num) k (by norm_num)
      (by norm_num) (by norm_num)
    exact minute_row 389 h (by norm_num) a b (by norm_num) (by norm_num [persist]) (by norm_num [persist])
      (by norm_num [persist]) (by norm_num) (by norm_num [persist])
  · obtain ⟨a, b⟩ := halfLife_between (h := 1950) (l := 999644603075 / 1000000000000)
      (u := 999644603076 / 1000000000000) (by norm_num) k (by norm_num)
      (by norm_num) (by norm_num)
    exact minute_row 389 h (by norm_num) a b (by norm_num) (by norm_num [persist]) (by norm_num [persist])
      (by norm_num [persist]) (by norm_num) (by norm_num [persist])

/-! ## Part 4: class-specific impacts -/

/-- **Table tab:hetimpact**: impact-weighted weights `κ_i w_i`, contributions `κ_i w_i / (1 - r_i)`, the budget and the
budget after a
halt of dealers, for the two designs with memories `(0.35, 0.41, 0.33)`. -/
theorem hetimpact_table :
    (|(0.0035 * 0.24 : ℝ) - 0.00084| ≤ 0.000005 ∧ |(0.012 * 0.066 : ℝ) - 0.00079| ≤ 0.000005 ∧
      |(0.00037 * 0.022 : ℝ) - 0.0000081| ≤ 0.00000005) ∧
    (|(0.0035 * 0.24 / (1 - 0.35) : ℝ) - 0.0013| ≤ 0.00005 ∧ |(0.012 * 0.066 / (1 - 0.41) : ℝ) - 0.0013| ≤ 0.00005 ∧
      |(0.00037 * 0.022 / (1 - 0.33) : ℝ) - 0.000012| ≤ 0.0000005) ∧
    |(0.97 + 0.0035 * 0.24 / (1 - 0.35) + 0.012 * 0.066 / (1 - 0.41) + -0.00037 * -0.022 / (1 - 0.33) : ℝ) - 0.972647| ≤
      0.0000005 ∧
    |(0.97 + 0.0035 * 0.24 / (1 - 0.35) + 0.012 * 0.066 / (1 - 0.41) : ℝ) - 0.972635| ≤ 0.0000005 ∧
    ((0.5 * 0.3 : ℝ) = 0.15 ∧ (1.2 * 0.1 : ℝ) = 0.12 ∧ (-0.4 * 0.2 : ℝ) = -0.08) ∧
    (|(0.5 * 0.3 / (1 - 0.35) : ℝ) - 0.231| ≤ 0.0005 ∧ |(1.2 * 0.1 / (1 - 0.41) : ℝ) - 0.203| ≤ 0.0005 ∧
      |(-0.4 * 0.2 / (1 - 0.33) : ℝ) - -0.119| ≤ 0.0005) ∧
    |(0.3 + 0.5 * 0.3 / (1 - 0.35) + 1.2 * 0.1 / (1 - 0.41) + -0.4 * 0.2 / (1 - 0.33) : ℝ) - 0.6148| ≤ 0.00005 ∧
    |(0.3 + 0.5 * 0.3 / (1 - 0.35) + 1.2 * 0.1 / (1 - 0.41) : ℝ) - 0.7342| ≤ 0.00005 := by
  norm_num [abs_le]

end Paper1Revision95F
