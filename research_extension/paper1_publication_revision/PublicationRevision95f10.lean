import PublicationRevision95f7

/-!
# Paper 1, Revision 95f10: the numbers of Main Section 7.7 and of the two-class test

* Part 1: short enclosures of the separation per response, the two gaps and `log (b₀ / b₁)`.
* Part 2: the records of the example: `N` price responses, two reports, and both with independent errors.
* Part 3: `2.03 × 10⁶` repetitions for 5% errors, errors `0.106` and `0.039` of one and two reports.
* Part 4: Table tab:fee, the net gains at the fee `0.0018`, and the correlated scores of the supplement.
-/

namespace Paper1Revision95F

open MeasureTheory ProbabilityTheory Set Paper1Revision81 Paper1Revision52 Paper1Revision87
open scoped Nat

/-! ## Part 1: short enclosures -/

def Iv.sepJ : Iv := ⟨2999492592624848946545283086810, 2999492592624848946545309048295, true⟩
def Iv.b0J : Iv := ⟨66360856109702490208290201588436, 66360856109702490208290227549921, true⟩
def Iv.b1J : Iv := ⟨12478874372654235679853844445805, 12478874372654235679853870407290, true⟩
def Iv.LJ : Iv := ⟨2169173139870024183201149382280873, 2169173139870024183203745530710141, true⟩

theorem sepOne_enc : In sepOne Iv.sepJ := by
  unfold sepOne pairRecord
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [norm_priceRecord_sub]
  have w0 : In (0.2 / 2 : ℝ) _ := (In.sci 2 1).div (In.ofNat 2)
  have w1 : In (0.2 / 4 : ℝ) _ := (In.sci 2 1).div (In.ofNat 4)
  have w2 : In (3 * 0.2 / 4 : ℝ) _ := ((In.ofNat 3).mul (In.sci 2 1)).div (In.ofNat 4)
  have y : In (0.05 / √3 : ℝ) _ := (In.sci 5 2).div (In.ofNat 3).sqrt
  have c := In.sci 5 1
  exact ((((c.pow 2).mul (In.gap (In.sci 3 1) c w1 (c.sub (In.sci 5 2)) w2 (c.add ((In.sci 5 2).div (In.ofNat 3)))
    w0 (c.sub y) w0 (c.add y) 30)).sqrt).div (In.sci 1 2)).mono (by decide +kernel)

theorem b0_enc : In b0 Iv.b0J := by
  rw [b0_eq]
  refine In.mono (by enc) (by decide +kernel)

theorem b1_enc : In b1 Iv.b1J := by
  rw [b1_eq]
  refine In.mono (by enc) (by decide +kernel)

theorem b0_pos : 0 < b0 := In.zero.lt b0_enc (by decide +kernel)
theorem b1_pos : 0 < b1 := In.zero.lt b1_enc (by decide +kernel)
theorem sepOne_pos : 0 < sepOne := In.zero.lt sepOne_enc (by decide +kernel)

theorem logRatio_enc : In (Real.log (b0 / b1)) Iv.LJ := ((b0_enc.div b1_enc).log 280).mono (by decide +kernel)

theorem min_gap : min b0 b1 = b1 := min_eq_right (b1_enc.le b0_enc (by decide +kernel))

/-- The separation `2.31 × 10⁻³` of one price response, the risk `0.004807` with no record, the ratio `5.32`. -/
theorem small_numbers : |sepOne - 0.00231| ≤ 0.000005 ∧ |sepOne - 0.0023107| ≤ 0.00000005 ∧
    |min b0 b1 / 2 - 0.004807| ≤ 0.0000005 ∧ |b0 / b1 - 5.32| ≤ 0.005 := by
  have h1 := sepOne_enc
  have h2 := b0_enc
  have h3 := b1_enc
  rw [min_gap]
  exact ⟨by cert, by cert, by cert, by cert⟩

/-! ## Part 2: the records -/

/-- Feedback contribution `κ w₁` of the first class: `0.05` in economy 0 and `0.025` in economy 1. -/
noncomputable def contrib : Fin 2 → ℝ := ![0.5 * (0.2 / 2), 0.5 * (0.2 / 4)]

/-- Law of `n` independent normal measurements with means `m` and standard deviation `0.01`. -/
noncomputable def noisy {n : ℕ} (m : Fin n → ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian (WithLp.toLp 2 m) ((0.01 : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- `N` price responses of 30 dates. -/
noncomputable def priceRec (N : ℕ) (i : Fin 2) : Measure (EuclideanSpace ℝ (Fin (N * 30))) :=
  noisy (tagMean N 30 fun t => pairRecord i t)

/-- `k` verified reports of the first class's contribution. -/
noncomputable def reportRec (k : ℕ) (i : Fin 2) : Measure (EuclideanSpace ℝ (Fin k)) := noisy fun _ => contrib i

/-- `N` price responses and `k` reports, all errors independent. -/
noncomputable def bothRec (N k : ℕ) (i : Fin 2) : Measure (EuclideanSpace ℝ (Fin (N * 30 + k))) :=
  noisy (Fin.append (tagMean N 30 fun t => pairRecord i t) fun _ => contrib i)

/-- Squared distances of the means. -/
theorem dist_sq (N k : ℕ) :
    ∑ i, (tagMean N 30 (fun t => pairRecord 1 t) i - tagMean N 30 (fun t => pairRecord 0 t) i) ^ 2 =
      N * (sepOne * 0.01) ^ 2 ∧ ∑ _i : Fin k, (contrib 1 - contrib 0) ^ 2 = k * (2.5 * 0.01) ^ 2 := by
  constructor
  · have e : sepOne * 0.01 = ‖pairRecord 1 - pairRecord 0‖ := by
      unfold sepOne
      field_simp
    rw [e, EuclideanSpace.real_norm_sq_eq]
    exact sum_finProdFinEquiv_snd N 30 fun t => (pairRecord 1 t - pairRecord 0 t) ^ 2
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    show (0.5 * (0.2 / 4) - 0.5 * (0.2 / 2) : ℝ) ^ 2 = _
    norm_num

theorem noisy_risk' {n : ℕ} (m : Fin 2 → Fin n → ℝ) {c0 c1 d : ℝ} (h0 : 0 < c0) (h1 : 0 < c1) (hd : 0 ≤ d)
    (h : ∑ i, (m 1 i - m 0 i) ^ 2 = (d * 0.01) ^ 2) :
    lawRisk c0 c1 (fun i => noisy (m i)) = gaussRisk c0 c1 d := by
  unfold noisy
  rw [iso_risk (fun i => WithLp.toLp 2 (m i)) (by norm_num) h0 h1]
  congr 1
  rw [EuclideanSpace.norm_eq]
  have e : ∑ i, ‖((WithLp.toLp 2 (m 1) : EuclideanSpace ℝ (Fin n)) - WithLp.toLp 2 (m 0)) i‖ ^ 2 = (d * 0.01) ^ 2 := by
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
  rw [e, Real.sqrt_sq (by positivity)]
  field_simp

theorem noisy_risk {n : ℕ} (m : Fin 2 → Fin n → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (h : ∑ i, (m 1 i - m 0 i) ^ 2 = (d * 0.01) ^ 2) :
    lawRisk b0 b1 (fun i => noisy (m i)) = gaussRisk b0 b1 d := noisy_risk' m b0_pos b1_pos hd h

/-- The risks of the three kinds of record: separations `√N · sepOne`, `√k · 2.5`, and the root of the sum of squares.
-/
theorem record_risks (N k : ℕ) :
    lawRisk b0 b1 (priceRec N) = gaussRisk b0 b1 (√N * sepOne) ∧
    lawRisk b0 b1 (reportRec k) = gaussRisk b0 b1 (√k * 2.5) ∧
    lawRisk b0 b1 (bothRec N k) = gaussRisk b0 b1 (√(N * sepOne ^ 2 + k * 2.5 ^ 2)) := by
  have hs := sepOne_pos.le
  obtain ⟨d1, d2⟩ := dist_sq N k
  refine ⟨noisy_risk _ (by positivity) ?_, noisy_risk _ (by positivity) ?_, noisy_risk _ (by positivity) ?_⟩
  · rw [d1, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  · rw [d2, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [d1, d2]
    have q := Real.sq_sqrt (show 0 ≤ (N : ℝ) * sepOne ^ 2 + k * 2.5 ^ 2 by positivity)
    linear_combination (-(0.01 : ℝ) ^ 2) * q

/-! ## Part 3: errors of the tests -/

theorem count_cert {s : ℝ} (hs : 0 < s) {n : ℕ} (h1 : stdCdf (-(√(n + 1 : ℕ) * s / 2)) ≤ 0.05)
    (h2 : 0.05 < stdCdf (-(√(n : ℕ) * s / 2))) (N : ℕ) : stdCdf (-(√N * s / 2)) ≤ 0.05 ↔ n + 1 ≤ N := by
  have mono : ∀ a b : ℕ, a ≤ b → stdCdf (-(√b * s / 2)) ≤ stdCdf (-(√a * s / 2)) := by
    intro a b hab
    refine stdCdf_mono ?_
    have : √(a : ℝ) ≤ √(b : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hab)
    nlinarith
  constructor
  · intro h
    by_contra hn
    have := mono N n (by omega)
    linarith
  · intro h
    exact (mono _ _ h).trans h1

/-- The likelihood-ratio test from `N` price responses has both errors at most 5% exactly from `N = 2,026,833` on, the
printed `2.03 × 10⁶`. The errors are those of `Paper1Revision87.tagged_errors`. -/
theorem price_test_count : (∀ N : ℕ, stdCdf (-(√N * ‖pairRecord 1 - pairRecord 0‖ / (2 * 0.01))) ≤ 0.05 ↔ 2026833 ≤ N) ∧
    |(2026833 : ℝ) - 2030000| ≤ 5000 := by
  have hs := sepOne_enc
  constructor
  · intro N
    have e : √(N : ℝ) * ‖pairRecord 1 - pairRecord 0‖ / (2 * 0.01) = √(N : ℝ) * sepOne / 2 := by
      unfold sepOne
      field_simp
    rw [e]
    have a1 := (((In.natCast 2026833).sqrt.mul hs).div (In.ofNat 2)).neg.phi 50
    have a2 := (((In.natCast 2026832).sqrt.mul hs).div (In.ofNat 2)).neg.phi 50
    exact count_cert sepOne_pos (n := 2026832) (a1.le (In.sci 5 2) (by decide +kernel))
      ((In.sci 5 2).lt a2 (by decide +kernel)) N
  · norm_num

/-- Errors `0.106` after one report and `0.039` after two; one report has separation `2.5`. -/
theorem report_test_errors : |contrib 1 - contrib 0| / 0.01 = 2.5 ∧ contrib 0 = 0.05 ∧ contrib 1 = 0.025 ∧
    |stdCdf (-(√(1 : ℕ) * 2.5 / 2)) - 0.106| ≤ 0.0005 ∧ |stdCdf (-(√(2 : ℕ) * 2.5 / 2)) - 0.039| ≤ 0.0005 := by
  have a1 := (((In.natCast 1).sqrt.mul (In.sci 25 1)).div (In.ofNat 2)).neg.phi 40
  have a2 := (((In.natCast 2).sqrt.mul (In.sci 25 1)).div (In.ofNat 2)).neg.phi 40
  refine ⟨?_, ?_, ?_, by cert, by cert⟩
  · show |(0.5 * (0.2 / 4) - 0.5 * (0.2 / 2) : ℝ)| / 0.01 = 2.5
    rw [abs_of_neg (by norm_num)]
    norm_num
  · show (0.5 * (0.2 / 2) : ℝ) = 0.05
    norm_num
  · show (0.5 * (0.2 / 4) : ℝ) = 0.025
    norm_num

/-! ## Part 4: Table tab:fee -/

theorem price_risk_enc {N : ℕ} (hN : N ≠ 0) (n : ℕ) : In (lawRisk b0 b1 (priceRec N))
    (Iv.risk n Iv.b0J Iv.b1J Iv.LJ (Iv.mul (Iv.sqrt (Iv.frac N 1)) Iv.sepJ)) := by
  rw [(record_risks N 0).1]
  have h0 : (0 : ℝ) < √N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hN)
  exact In.risk b0_enc b1_enc logRatio_enc ((In.natCast N).sqrt.mul sepOne_enc) (mul_pos h0 sepOne_pos).ne' n

theorem report_risk_enc (n : ℕ) : In (lawRisk b0 b1 (reportRec 2))
    (Iv.risk n Iv.b0J Iv.b1J Iv.LJ (Iv.mul (Iv.sqrt (Iv.frac (2 : ℕ) 1)) (Iv.frac (25 : ℕ) (10 ^ 1)))) := by
  rw [(record_risks 0 2).2.1]
  exact In.risk b0_enc b1_enc logRatio_enc ((In.natCast 2).sqrt.mul (In.sci 25 1)) (by positivity) n

theorem both_risk_enc (N n : ℕ) : In (lawRisk b0 b1 (bothRec N 2))
    (Iv.risk n Iv.b0J Iv.b1J Iv.LJ (Iv.sqrt (Iv.add (Iv.mul (Iv.frac N 1) (Iv.pow Iv.sepJ 2))
      (Iv.mul (Iv.frac (2 : ℕ) 1) (Iv.pow (Iv.frac (25 : ℕ) (10 ^ 1)) 2))))) := by
  rw [(record_risks N 2).2.2]
  refine In.risk b0_enc b1_enc logRatio_enc (((In.natCast N).mul (sepOne_enc.pow 2)).add
    ((In.natCast 2).mul ((In.sci 25 1).pow 2))).sqrt ?_ n
  have := sepOne_pos
  positivity

/-- A row of the table: the risk with prices alone, the value of adding the reports, the change when they replace the
prices. Each printed entry is exact to half a unit of its last digit. -/
def FeeRow (N : ℕ) (risk added replaced : ℝ) : Prop :=
  |lawRisk b0 b1 (priceRec N) - risk| ≤ 0.0000005 ∧
  |lawRisk b0 b1 (priceRec N) - lawRisk b0 b1 (bothRec N 2) - added| ≤ 0.0000005 ∧
  |lawRisk b0 b1 (priceRec N) - lawRisk b0 b1 (reportRec 2) - replaced| ≤ 0.0000005

/-- The report's own risk is `0.000790`. -/
theorem report_risk : |lawRisk b0 b1 (reportRec 2) - 0.000790| ≤ 0.0000005 := by
  have h := report_risk_enc 50
  cert

theorem fee_row_e5 : FeeRow 100000 0.004778 0.004048 (0.003988) := by
  have h1 := price_risk_enc (N := 100000) (by norm_num) 50
  have h2 := report_risk_enc 50
  have h3 := both_risk_enc 100000 50
  exact ⟨by cert, by cert, by cert⟩

theorem fee_row_e6 : FeeRow 1000000 0.002370 0.002008 (0.001581) := by
  have h1 := price_risk_enc (N := 1000000) (by norm_num) 50
  have h2 := report_risk_enc 50
  have h3 := both_risk_enc 1000000 50
  exact ⟨by cert, by cert, by cert⟩

theorem fee_row_203e6 : FeeRow 2026833 0.001015 0.000848 (0.000225) := by
  have h1 := price_risk_enc (N := 2026833) (by norm_num) 50
  have h2 := report_risk_enc 50
  have h3 := both_risk_enc 2026833 50
  exact ⟨by cert, by cert, by cert⟩

theorem fee_row_3e6 : FeeRow 3000000 0.000471 0.000391 (-0.000318) := by
  have h1 := price_risk_enc (N := 3000000) (by norm_num) 50
  have h2 := report_risk_enc 50
  have h3 := both_risk_enc 3000000 50
  exact ⟨by cert, by cert, by cert⟩

/-- The row at `2.34 × 10⁶` responses: `0.000790`, `0.000658`, and a change below `10⁻⁶` ("none"), at `N = 2,341,065`
and at `N = 2,340,000`. -/
theorem fee_row_234e6 : ∀ N ∈ ({2341065, 2340000} : Finset ℕ), |lawRisk b0 b1 (priceRec N) - 0.000790| ≤ 0.0000005 ∧
    |lawRisk b0 b1 (priceRec N) - lawRisk b0 b1 (reportRec 2)| < 0.000001 ∧
    (N = 2341065 → |lawRisk b0 b1 (priceRec N) - lawRisk b0 b1 (bothRec N 2) - 0.000658| ≤ 0.0000005) := by
  have h2 := report_risk_enc 50
  intro N hN
  rw [Finset.mem_insert, Finset.mem_singleton] at hN
  rcases hN with rfl | rfl
  · have h1 := price_risk_enc (N := 2341065) (by norm_num) 50
    have h3 := both_risk_enc 2341065 50
    exact ⟨by cert, by cert, fun _ => by cert⟩
  · have h1 := price_risk_enc (N := 2340000) (by norm_num) 50
    exact ⟨by cert, by cert, fun h => absurd h (by norm_num)⟩

/-- With exactly `2,030,000` price responses the entries of the row labelled `2.03 × 10⁶` would be `0.001012`,
`0.000846`
and `0.000222`: the printed row belongs to the count `2,026,833` of Main Figure 1. -/
theorem fee_row_at_2030000 : FeeRow 2030000 0.001012 0.000846 0.000222 := by
  have h1 := price_risk_enc (N := 2030000) (by norm_num) 50
  have h2 := report_risk_enc 50
  have h3 := both_risk_enc 2030000 50
  exact ⟨by cert, by cert, by cert⟩

/-- A lower bound of the risk when the halting threshold is far above the separation. -/
theorem gaussRisk_ge {d : ℝ} (hd : d ≠ 0) (h : 5 ≤ haltThreshold b0 b1 d - d) :
    1 / 2 * (b1 * stdCdf 5) ≤ gaussRisk b0 b1 d := by
  rw [gaussRisk, ite_eq_right hd]
  have a := mul_nonneg b0_pos.le (stdCdf_nonneg (-haltThreshold b0 b1 d))
  have b := mul_le_mul_of_nonneg_left (stdCdf_mono h) b1_pos.le
  linarith

/-- The row at two price responses. -/
theorem fee_row_2 : FeeRow 2 0.004807 0.004017 0.004017 := by
  have hs := sepOne_enc
  have hL := logRatio_enc
  have h3 := b1_enc
  have up : lawRisk b0 b1 (priceRec 2) ≤ b1 / 2 := by
    have : ∀ i, IsProbabilityMeasure (priceRec 2 i) := fun i => by unfold priceRec noisy; infer_instance
    have k := lawRisk_le_half_min b0 b1 (priceRec 2)
    rwa [min_gap] at k
  have hne : √((2 : ℕ) : ℝ) * sepOne ≠ 0 := (mul_pos (Real.sqrt_pos.2 (by norm_num)) sepOne_pos).ne'
  have low : 1 / 2 * (b1 * stdCdf 5) ≤ lawRisk b0 b1 (priceRec 2) := by
    rw [(record_risks 2 0).1]
    refine gaussRisk_ge hne ?_
    unfold haltThreshold
    cert
  have h5 := In.phi (y := 5) (by enc) 80
  have hR : In (lawRisk b0 b1 (priceRec 2)) (Iv.hullOf (Iv.mul (Iv.div (Iv.frac 1 1) (Iv.frac 2 1))
      (Iv.mul Iv.b1J (Iv.phi 80 (Iv.frac (5 : ℕ) 1)))) (Iv.div Iv.b1J (Iv.frac (2 : ℕ) 1))) := by
    refine In.between (x := 1 / 2 * (b1 * stdCdf 5)) (y := b1 / 2) ?_ ?_ low up
    · exact (In.one.div (In.ofNat 2)).mul (h3.mul h5)
    · exact h3.div (In.ofNat 2)
  have h2 := report_risk_enc 50
  have h4 := both_risk_enc 2 50
  exact ⟨by cert, by cert, by cert⟩

/-- **The two contracts at `10⁶` responses and the fee `0.0018`**: giving up the prices loses `0.000219`, adding the
reports
gains `0.000208`. -/
theorem two_contracts :
    |lawRisk b0 b1 (priceRec 1000000) - lawRisk b0 b1 (reportRec 2) - 0.0018 - -0.000219| ≤ 0.0000005 ∧
    |lawRisk b0 b1 (priceRec 1000000) - lawRisk b0 b1 (bothRec 1000000 2) - 0.0018 - 0.000208| ≤ 0.0000005 := by
  have h1 := price_risk_enc (N := 1000000) (by norm_num) 50
  have h2 := report_risk_enc 50
  have h3 := both_risk_enc 1000000 50
  exact ⟨by cert, by cert⟩

/-! ### Correlated scores -/

/-- Value of the reports' score beside the prices' score at `10⁶` responses when the two normalized scores have
correlation `c`. -/
noncomputable def addedAt (c : ℝ) : ℝ :=
  lawRisk b0 b1 (priceLaw (scoreLaw (√(1000000 : ℕ) * sepOne) (√(2 : ℕ) * 2.5) c)) -
    lawRisk b0 b1 (scoreLaw (√(1000000 : ℕ) * sepOne) (√(2 : ℕ) * 2.5) c)

def Iv.corr (C : Iv) : Iv :=
  let dp := mul (sqrt (frac (1000000 : ℕ) 1)) sepJ
  let dv := mul (sqrt (frac (2 : ℕ) 1)) (frac (25 : ℕ) (10 ^ 1))
  sub (risk 50 b0J b1J LJ dp) (risk 50 b0J b1J LJ (sqrt (add (pow dp 2)
    (div (pow (sub dv (mul C dp)) 2) (sub (frac 1 1) (pow C 2))))))

theorem addedAt_enc {c : ℝ} {C : Iv} (hC : In c C) (hc : |c| < 1) : In (addedAt c) (Iv.corr C) := by
  have hp : 0 < √((1000000 : ℕ) : ℝ) * sepOne := mul_pos (Real.sqrt_pos.2 (by norm_num)) sepOne_pos
  have hdp := (In.natCast 1000000).sqrt.mul sepOne_enc
  have hdv := (In.natCast 2).sqrt.mul (In.sci 25 1)
  obtain ⟨k1, -, k3, -, -⟩ := two_scores_risk (√((1000000 : ℕ) : ℝ) * sepOne) (√((2 : ℕ) : ℝ) * 2.5) hc b0_pos b1_pos
  unfold addedAt
  rw [k1, k3, abs_of_pos hp]
  refine (In.risk b0_enc b1_enc logRatio_enc hdp hp.ne' 50).sub
    (In.risk b0_enc b1_enc logRatio_enc (((hdp.pow 2).add
      (((hdv.sub (hC.mul hdp)).pow 2).div (In.one.sub (hC.pow 2)))).sqrt) ?_ 50)
  have hc2 : 0 < 1 - c ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one c).2 hc
    linarith
  positivity

/-- The values `0.00234`, `0.00221`, `0.00201`, `0.00180`, `0.00163`, `0.00161` at the correlations `-0.5`, `-0.25`,
`0`,
`0.25`, `0.5`, `0.75`, and the `0.0016 < 0.0018` of the main text. -/
theorem correlated_values : |addedAt (-0.5) - 0.00234| ≤ 0.000005 ∧ |addedAt (-0.25) - 0.00221| ≤ 0.000005 ∧
    |addedAt 0 - 0.00201| ≤ 0.000005 ∧ |addedAt 0.25 - 0.00180| ≤ 0.000005 ∧ |addedAt 0.5 - 0.00163| ≤ 0.000005 ∧
    |addedAt 0.75 - 0.00161| ≤ 0.000005 ∧ |addedAt 0.5 - 0.0016| ≤ 0.00005 ∧ addedAt 0.5 < 0.0018 := by
  have h1 := addedAt_enc (c := -0.5) (by enc) (by rw [abs_of_neg] <;> norm_num)
  have h2 := addedAt_enc (c := -0.25) (by enc) (by rw [abs_of_neg] <;> norm_num)
  have h3 := addedAt_enc (c := 0) (by enc) (by norm_num)
  have h4 := addedAt_enc (c := 0.25) (by enc) (by rw [abs_of_pos] <;> norm_num)
  have h5 := addedAt_enc (c := 0.5) (by enc) (by rw [abs_of_pos] <;> norm_num)
  have h6 := addedAt_enc (c := 0.75) (by enc) (by rw [abs_of_pos] <;> norm_num)
  exact ⟨by cert, by cert, by cert, by cert, by cert, by cert, by cert, by cert⟩

/-- **When the halt beats the cut in market 1.** The halt of the second class costs `c · g₂`. The calibrated cut removes
`S - 0.375` of feedback at the average cost `m`, and the throttle two thirds of all feedback. The halt is cheaper
exactly
when `c / m` is below `0.81`, respectively `0.86` (rounded). -/
theorem unit_cost_thresholds :
    let g1 := fb (0.2 / 4) (0.5 - 0.05)
    let g2 := fb (3 * 0.2 / 4) (0.5 + 0.05 / 3)
    (∀ c m : ℝ, 0 < m → ((c * g2 < m * (0.3 + g1 + g2 - 0.375) ↔ c / m < (0.3 + g1 + g2 - 0.375) / g2) ∧
      (c * g2 < m * ((1 - 1 / 3) * (g1 + g2)) ↔ c / m < (1 - 1 / 3) * (g1 + g2) / g2))) ∧
    |(0.3 + g1 + g2 - 0.375) / g2 - 0.81| ≤ 0.005 ∧ |(1 - 1 / 3) * (g1 + g2) / g2 - 0.86| ≤ 0.005 := by
  intro g1 g2
  have h2 : 0 < g2 := by
    show 0 < fb _ _
    unfold fb
    norm_num
  refine ⟨fun c m hm => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hm h2, mul_comm m]
  · rw [div_lt_div_iff₀ hm h2, mul_comm m]
  · show |(0.3 + fb _ _ + fb _ _ - 0.375) / fb _ _ - 0.81| ≤ 0.005
    unfold fb
    cert
  · show |(1 - 1 / 3) * (fb _ _ + fb _ _) / fb _ _ - 0.86| ≤ 0.005
    unfold fb
    cert

end Paper1Revision95F
