import PublicationRevision95f9
import PublicationRevision95f10

/-!
# Paper 1, Revision 95f15: the numbers of the history exhibit (Main Table tab:history, Supplement Table tab:historyfees)

* Part 1: positive definite covariances and affinities of the records (four prices and the reports).
* Part 2: bounds on the joint risk, for every record of which these variables are a function.
* Part 3: the reports alone: `C₀ - C₁` is positive definite, the density ratio `4.07, 3.99, 3.70, 3.03`, value zero.
* Part 4: lower bounds on the value, when the total variation distance of the two laws of the prices is at most
  `0.00042`.
  Revision 95f18 proves this for `1,000` consecutive stationary prices.
-/

namespace Paper1Revision95F

open MeasureTheory ProbabilityTheory Set Matrix Paper1Revision81 Paper1Revision52 Paper1Revision87
open scoped ENNReal

/-! ## Part 1: covariances and affinities -/

/-- Four prices and the last report only. -/
def oneLast : Fin 5 → ℕ × Fin 3 := ![(0, 0), (1, 0), (2, 0), (3, 0), (3, 1)]
/-- Four prices and the report of the last but one date only. -/
def oneEarly : Fin 5 → ℕ × Fin 3 := ![(0, 0), (1, 0), (2, 0), (3, 0), (2, 1)]
/-- Four prices and two reports of the other class. -/
def sixOther : Fin 6 → ℕ × Fin 3 := ![(0, 0), (1, 0), (2, 0), (3, 0), (2, 2), (3, 2)]
/-- The two reports without prices. -/
def alone : Fin 2 → ℕ × Fin 3 := ![(2, 1), (3, 1)]

/-- Law of the listed variables in economy `e`, with reporting noise `τ`. -/
noncomputable def histLaw {n : ℕ} (it : Fin n → ℕ × Fin 3) (τ : ℝ) (e : Fin 2) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (histCov it e τ)

/-- Affinity of the record `it` in economy 0 and the record `it'` in economy 1. -/
noncomputable def histAff {n : ℕ} (it it' : Fin n → ℕ × Fin 3) (τ : ℝ) : ℝ :=
  ∫ x, √(gaussDens 0 (histCov it 0 τ) x * gaussDens 0 (histCov it' 1 τ) x)

def Iv.histAff {n : ℕ} (it it' : Fin n → ℕ × Fin 3) (T : Iv) : Iv := aff (histI it 0 T) (histI it' 1 T)

theorem histAff_cert {n : ℕ} {it it' : Fin n → ℕ × Fin 3} (h : ∀ i, (it i).1 ≤ 3) (h' : ∀ i, (it' i).1 ≤ 3) {τ : ℝ}
    {T : Iv} (hτ : In τ T) (hc : Iv.affOk (Iv.histI it 0 T) (Iv.histI it' 1 T) = true) :
    (histCov it 0 τ).PosDef ∧ (histCov it' 1 τ).PosDef ∧ In (histAff it it' τ) (Iv.histAff it it' T) :=
  aff_cert (histCov_symm it 0 τ) (histCov_symm it' 1 τ) (histCov_enc h 0 hτ) (histCov_enc h' 1 hτ) hc

/-- Both covariances are positive definite, and the affinity lies in its computed interval. -/
abbrev AffFact {n : ℕ} (it it' : Fin n → ℕ × Fin 3) (τ : ℝ) (T : Iv) : Prop :=
  (histCov it 0 τ).PosDef ∧ (histCov it' 1 τ).PosDef ∧ In (histAff it it' τ) (Iv.histAff it it' T)

theorem six_dates : ∀ i, (six i).1 ≤ 3 := by decide
theorem oneLast_dates : ∀ i, (oneLast i).1 ≤ 3 := by decide
theorem oneEarly_dates : ∀ i, (oneEarly i).1 ≤ 3 := by decide
theorem sixOther_dates : ∀ i, (sixOther i).1 ≤ 3 := by decide
theorem alone_dates : ∀ i, (alone i).1 ≤ 3 := by decide

theorem six_aff_005 : AffFact six six 0.005 (Iv.frac (5 : ℕ) (10 ^ 3)) := histAff_cert six_dates six_dates
    (τ := 0.005) (In.sci 5 3) (by decide +kernel)
theorem six_aff_01 : AffFact six six 0.01 (Iv.frac (1 : ℕ) (10 ^ 2)) := histAff_cert six_dates six_dates (τ := 0.01)
    (In.sci 1 2) (by decide +kernel)
theorem six_aff_02 : AffFact six six 0.02 (Iv.frac (2 : ℕ) (10 ^ 2)) := histAff_cert six_dates six_dates (τ := 0.02)
    (In.sci 2 2) (by decide +kernel)
theorem six_aff_04 : AffFact six six 0.04 (Iv.frac (4 : ℕ) (10 ^ 2)) := histAff_cert six_dates six_dates (τ := 0.04)
    (In.sci 4 2) (by decide +kernel)
theorem last_aff : AffFact oneLast oneLast 0.01 (Iv.frac (1 : ℕ) (10 ^ 2)) := histAff_cert (it := oneLast)
    (it' := oneLast) oneLast_dates oneLast_dates (τ := 0.01) (In.sci 1 2) (by decide +kernel)
theorem early_aff : AffFact oneEarly oneEarly 0.01 (Iv.frac (1 : ℕ) (10 ^ 2)) := histAff_cert (it := oneEarly)
    (it' := oneEarly) oneEarly_dates oneEarly_dates (τ := 0.01) (In.sci 1 2) (by decide +kernel)
theorem other_aff : AffFact sixOther sixOther 0.01 (Iv.frac (1 : ℕ) (10 ^ 2)) := histAff_cert (it := sixOther)
    (it' := sixOther) sixOther_dates sixOther_dates (τ := 0.01) (In.sci 1 2) (by decide +kernel)
theorem cross1_aff : AffFact six sixOther 0.01 (Iv.frac (1 : ℕ) (10 ^ 2)) := histAff_cert (it := six)
    (it' := sixOther) six_dates sixOther_dates (τ := 0.01) (In.sci 1 2) (by decide +kernel)
theorem cross2_aff : AffFact sixOther six 0.01 (Iv.frac (1 : ℕ) (10 ^ 2)) := histAff_cert (it := sixOther)
    (it' := six) sixOther_dates six_dates (τ := 0.01) (In.sci 1 2) (by decide +kernel)

/-- The affinities `0.0552`, `0.1262`, `0.2887`, `0.5564` of Table tab:history. -/
theorem affinities : |histAff six six 0.005 - 0.0552| ≤ 0.00005 ∧ |histAff six six 0.01 - 0.1262| ≤ 0.00005 ∧
    |histAff six six 0.02 - 0.2887| ≤ 0.00005 ∧ |histAff six six 0.04 - 0.5564| ≤ 0.00005 := by
  have h1 := six_aff_005.2.2
  have h2 := six_aff_01.2.2
  have h3 := six_aff_02.2.2
  have h4 := six_aff_04.2.2
  exact ⟨by cert, by cert, by cert, by cert⟩

/-! ## Part 2: the joint risk -/

section Joint

variable {Ω : Type*} [MeasurableSpace Ω] (Q : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (Q i)]

/-- If the listed variables are a measurable function `T` of the record, its risk is at most `(1/2) √(b₀ b₁) B`. -/
theorem risk_le_aff {n : ℕ} {it : Fin n → ℕ × Fin 3} {τ : ℝ} (h0 : (histCov it 0 τ).PosDef) (h1 :
    (histCov it 1 τ).PosDef)
    {T : Ω → EuclideanSpace ℝ (Fin n)} (hT : Measurable T) (hlaw : ∀ i, (Q i).map T = histLaw it τ i) :
    lawRisk b0 b1 Q ≤ 1 / 2 * (√(b0 * b1) * histAff it it τ) :=
  risk_le_gaussian_affinity Q hT (C := fun i => histCov it i τ) (fun i => by fin_cases i <;> assumption) hlaw b0_pos.le
    b1_pos.le

/-- **Column "joint risk at most" of Table tab:history**: `0.000612`, `0.001400`, `0.003200`, and `0.004807` (the risk
with no
record) at `τ = 0.04`. -/
theorem joint_risk {T : Ω → EuclideanSpace ℝ (Fin 6)} (hT : Measurable T) :
    ((∀ i, (Q i).map T = histLaw six 0.005 i) → lawRisk b0 b1 Q ≤ 0.000612) ∧
    ((∀ i, (Q i).map T = histLaw six 0.01 i) → lawRisk b0 b1 Q ≤ 0.001400) ∧
    ((∀ i, (Q i).map T = histLaw six 0.02 i) → lawRisk b0 b1 Q ≤ 0.003200) ∧
    ((∀ i, (Q i).map T = histLaw six 0.04 i) → lawRisk b0 b1 Q ≤ 0.004807) := by
  have B0 := b0_enc
  have B1 := b1_enc
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun _ => ?_⟩
  · obtain ⟨p0, p1, a⟩ := six_aff_005
    exact (risk_le_aff Q p0 p1 hT h).trans (by cert)
  · obtain ⟨p0, p1, a⟩ := six_aff_01
    exact (risk_le_aff Q p0 p1 hT h).trans (by cert)
  · obtain ⟨p0, p1, a⟩ := six_aff_02
    exact (risk_le_aff Q p0 p1 hT h).trans (by cert)
  · have k := lawRisk_le_half_min b0 b1 Q
    rw [min_gap] at k
    exact k.trans (by cert)

end Joint

/-! ## Part 3: the reports alone -/

/-- For the covariances of the two reports, `C₀ - C₁` is positive definite (it does not depend on `τ`). -/
theorem alone_diff (τ : ℝ) : (histCov alone 0 τ - histCov alone 1 τ).PosDef := by
  have e : histCov alone 0 τ - histCov alone 1 τ = histCov alone 0 0 - histCov alone 1 0 := by
    ext i j
    simp only [histCov, Matrix.sub_apply, Matrix.of_apply]
    split_ifs <;> ring
  rw [e]
  have hs : (histCov alone 0 0 - histCov alone 1 0)ᵀ = histCov alone 0 0 - histCov alone 1 0 := by
    rw [Matrix.transpose_sub, histCov_symm, histCov_symm]
  exact posDef_of_quad hs (posDef_cert 2 (M' := fun i j => Iv.sub (Iv.histI alone 0 (Iv.frac 0 1) i j)
    (Iv.histI alone 1 (Iv.frac 0 1) i j)) hs (fun i j => (histCov_enc alone_dates 0 In.zero i j).sub
      (histCov_enc alone_dates 1 In.zero i j)) (by decide +kernel)).1

theorem alone_det {τ : ℝ} {T : Iv} (hτ : In τ T) (e : Fin 2) (h : Iv.pivots 2 (Iv.histI alone e T) = true) :
    (histCov alone e τ).PosDef ∧ In (histCov alone e τ).det (Iv.det 2 (Iv.histI alone e T)) :=
  have k := posDef_cert 2 (histCov_symm alone e τ) (histCov_enc alone_dates e hτ) h
  ⟨posDef_of_quad (histCov_symm alone e τ) k.1, k.2⟩

/-- The largest density ratio `(det C₀ / det C₁)^(1/2)` of two reports. -/
noncomputable def ratio (τ : ℝ) : ℝ := √((histCov alone 0 τ).det / (histCov alone 1 τ).det)

/-- **The two reports alone are worth exactly nothing** at each `τ`: the density ratio `f₁ / f₀` is largest at the
origin,
where it is `4.07, 3.99, 3.70, 3.03` (at most `3.99` at `τ = 0.01`), below `b₀ / b₁ = 5.32`, and the risk with the two
reports
equals the risk with no record. -/
theorem alone_worthless (τ : ℝ) (hτ : τ ∈ ({0.005, 0.01, 0.02, 0.04} : Set ℝ)) :
    (∀ x, gaussDens 0 (histCov alone 1 τ) x ≤ ratio τ * gaussDens 0 (histCov alone 0 τ) x) ∧
    gaussDens 0 (histCov alone 1 τ) 0 = ratio τ * gaussDens 0 (histCov alone 0 τ) 0 ∧ ratio τ < b0 / b1 ∧
    lawRisk b0 b1 (histLaw alone τ) = min b0 b1 / 2 ∧
    (τ = 0.005 → |ratio τ - 4.07| ≤ 0.005) ∧ (τ = 0.01 → |ratio τ - 3.99| ≤ 0.005 ∧ ratio τ ≤ 3.99) ∧
    (τ = 0.02 → |ratio τ - 3.70| ≤ 0.005) ∧ (τ = 0.04 → |ratio τ - 3.03| ≤ 0.005) := by
  have B0 := b0_enc
  have B1 := b1_enc
  have key : ∀ {τ : ℝ}, (histCov alone 0 τ).PosDef → (histCov alone 1 τ).PosDef → ratio τ < b0 / b1 →
      (∀ x, gaussDens 0 (histCov alone 1 τ) x ≤ ratio τ * gaussDens 0 (histCov alone 0 τ) x) ∧
      gaussDens 0 (histCov alone 1 τ) 0 = ratio τ * gaussDens 0 (histCov alone 0 τ) 0 ∧ ratio τ < b0 / b1 ∧
      lawRisk b0 b1 (histLaw alone τ) = min b0 b1 / 2 := by
    intro τ p0 p1 hr
    have hb : b1 * ratio τ ≤ b0 := by
      have := (lt_div_iff₀ b1_pos).1 hr
      linarith
    obtain ⟨k1, k2, -, k4⟩ := reports_alone_worthless (C := fun i => histCov alone i τ)
      (fun i => by fin_cases i <;> assumption) (alone_diff τ).posSemidef b0_pos.le b1_pos.le hb
    exact ⟨k1, k2, hr, k4⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hτ
  rcases hτ with rfl | rfl | rfl | rfl
  · obtain ⟨p0, d0⟩ := alone_det (τ := 0.005) (In.sci 5 3) 0 (by decide +kernel)
    obtain ⟨p1, d1⟩ := alone_det (τ := 0.005) (In.sci 5 3) 1 (by decide +kernel)
    have hr : In (ratio 0.005) _ := (d0.div d1).sqrt
    obtain ⟨k1, k2, k3, k4⟩ := key p0 p1 (hr.lt (B0.div B1) (by decide +kernel))
    exact ⟨k1, k2, k3, k4, fun _ => by cert, fun h => absurd h (by norm_num),
      fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
  · obtain ⟨p0, d0⟩ := alone_det (τ := 0.01) (In.sci 1 2) 0 (by decide +kernel)
    obtain ⟨p1, d1⟩ := alone_det (τ := 0.01) (In.sci 1 2) 1 (by decide +kernel)
    have hr : In (ratio 0.01) _ := (d0.div d1).sqrt
    obtain ⟨k1, k2, k3, k4⟩ := key p0 p1 (hr.lt (B0.div B1) (by decide +kernel))
    exact ⟨k1, k2, k3, k4, fun h => absurd h (by norm_num), fun _ => ⟨by cert, by cert⟩,
      fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
  · obtain ⟨p0, d0⟩ := alone_det (τ := 0.02) (In.sci 2 2) 0 (by decide +kernel)
    obtain ⟨p1, d1⟩ := alone_det (τ := 0.02) (In.sci 2 2) 1 (by decide +kernel)
    have hr : In (ratio 0.02) _ := (d0.div d1).sqrt
    obtain ⟨k1, k2, k3, k4⟩ := key p0 p1 (hr.lt (B0.div B1) (by decide +kernel))
    exact ⟨k1, k2, k3, k4, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num),
      fun _ => by cert, fun h => absurd h (by norm_num)⟩
  · obtain ⟨p0, d0⟩ := alone_det (τ := 0.04) (In.sci 4 2) 0 (by decide +kernel)
    obtain ⟨p1, d1⟩ := alone_det (τ := 0.04) (In.sci 4 2) 1 (by decide +kernel)
    have hr : In (ratio 0.04) _ := (d0.div d1).sqrt
    obtain ⟨k1, k2, k3, k4⟩ := key p0 p1 (hr.lt (B0.div B1) (by decide +kernel))
    exact ⟨k1, k2, k3, k4, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num),
      fun h => absurd h (by norm_num), fun _ => by cert⟩

/-! ## Part 4: the value of the reports beside the prices -/

section Value

variable {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] (Q : Fin 2 → Measure (X × V))
  [∀ i, IsProbabilityMeasure (Q i)]

/-- **Price-only risk.** If the total variation distance of the two price laws is at most `0.00042`, the risk with
prices
alone is at least `0.004804`. -/
theorem price_risk_floor
    (htv : tvDist (priceLaw Q 0) (priceLaw Q 1) ≤ 0.00042) :
    b1 / 2 * (1 - 0.00042) ≤ lawRisk b0 b1 (priceLaw Q) ∧ (0.004804 : ℝ) ≤ b1 / 2 * (1 - 0.00042) := by
  have B1 := b1_enc
  constructor
  · have k1 := lawRisk_ge_tv b0_pos.le b1_pos.le (priceLaw Q)
    have k2 := htv
    rw [min_gap] at k1
    have := mul_le_mul_of_nonneg_left k2 (by linarith [b1_pos] : 0 ≤ 1 / 2 * b1)
    linarith
  · cert

/-- **Column "value at least" of Table tab:history and the net gains of Table tab:historyfees**, given the distance of
the
prices. The value is `R(E_P) - R(E_P, E_V)`; the record holds the six variables through `T`. -/
theorem history_values
    (htv : tvDist (priceLaw Q 0) (priceLaw Q 1) ≤ 0.00042)
    {T : X × V → EuclideanSpace ℝ (Fin 6)} (hT : Measurable T) :
    ((∀ i, (Q i).map T = histLaw six 0.005 i) → 0.004193 ≤ lawRisk b0 b1 (priceLaw Q) - lawRisk b0 b1 Q) ∧
    ((∀ i, (Q i).map T = histLaw six 0.01 i) → 0.003405 ≤ lawRisk b0 b1 (priceLaw Q) - lawRisk b0 b1 Q) ∧
    ((∀ i, (Q i).map T = histLaw six 0.02 i) → 0.001604 ≤ lawRisk b0 b1 (priceLaw Q) - lawRisk b0 b1 Q) := by
  have B0 := b0_enc
  have B1 := b1_enc
  have f := (price_risk_floor Q htv).1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨p0, p1, a⟩ := six_aff_005
    have k := risk_le_aff Q p0 p1 hT h
    have c : 0.004193 ≤ b1 / 2 * (1 - 0.00042) - 1 / 2 * (√(b0 * b1) * histAff six six 0.005) := by cert
    linarith
  · obtain ⟨p0, p1, a⟩ := six_aff_01
    have k := risk_le_aff Q p0 p1 hT h
    have c : 0.003405 ≤ b1 / 2 * (1 - 0.00042) - 1 / 2 * (√(b0 * b1) * histAff six six 0.01) := by cert
    linarith
  · obtain ⟨p0, p1, a⟩ := six_aff_02
    have k := risk_le_aff Q p0 p1 hT h
    have c : 0.001604 ≤ b1 / 2 * (1 - 0.00042) - 1 / 2 * (√(b0 * b1) * histAff six six 0.02) := by cert
    linarith

/-- Net gains of Table tab:historyfees that follow from these values: the printed entries are lower bounds. -/
theorem history_net {v5 v10 v20 : ℝ} (h5 : 0.004193 ≤ v5) (h10 : 0.003405 ≤ v10) (h20 : 0.001604 ≤ v20) :
    (0.00319 ≤ v5 - 0.001 ∧ 0.00240 ≤ v10 - 0.001 ∧ 0.00060 ≤ v20 - 0.001) ∧
    (0.00219 ≤ v5 - 0.002 ∧ 0.00140 ≤ v10 - 0.002) ∧
    (0.00119 ≤ v5 - 0.003 ∧ 0.001193 ≤ v5 - 0.003 ∧ 0.00040 ≤ v10 - 0.003 ∧ 0.000405 ≤ v10 - 0.003) ∧
    0.00019 ≤ v5 - 0.004 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> linarith

/-- The dashes of Table tab:historyfees: whatever the distance of the price laws, the bound
`R_floor - (1/2) √(b₀ b₁) B` is at most
`b₁/2 - (1/2) √(b₀ b₁) B`, which is below the fee in these cells; at `τ = 0.04` the upper bound on the joint risk
exceeds the
risk with no record, so that the bound is zero; and the fee `0.005` exceeds the risk with no record. -/
theorem history_dashes : b1 / 2 - 1 / 2 * (√(b0 * b1) * histAff six six 0.01) < 0.004 ∧
    b1 / 2 - 1 / 2 * (√(b0 * b1) * histAff six six 0.02) < 0.002 ∧
    b1 / 2 < 1 / 2 * (√(b0 * b1) * histAff six six 0.04) ∧ b1 / 2 < 0.005 := by
  have B0 := b0_enc
  have B1 := b1_enc
  have h2 := six_aff_01.2.2
  have h3 := six_aff_02.2.2
  have h4 := six_aff_04.2.2
  exact ⟨by cert, by cert, by cert, by cert⟩

/-- **Sensitivity at `τ = 0.01`**, given the distance of the price laws: the last report only `0.00181` (`0.0018`), the
last
report missing `0.00103`, two reports of the other class `0.00232`. -/
theorem history_variants
    (htv : tvDist (priceLaw Q 0) (priceLaw Q 1) ≤ 0.00042) :
    (∀ T : X × V → EuclideanSpace ℝ (Fin 5), Measurable T → (∀ i, (Q i).map T = histLaw oneLast 0.01 i) →
      0.00181 ≤ lawRisk b0 b1 (priceLaw Q) - lawRisk b0 b1 Q) ∧
    (∀ T : X × V → EuclideanSpace ℝ (Fin 5), Measurable T → (∀ i, (Q i).map T = histLaw oneEarly 0.01 i) →
      0.00103 ≤ lawRisk b0 b1 (priceLaw Q) - lawRisk b0 b1 Q) ∧
    (∀ T : X × V → EuclideanSpace ℝ (Fin 6), Measurable T → (∀ i, (Q i).map T = histLaw sixOther 0.01 i) →
      0.00232 ≤ lawRisk b0 b1 (priceLaw Q) - lawRisk b0 b1 Q) := by
  have B0 := b0_enc
  have B1 := b1_enc
  have f := (price_risk_floor Q htv).1
  refine ⟨fun T hT h => ?_, fun T hT h => ?_, fun T hT h => ?_⟩
  · obtain ⟨p0, p1, a⟩ := last_aff
    have k := risk_le_aff Q p0 p1 hT h
    have c : 0.00181 ≤ b1 / 2 * (1 - 0.00042) - 1 / 2 * (√(b0 * b1) * histAff oneLast oneLast 0.01) := by cert
    linarith
  · obtain ⟨p0, p1, a⟩ := early_aff
    have k := risk_le_aff Q p0 p1 hT h
    have c : 0.00103 ≤ b1 / 2 * (1 - 0.00042) - 1 / 2 * (√(b0 * b1) * histAff oneEarly oneEarly 0.01) := by cert
    linarith
  · obtain ⟨p0, p1, a⟩ := other_aff
    have k := risk_le_aff Q p0 p1 hT h
    have c : 0.00232 ≤ b1 / 2 * (1 - 0.00042) - 1 / 2 * (√(b0 * b1) * histAff sixOther sixOther 0.01) := by cert
    linarith

/-- **Wrong labels at `τ = 0.01`**, given the distance of the price laws. If with probability `e` the reports are the
other
class's, the value is at least `0.00306, 0.00291, 0.00262, 0.00229` at `e = 0.01, 0.02, 0.05, 0.1` (main text: at least
`0.0026` at `5%`). -/
theorem history_labels
    (htv : tvDist (priceLaw Q 0) (priceLaw Q 1) ≤ 0.00042)
    {T : X × V → EuclideanSpace ℝ (Fin 6)} (hT : Measurable T) {e : ℝ}
    (h : ∀ i, (Q i).map T = ENNReal.ofReal (1 - e) • histLaw six 0.01 i + ENNReal.ofReal e • histLaw sixOther 0.01 i) :
    (e = 0.01 → 0.00306 ≤ lawRisk b0 b1 (priceLaw Q) - lawRisk b0 b1 Q) ∧
    (e = 0.02 → 0.00291 ≤ lawRisk b0 b1 (priceLaw Q) - lawRisk b0 b1 Q) ∧
    (e = 0.05 → 0.00262 ≤ lawRisk b0 b1 (priceLaw Q) - lawRisk b0 b1 Q) ∧
    (e = 0.1 → 0.00229 ≤ lawRisk b0 b1 (priceLaw Q) - lawRisk b0 b1 Q) := by
  have B0 := b0_enc
  have B1 := b1_enc
  have f := (price_risk_floor Q htv).1
  obtain ⟨p0, p1, a1⟩ := six_aff_01
  obtain ⟨q0, q1, a2⟩ := other_aff
  have a3 := cross1_aff.2.2
  have a4 := cross2_aff.2.2
  have hJ := hasDensities_gaussian (fun _ : Fin 2 => (0 : EuclideanSpace ℝ (Fin 6))) (S := fun i => histCov six i 0.01)
    (fun i => by fin_cases i <;> assumption)
  have hK := hasDensities_gaussian (fun _ : Fin 2 => (0 : EuclideanSpace ℝ (Fin 6)))
      (S := fun i => histCov sixOther i 0.01)
    (fun i => by fin_cases i <;> assumption)
  have k : e ∈ Icc (0 : ℝ) 1 → lawRisk b0 b1 Q ≤ 1 / 2 * (√(b0 * b1) * ((1 - e) * histAff six six 0.01 +
      √(e * (1 - e)) * (histAff six sixOther 0.01 + histAff sixOther six 0.01) + e * histAff sixOther sixOther 0.01))
          := by
    intro he
    refine (lawRisk_map_ge hT b0_pos.le b1_pos.le Q).trans ?_
    rw [show (fun i => (Q i).map T) = fun i => ENNReal.ofReal (1 - e) • histLaw six 0.01 i +
      ENNReal.ofReal e • histLaw sixOther 0.01 i from funext h]
    exact wrong_label_risk hJ hK he b0_pos.le b1_pos.le
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h
    have k := k (by constructor <;> norm_num)
    have c : 0.00306 ≤ b1 / 2 * (1 - 0.00042) - 1 / 2 * (√(b0 * b1) * ((1 - 0.01) * histAff six six 0.01 +
      √(0.01 * (1 - 0.01)) * (histAff six sixOther 0.01 + histAff sixOther six 0.01) + 0.01 * histAff sixOther
          sixOther 0.01)) := by
      cert
    linarith
  · subst h
    have k := k (by constructor <;> norm_num)
    have c : 0.00291 ≤ b1 / 2 * (1 - 0.00042) - 1 / 2 * (√(b0 * b1) * ((1 - 0.02) * histAff six six 0.01 +
      √(0.02 * (1 - 0.02)) * (histAff six sixOther 0.01 + histAff sixOther six 0.01) + 0.02 * histAff sixOther
          sixOther 0.01)) := by
      cert
    linarith
  · subst h
    have k := k (by constructor <;> norm_num)
    have c : 0.00262 ≤ b1 / 2 * (1 - 0.00042) - 1 / 2 * (√(b0 * b1) * ((1 - 0.05) * histAff six six 0.01 +
      √(0.05 * (1 - 0.05)) * (histAff six sixOther 0.01 + histAff sixOther six 0.01) + 0.05 * histAff sixOther
          sixOther 0.01)) := by
      cert
    linarith
  · subst h
    have k := k (by constructor <;> norm_num)
    have c : 0.00229 ≤ b1 / 2 * (1 - 0.00042) - 1 / 2 * (√(b0 * b1) * ((1 - 0.1) * histAff six six 0.01 +
      √(0.1 * (1 - 0.1)) * (histAff six sixOther 0.01 + histAff sixOther six 0.01) + 0.1 * histAff sixOther sixOther
          0.01)) := by
      cert
    linarith

/-- **Other priors at `τ = 0.01`**, given the distance of the price laws: with prior probability `q` of market 1 the
fall in least
expected excess loss is at least `0.00080, 0.00202, 0.00340, 0.00491, 0.00656` at `q = 0.2, 0.35, 0.5, 0.65, 0.8`. -/
theorem history_priors
    (htv : tvDist (priceLaw Q 0) (priceLaw Q 1) ≤ 0.00042)
    {T : X × V → EuclideanSpace ℝ (Fin 6)} (hT : Measurable T) (h : ∀ i, (Q i).map T = histLaw six 0.01 i) {q : ℝ} :
    (q = 0.2 → 0.00080 ≤ bestLoss q (excess feeLoss) (priceLaw Q) - bestLoss q (excess feeLoss) Q) ∧
    (q = 0.35 → 0.00202 ≤ bestLoss q (excess feeLoss) (priceLaw Q) - bestLoss q (excess feeLoss) Q) ∧
    (q = 0.5 → 0.00340 ≤ bestLoss q (excess feeLoss) (priceLaw Q) - bestLoss q (excess feeLoss) Q) ∧
    (q = 0.65 → 0.00491 ≤ bestLoss q (excess feeLoss) (priceLaw Q) - bestLoss q (excess feeLoss) Q) ∧
    (q = 0.8 → 0.00656 ≤ bestLoss q (excess feeLoss) (priceLaw Q) - bestLoss q (excess feeLoss) Q) := by
  have B0 := b0_enc
  have B1 := b1_enc
  obtain ⟨p0, p1, a1⟩ := six_aff_01
  have tv := htv
  have low : q ∈ Icc (0 : ℝ) 1 → min ((1 - q) * b0) (q * b1) * (1 - 0.00042) ≤
      bestLoss q (excess feeLoss) (priceLaw Q) := by
    intro hq
    refine le_trans ?_ (prior_risk_bounds (hasDensities_sum (priceLaw Q)) hq b0_pos.le b1_pos.le).1
    have : 0 ≤ min ((1 - q) * b0) (q * b1) :=
      le_min (mul_nonneg (sub_nonneg.2 hq.2) b0_pos.le) (mul_nonneg hq.1 b1_pos.le)
    exact mul_le_mul_of_nonneg_left (by linarith) this
  have hJ := hasDensities_gaussian (fun _ : Fin 2 => (0 : EuclideanSpace ℝ (Fin 6))) (S := fun i => histCov six i 0.01)
    (fun i => by fin_cases i <;> assumption)
  have up : q ∈ Icc (0 : ℝ) 1 → bestLoss q (excess feeLoss) Q ≤ √(q * (1 - q) * (b0 * b1)) * histAff six six 0.01 := by
    intro hq
    refine (bestLoss_map_ge hT q (excess feeLoss) Q).trans ?_
    rw [show (fun i => (Q i).map T) = fun i => multivariateGaussian 0 (histCov six i 0.01) from funext h]
    exact (prior_risk_bounds hJ hq b0_pos.le b1_pos.le).2.2
  have mn : ∀ {q : ℝ}, q * b1 ≤ (1 - q) * b0 → min ((1 - q) * b0) (q * b1) = q * b1 := fun h => min_eq_right h
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h
    have low := low (by constructor <;> norm_num)
    have up := up (by constructor <;> norm_num)
    rw [mn (by cert)] at low
    have c : 0.00080 ≤ 0.2 * b1 * (1 - 0.00042) - √(0.2 * (1 - 0.2) * (b0 * b1)) * histAff six six 0.01 := by cert
    linarith
  · subst h
    have low := low (by constructor <;> norm_num)
    have up := up (by constructor <;> norm_num)
    rw [mn (by cert)] at low
    have c : 0.00202 ≤ 0.35 * b1 * (1 - 0.00042) - √(0.35 * (1 - 0.35) * (b0 * b1)) * histAff six six 0.01 := by cert
    linarith
  · subst h
    have low := low (by constructor <;> norm_num)
    have up := up (by constructor <;> norm_num)
    rw [mn (by cert)] at low
    have c : 0.00340 ≤ 0.5 * b1 * (1 - 0.00042) - √(0.5 * (1 - 0.5) * (b0 * b1)) * histAff six six 0.01 := by cert
    linarith
  · subst h
    have low := low (by constructor <;> norm_num)
    have up := up (by constructor <;> norm_num)
    rw [mn (by cert)] at low
    have c : 0.00491 ≤ 0.65 * b1 * (1 - 0.00042) - √(0.65 * (1 - 0.65) * (b0 * b1)) * histAff six six 0.01 := by cert
    linarith
  · subst h
    have low := low (by constructor <;> norm_num)
    have up := up (by constructor <;> norm_num)
    rw [mn (by cert)] at low
    have c : 0.00656 ≤ 0.8 * b1 * (1 - 0.00042) - √(0.8 * (1 - 0.8) * (b0 * b1)) * histAff six six 0.01 := by cert
    linarith

end Value

end Paper1Revision95F
