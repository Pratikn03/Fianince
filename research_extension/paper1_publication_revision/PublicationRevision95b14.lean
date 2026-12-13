import PublicationRevision95b4
import PublicationRevision95b13

/-!
# Paper 1, Revision 95b14: tagged flow removes the barrier (Online Supplement Proposition `prop:tagged`, S5.2)

* `disc`, `instrMat`, `limitCov`: `A_m = ∑_{s ≥ 0} r^s γ(s + m)`, `Σ = [[w A₀, γ 1], [w A₁, γ 0]]` and
  `V = Σ⁻¹ Ω Σ⁻ᵀ`, functions of `(w, r)`, the reporting variance and the price autocovariances only.
* `supp_S5_2_model`, `supp_S5_2_gammas`, `supp_S5_2_a`: the regression identity, the mixture form of the
  autocovariances, the determinant, and statement (a), the limiting normal law.
* `supp_S5_2_b`: statement (b), a bound on `V` uniform over a stable family.
* `supp_S5_2_c`, `supp_S5_2_c_path`: statement (c), for a fixed path and conditionally on the path.
-/

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95B

open Paper1Revision73 Paper1Revision82 Paper1Revision85 Paper1Revision86

universe u

section Matrices

/-- `A_m = ∑_{s ≥ 0} r^s γ(s + m)`. -/
noncomputable def disc (r : ℝ) (γ : ℕ → ℝ) (m : ℕ) : ℝ := ∑' s : ℕ, r^s*γ (s+m)

/-- The population instrument matrix `Σ = [[w A₀, γ(1)], [w A₁, γ(0)]]`. -/
noncomputable def instrMat (w r : ℝ) (γ : ℕ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![w*disc r γ 0, γ 1; w*disc r γ 1, γ 0]

/-- The limiting covariance matrix `V = Σ⁻¹ Ω Σ⁻ᵀ`. It is a function of the group's own `(w, r)`, of the reporting
variance and of the price autocovariances. -/
noncomputable def limitCov (σ2 w r : ℝ) (γ : ℕ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (instrMat w r γ)⁻¹*scoreCov σ2 r γ*(instrMat w r γ)⁻¹ᵀ

theorem disc_mixture {ι : Type*} [Fintype ι] {γ : ℕ → ℝ} {c l : ι → ℝ} (hγ : ∀ n, γ n = ∑ j, c j*l j^n)
    (hl : ∀ i, 0 ≤ l i ∧ l i < 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    disc r γ m = ∑ i, c i*l i^m/(1-r*l i) := by
  unfold disc
  simp only [hγ]
  exact (disc_sum c l hl hr0 hr1 m).tsum_eq

/-- **The determinant of `Σ`**, as displayed, and its lower bound when the modes with positive coefficient are at most
`λ̄`. -/
theorem instr_det {ι : Type*} [Fintype ι] {γ : ℕ → ℝ} {c l : ι → ℝ} (hγ : ∀ n, γ n = ∑ j, c j*l j^n) (hc : ∀ i, 0 ≤ c i)
    (hl : ∀ i, 0 ≤ l i ∧ l i < 1) {r w : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hw : 0 ≤ w) :
    (instrMat w r γ).det = w*∑ i, ∑ k, c i*c k*(1-l i*l k)/(1-r*l k) ∧
    ∀ lbar, (∀ i, 0 < c i → l i ≤ lbar) → lbar ≤ 1 →
      w*((1-lbar^2)*(γ 0*disc r γ 0)) ≤ (instrMat w r γ).det := by
  obtain ⟨h1, h2⟩ := det_formula c l hc hl hr0 hr1
  have e : (instrMat w r γ).det = w*∑ i, ∑ k, c i*c k*(1-l i*l k)/(1-r*l k) := by
    unfold instrMat
    rw [Matrix.det_fin_two_of, disc_mixture hγ hl hr0 hr1, disc_mixture hγ hl hr0 hr1, hγ 0, hγ 1, ← h1]; ring
  refine ⟨e, fun lbar hb hb1 => ?_⟩
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hw
  have := h2 lbar hb hb1
  rwa [← hγ 0, ← disc_mixture hγ hl hr0 hr1] at this

/-- Order relations between the moments. -/
theorem moment_order {ι : Type*} [Fintype ι] {γ : ℕ → ℝ} {c l : ι → ℝ} (hγ : ∀ n, γ n = ∑ j, c j*l j^n)
    (hc : ∀ i, 0 ≤ c i)
    (hl : ∀ i, 0 ≤ l i ∧ l i < 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∀ n, 0 ≤ γ n ∧ γ n ≤ γ 0) ∧ γ 0 ≤ disc r γ 0 ∧ 0 ≤ disc r γ 1 ∧ disc r γ 1 ≤ disc r γ 0 := by
  have hden (k : ι) : 0 < 1-r*l k := by nlinarith [(hl k).1, (hl k).2]
  have hden1 (k : ι) : 1-r*l k ≤ 1 := by nlinarith [(hl k).1, mul_nonneg hr0 (hl k).1]
  refine ⟨fun n => ?_, ?_, ?_, ?_⟩
  · rw [hγ n, hγ 0]
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (pow_nonneg (hl i).1 n), Finset.sum_le_sum fun i _ => ?_⟩
    rw [pow_zero]
    exact mul_le_mul_of_nonneg_left (pow_le_one₀ (hl i).1 (hl i).2.le) (hc i)
  · rw [disc_mixture hγ hl hr0 hr1, hγ 0]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [le_div_iff₀ (hden i), pow_zero, mul_one]
    exact mul_le_of_le_one_right (hc i) (hden1 i)
  · rw [disc_mixture hγ hl hr0 hr1]
    exact Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (hc i) (pow_nonneg (hl i).1 1)) (hden i).le
  · rw [disc_mixture hγ hl hr0 hr1, disc_mixture hγ hl hr0 hr1]
    refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (hden i).le
    rw [pow_zero, pow_one]
    exact mul_le_mul_of_nonneg_left (hl i).2.le (hc i)

theorem triple_bound (M N : Matrix (Fin 2) (Fin 2) ℝ) (s n : ℝ) (hM : ∀ i j, |M i j| ≤ s) (hN : ∀ i j, |N i j| ≤ n)
    (j k : Fin 2) : |(M*N*Mᵀ) j k| ≤ 4*s^2*n := by
  have hs : 0 ≤ s := (abs_nonneg _).trans (hM 0 0)
  have hn : 0 ≤ n := (abs_nonneg _).trans (hN 0 0)
  have h1 (p q : Fin 2) : |M j p*N p q*M k q| ≤ s^2*n := by
    rw [abs_mul, abs_mul]
    calc |M j p| * |N p q| * |M k q| ≤ s*n*s := by gcongr <;> [exact hM _ _; exact hN _ _; exact hM _ _]
      _ = s^2*n := by ring
  have e : (M*N*Mᵀ) j k = M j 0*N 0 0*M k 0+M j 1*N 1 0*M k 0+(M j 0*N 0 1*M k 1+M j 1*N 1 1*M k 1) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [e]
  have a1 := abs_add_le (M j 0*N 0 0*M k 0+M j 1*N 1 0*M k 0) (M j 0*N 0 1*M k 1+M j 1*N 1 1*M k 1)
  have a2 := abs_add_le (M j 0*N 0 0*M k 0) (M j 1*N 1 0*M k 0)
  have a3 := abs_add_le (M j 0*N 0 1*M k 1) (M j 1*N 1 1*M k 1)
  linarith [h1 0 0, h1 1 0, h1 0 1, h1 1 1]

theorem smul_entry_bound {d a b c e s : ℝ} (h1 : |d*a| ≤ s) (h2 : |d*b| ≤ s) (h3 : |d*c| ≤ s) (h4 : |d*e| ≤ s)
    (p q : Fin 2) :
    |(d • !![a, b; c, e]) p q| ≤ s := by
  fin_cases p <;> fin_cases q
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem scoreCov_eq (σ2 r : ℝ) (γ : ℕ → ℝ) : scoreCov σ2 r γ = σ2 • !![γ 0+r^2*γ 0-r*γ 1-r*γ 1, γ 1+r^2*γ 1-r*γ 0-r*γ 2;
    γ 1+r^2*γ 1-r*γ 0-r*γ 2, γ 0+r^2*γ 0-r*γ 1-r*γ 1] := by
  unfold scoreCov
  congr 1
  ext i j
  fin_cases i <;> fin_cases j
  · show (1+r^2)*γ 0-r*(γ 1+γ 1) = γ 0+r^2*γ 0-r*γ 1-r*γ 1; ring
  · show (1+r^2)*γ 1-r*(γ 0+γ 2) = γ 1+r^2*γ 1-r*γ 0-r*γ 2; ring
  · show (1+r^2)*γ 1-r*(γ 2+γ 0) = γ 1+r^2*γ 1-r*γ 0-r*γ 2; ring
  · show (1+r^2)*γ 0-r*(γ 1+γ 1) = γ 0+r^2*γ 0-r*γ 1-r*γ 1; ring

/-- Entries of the score covariance. -/
theorem scoreCov_bound {σ2 r : ℝ} {γ : ℕ → ℝ} (hσ : 0 ≤ σ2) (hr0 : 0 ≤ r) (hr1 : r < 1) (hg : 0 ≤ γ 0)
    (o : ∀ n, 0 ≤ γ n ∧ γ n ≤ γ 0) (p q : Fin 2) : |scoreCov σ2 r γ p q| ≤ 4*σ2*γ 0 := by
  have k1 := o 1
  have k2 := o 2
  have hr2 : r^2 ≤ 1 := pow_le_one₀ hr0 hr1.le
  have hm (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ γ 0) : 0 ≤ x*y ∧ x*y ≤ γ 0 :=
    ⟨mul_nonneg hx0 hy0, (mul_le_of_le_one_left hy0 hx1).trans hy1⟩
  have f1 := hm r (γ 1) hr0 hr1.le k1.1 k1.2
  have f2 := hm r (γ 0) hr0 hr1.le hg le_rfl
  have f3 := hm r (γ 2) hr0 hr1.le k2.1 k2.2
  have f4 := hm (r^2) (γ 0) (sq_nonneg r) hr2 hg le_rfl
  have f5 := hm (r^2) (γ 1) (sq_nonneg r) hr2 k1.1 k1.2
  have hb (z : ℝ) (hz : |z| ≤ 4*γ 0) : |σ2*z| ≤ 4*σ2*γ 0 := by
    rw [abs_mul, abs_of_nonneg hσ]
    calc σ2 * |z| ≤ σ2*(4*γ 0) := mul_le_mul_of_nonneg_left hz hσ
      _ = _ := by ring
  have d1 : |γ 0+r^2*γ 0-r*γ 1-r*γ 1| ≤ 4*γ 0 := abs_le.mpr ⟨by linarith, by linarith⟩
  have d2 : |γ 1+r^2*γ 1-r*γ 0-r*γ 2| ≤ 4*γ 0 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [scoreCov_eq]
  exact smul_entry_bound (hb _ d1) (hb _ d2) (hb _ d2) (hb _ d1) p q

/-- **The limiting covariance is bounded**, with the bound written out. -/
theorem limitCov_bound {ι : Type*} [Fintype ι] {γ : ℕ → ℝ} {c l : ι → ℝ} (hγ : ∀ n, γ n = ∑ j, c j*l j^n)
    (hc : ∀ i, 0 ≤ c i) (hl : ∀ i, 0 ≤ l i ∧ l i < 1) {r w σ2 lbar wmin γmin : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hσ : 0 ≤ σ2)
    (hwmin : 0 < wmin) (hw : wmin ≤ w) (hγmin : 0 < γmin) (hγ0 : γmin ≤ γ 0) (hlb : ∀ i, 0 < c i → l i ≤ lbar)
    (hlb0 : 0 ≤ lbar) (hlb1 : lbar < 1) (j k : Fin 2) :
    |limitCov σ2 w r γ j k| ≤ 16*σ2*(1+1/wmin)^2/((1-lbar^2)^2*γmin) := by
  obtain ⟨o1, o2, o3, o4⟩ := moment_order hγ hc hl hr0 hr1
  have hw0 : 0 < w := hwmin.trans_le hw
  have hg : 0 < γ 0 := hγmin.trans_le hγ0
  have hA : 0 < disc r γ 0 := hg.trans_le o2
  have hlam : 0 < 1-lbar^2 := by nlinarith
  have hdet := (instr_det hγ hc hl hr0 hr1 hw0.le).2 lbar hlb hlb1.le
  set D := (instrMat w r γ).det with hD
  have hlow : 0 < w*((1-lbar^2)*(γ 0*disc r γ 0)) := by positivity
  have hD0 : 0 < D := hlow.trans_le hdet
  set s := (1+1/wmin)/((1-lbar^2)*γ 0) with hs
  have hinv : (instrMat w r γ)⁻¹ = D⁻¹ • !![γ 0, -γ 1; -(w*disc r γ 1), w*disc r γ 0] := by
    rw [Matrix.inv_def, ← hD, Ring.inverse_eq_inv']
    congr 1
    unfold instrMat; rw [Matrix.adjugate_fin_two_of]
  have b1 : D⁻¹*γ 0 ≤ s := by
    rw [inv_mul_le_iff₀ hD0, hs, mul_div_assoc', le_div_iff₀ (by positivity)]
    have h1 : γ 0*(1-lbar^2)*γ 0 ≤ (1/wmin)*D := by
      have h2 : w*((1-lbar^2)*(γ 0*γ 0)) ≤ D := le_trans (by gcongr) hdet
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hwmin]
      nlinarith [mul_pos hlam (mul_pos hg hg)]
    nlinarith
  have b2 : D⁻¹*(w*disc r γ 0) ≤ s := by
    rw [inv_mul_le_iff₀ hD0, hs, mul_div_assoc', le_div_iff₀ (by positivity)]
    have : 0 < 1/wmin := by positivity
    nlinarith
  have hDi : 0 < D⁻¹ := inv_pos.mpr hD0
  have hMb (p q : Fin 2) : |(instrMat w r γ)⁻¹ p q| ≤ s := by
    have g1 : D⁻¹*γ 1 ≤ s := (mul_le_mul_of_nonneg_left (o1 1).2 hDi.le).trans b1
    have g2 : D⁻¹*(w*disc r γ 1) ≤ s := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left o4 hw0.le) hDi.le).trans
        b2
    rw [hinv]
    refine smul_entry_bound ?_ ?_ ?_ ?_ p q
    · rw [abs_of_pos (mul_pos hDi hg)]; exact b1
    · rw [mul_neg, abs_neg, abs_of_nonneg (mul_nonneg hDi.le (o1 1).1)]; exact g1
    · rw [mul_neg, abs_neg, abs_of_nonneg (mul_nonneg hDi.le (mul_nonneg hw0.le o3))]; exact g2
    · rw [abs_of_pos (mul_pos hDi (mul_pos hw0 hA))]; exact b2
  have hNb := scoreCov_bound hσ hr0 hr1 hg.le o1
  refine (triple_bound _ _ s (4*σ2*γ 0) hMb hNb j k).trans ?_
  have e : 4*s^2*(4*σ2*γ 0) = 16*σ2*(1+1/wmin)^2/((1-lbar^2)^2*γ 0) := by rw [hs]; field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hγ0 (by positivity))

end Matrices

section Core

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ ε : ℤ → Ω → ℝ} {v σ2 : ℝ}

/-- Positive determinant, and the moments of price and flow, from the filter form. -/
theorem moments_core {ι : Type*} [Fintype ι] (hξ : Shocks P ξ v) (hv : 0 < v) {X U : ℤ → Ω → ℝ} (hX : Lin P ξ X)
    (hU : Lin P ξ U) {r w : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hw : 0 < w)
    (hflow : ∀ t, ∀ᵐ ω ∂P, U (t+1) ω = r*U t ω+w*X (t+1) ω) {γ : ℕ → ℝ}
    (hγ : ∀ (t : ℤ) (n : ℕ), ∫ ω, X t ω*X (t+n) ω ∂P = γ n) {c l : ι → ℝ} (hmix : ∀ n, γ n = ∑ j, c j*l j^n)
    (hc : ∀ i, 0 ≤ c i) (hl : ∀ i, 0 ≤ l i ∧ l i < 1) (hγv : v ≤ γ 0) :
    0 < (instrMat w r γ).det ∧
      ∀ t, ∫ ω, X t ω*U t ω ∂P = w*disc r γ 0 ∧ ∫ ω, X (t+1) ω*U t ω ∂P = w*disc r γ 1 := by
  have hm (n : ℕ) (t : ℤ) : ∫ ω, X (t+n) ω*U t ω ∂P = w*disc r γ n := by
    have h1 := flow_moment hξ hX hU hr0 hr1 hflow hγ n t
    rw [← h1.tsum_eq, tsum_mul_left]; rfl
  have m0 (t : ℤ) : ∫ ω, X t ω*U t ω ∂P = w*disc r γ 0 := by simpa using hm 0 t
  have m1 (t : ℤ) : ∫ ω, X (t+1) ω*U t ω ∂P = w*disc r γ 1 := by simpa using hm 1 t
  -- all modes are at most one number below one
  obtain ⟨lbar, hlb0, hlb1, hlb⟩ : ∃ lbar, 0 ≤ lbar ∧ lbar < 1 ∧ ∀ i, l i ≤ lbar := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨0, le_rfl, one_pos, fun i => h.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_max l
      exact ⟨l i, (hl i).1, (hl i).2, hi⟩
  obtain ⟨-, o2, -, -⟩ := moment_order hmix hc hl hr0 hr1
  have hg : 0 < γ 0 := hv.trans_le hγv
  have hlam : 0 < 1-lbar^2 := by nlinarith
  have hA : 0 < disc r γ 0 := hg.trans_le o2
  exact ⟨lt_of_lt_of_le (by positivity) ((instr_det hmix hc hl hr0 hr1 hw.le).2 lbar (fun i _ => hlb i) hlb1.le),
    fun t => ⟨m0 t, m1 t⟩⟩

/-- Positive determinant, the moments of price and flow, and the limiting normal law, from the filter form. -/
theorem clt_core {ι : Type*} [Fintype ι] (hξ : Shocks P ξ v) (hv : 0 < v) (hε : Shocks P ε σ2)
    (hind : IndepFun (fun ω t => ξ t ω) (fun ω t => ε t ω) P) {X U : ℤ → Ω → ℝ} (hX : Lin P ξ X) (hU : Lin P ξ U)
    {r w : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hw : 0 < w) (hflow : ∀ t, ∀ᵐ ω ∂P, U (t+1) ω = r*U t ω+w*X (t+1) ω) {γ : ℕ → ℝ}
    (hγ : ∀ (t : ℤ) (n : ℕ), ∫ ω, X t ω*X (t+n) ω ∂P = γ n) {c l : ι → ℝ} (hmix : ∀ n, γ n = ∑ j, c j*l j^n)
    (hc : ∀ i, 0 ≤ c i) (hl : ∀ i, 0 ≤ l i ∧ l i < 1) (hγv : v ≤ γ 0) :
    0 < (instrMat w r γ).det ∧ (∀ t, ∫ ω, X t ω*U t ω ∂P = w*disc r γ 0 ∧ ∫ ω, X (t+1) ω*U t ω ∂P = w*disc r γ 1) ∧
    TendstoInDistribution (ivError X U ε r w) atTop id (fun _ => P)
      (multivariateGaussian (0:Vec2) (limitCov σ2 w r γ)) := by
  obtain ⟨hdet, hm⟩ := moments_core hξ hv hX hU hr0 hr1 hw hflow hγ hmix hc hl hγv
  refine ⟨hdet, hm, ?_⟩
  have hdet' : 0 < w*disc r γ 0*γ 0-γ 1*(w*disc r γ 1) := by
    rwa [instrMat, Matrix.det_fin_two_of] at hdet
  exact iv_clt hξ hε hind hX hU (fun t n _ => hγ t n) (hm 0).1 (by simpa using (hm 0).2) hflow hdet'

end Core

section Tagged

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ ε : ℤ → Ω → ℝ} {v σ2 : ℝ}

omit [IsProbabilityMeasure P] in
/-- **S5.2, the regression.** With `u_{i,t} = q_i y_{i,t}` and the reported flow `ũ = u + ε`:
`ũ_{t+1} = r ũ_t + w x_{t+1} + (ε_{t+1} - r ε_t)`. -/
theorem supp_S5_2_model {K : ℕ} {a κ : ℝ} {w r : Fin K → ℝ} (hr1 : ∀ i, r i < 1) {x : ℤ → Ω → ℝ} {y : Fin K → ℤ → Ω → ℝ}
    (hl : StationaryLoop P Finset.univ (fun i => w i/(1-r i)) (fun i => 1-r i) a κ ξ x y) (i : Fin K) (t : ℤ) :
    ∀ᵐ ω ∂P, w i/(1-r i)*y i (t+1) ω+ε (t+1) ω =
      r i*(w i/(1-r i)*y i t ω+ε t ω)+w i*x (t+1) ω+(ε (t+1) ω-r i*ε t ω) := by
  filter_upwards [hl.memory i (Finset.mem_univ _) t] with ω hω
  have : 1-r i ≠ 0 := by have := hr1 i; intro h; linarith
  rw [hω]; field_simp; ring

/-- **S5.2, statement (a).** The stationary closed loop of `K` groups with nonnegative weights and memories in
`[0, 1)`, budget below one, driven by independent identically distributed centered innovations of variance `v > 0`;
group `i` has weight `w_i > 0`; the reporting errors are independent, identically distributed, centered, with variance
`σ_f²`, and independent of the whole innovation sequence. Then: the autocovariances are `γ(s) = ∑ c_ℓ λ_ℓ^{|s|}` with
`c_ℓ ≥ 0`, `0 ≤ λ_ℓ < 1` (at most `K + 1` modes); the determinant of `Σ` is as displayed and positive; `Σ` consists of
the moments `E x_{t-1} u_{t-1} = w A₀`, `E x_t u_{t-1} = w A₁`, `γ(1)`, `γ(0)`; and `√T (β̂ - β) → N(0, V)` in
distribution. No limit theorem is assumed. -/
theorem supp_S5_2_a {K : ℕ} {a κ : ℝ} {w r : Fin K → ℝ} (ha : 0 ≤ a) (hκ : 0 < κ) (hw : ∀ i, 0 ≤ w i)
    (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i < 1) (hS : a+κ*∑ i, w i/(1-r i) < 1) (hξ : Shocks P ξ v) (hv : 0 < v) (hε : Shocks P ε σ2)
    (hind : IndepFun (fun ω t => ξ t ω) (fun ω t => ε t ω) P) {x : ℤ → Ω → ℝ} {y : Fin K → ℤ → Ω → ℝ}
    (hl : StationaryLoop P Finset.univ (fun i => w i/(1-r i)) (fun i => 1-r i) a κ ξ x y) (i : Fin K) (hwi : 0 < w i) :
    let u : ℤ → Ω → ℝ := fun t ω => w i/(1-r i)*y i t ω
    let γ : ℕ → ℝ := fun n => ∫ ω, x 0 ω*x n ω ∂P
    (∃ c l : Option (Fin K) → ℝ, (∀ j, 0 ≤ c j) ∧ (∀ j, 0 ≤ l j ∧ l j < 1) ∧
      (∀ s t : ℤ, ∫ ω, x s ω*x t ω ∂P = ∑ j, c j*l j^(s-t).natAbs) ∧
      (instrMat (w i) (r i) γ).det = w i*∑ j, ∑ k, c j*c k*(1-l j*l k)/(1-r i*l k)) ∧
    0 < (instrMat (w i) (r i) γ).det ∧
    (∀ t, ∫ ω, x t ω*u t ω ∂P = w i*disc (r i) γ 0 ∧ ∫ ω, x (t+1) ω*u t ω ∂P = w i*disc (r i) γ 1) ∧
    TendstoInDistribution (ivError x u ε (r i) (w i)) atTop id (fun _ => P)
      (multivariateGaussian (0:Vec2) (limitCov σ2 (w i) (r i) γ)) := by
  intro u γ
  obtain ⟨c, l, F⟩ := loop_facts ha hκ hw hr0 hr1 hS hξ hl
  refine ⟨⟨c, l, F.coef, F.modes, fun s t => ?_, (instr_det F.mixture F.coef F.modes (hr0 i) (hr1 i) hwi.le).1⟩,
    clt_core hξ hv hε hind F.price_alin.lin (F.flow_alin i).lin (hr0 i) (hr1 i) hwi (F.flow_step i) F.cov F.mixture
        F.coef F.modes
      F.variance⟩
  rcases le_total s t with h | h
  · have h1 := F.cov s (t-s).toNat
    rw [show s+((t-s).toNat:ℤ) = t by omega] at h1
    rw [h1, F.mixture, show (t-s).toNat = (s-t).natAbs by omega]
  · have h1 := F.cov t (s-t).toNat
    rw [show t+((s-t).toNat:ℤ) = s by omega] at h1
    rw [show (s-t).natAbs = (s-t).toNat by omega, ← F.mixture, ← h1]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)

/-- **S5.2, the matrices `Γ₀ = E Z_t Z_tᵀ` and `Γ₁ = E Z_t Z_{t-1}ᵀ`**, `Z_t = (x_{t-1}, x_t)`, are those of
`scoreCov`. -/
theorem supp_S5_2_gammas {K : ℕ} {a κ : ℝ} {w r : Fin K → ℝ} (ha : 0 ≤ a) (hκ : 0 < κ) (hw : ∀ i, 0 ≤ w i)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (hS : a+κ*∑ i, w i/(1-r i) < 1) (hξ : Shocks P ξ v) {x : ℤ → Ω → ℝ}
    {y : Fin K → ℤ → Ω → ℝ} (hl : StationaryLoop P Finset.univ (fun i => w i/(1-r i)) (fun i => 1-r i) a κ ξ x y)
    (t : ℤ) :
    let γ : ℕ → ℝ := fun n => ∫ ω, x 0 ω*x n ω ∂P
    let Z : ℤ → Fin 2 → Ω → ℝ := fun t => ![x (t-1), x t]
    (∀ j k, ∫ ω, Z t j ω*Z t k ω ∂P = !![γ 0, γ 1; γ 1, γ 0] j k) ∧
    (∀ j k, ∫ ω, Z t j ω*Z (t-1) k ω ∂P = !![γ 1, γ 0; γ 2, γ 1] j k) ∧
    ∀ σ2 ρ, scoreCov σ2 ρ γ = σ2 • ((1+ρ^2) • !![γ 0, γ 1; γ 1, γ 0]-ρ • (!![γ 1, γ 0; γ 2, γ 1]+
      !![γ 1, γ 0; γ 2, γ 1]ᵀ)) := by
  intro γ Z
  obtain ⟨c, l, F⟩ := loop_facts ha hκ hw hr0 hr1 hS hξ hl
  have hg (s t : ℤ) (n : ℕ) (h : t = s+n) : ∫ ω, x s ω*x t ω ∂P = γ n ∧ ∫ ω, x t ω*x s ω ∂P = γ n := by
    subst h
    exact ⟨F.cov s n, (integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)).trans (F.cov s n)⟩
  refine ⟨fun j k => ?_, fun j k => ?_, fun _ _ => rfl⟩
  · fin_cases j <;> fin_cases k
    · exact (hg (t-1) (t-1) 0 (by simp)).1
    · exact (hg (t-1) t 1 (by push_cast; ring)).1
    · exact (hg (t-1) t 1 (by push_cast; ring)).2
    · exact (hg t t 0 (by simp)).1
  · fin_cases j <;> fin_cases k
    · exact (hg (t-1-1) (t-1) 1 (by push_cast; ring)).2
    · exact (hg (t-1) (t-1) 0 (by simp)).1
    · exact (hg (t-1-1) t 2 (by push_cast; ring)).2
    · exact (hg (t-1) t 1 (by push_cast; ring)).2

/-- **S5.2, statement (b).** The uniformly stable family: impact at most `κ̄`, total weight at most `W̄`, memories at
most `r̄ < 1`, budget at most `1 - m`; price variance at least `γ_min > 0`, weight of the group at least `w_min > 0`.
One constant bounds every entry of the limiting covariance matrix, for every number of groups and every configuration
of their memories; it does not depend on `|r_i - r_j|`. -/
theorem supp_S5_2_b (κb Wb rb m σ2 γmin wmin : ℝ) (hκb : 0 ≤ κb) (hWb : 0 ≤ Wb) (hrb : rb < 1) (hm : 0 < m)
    (hσ : 0 ≤ σ2) (hγmin : 0 < γmin) (hwmin : 0 < wmin) :
    ∃ B : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℤ → Ω → ℝ) (v : ℝ)
      (K : ℕ) (a κ : ℝ) (w r : Fin K → ℝ) (x : ℤ → Ω → ℝ) (y : Fin K → ℤ → Ω → ℝ), Shocks P ξ v → 0 ≤ a → 0 < κ → κ ≤
      κb →
      (∀ i, 0 ≤ w i) → ∑ i, w i ≤ Wb → (∀ i, 0 ≤ r i) → (∀ i, r i ≤ rb) → a+κ*∑ i, w i/(1-r i) ≤ 1-m →
      StationaryLoop P Finset.univ (fun i => w i/(1-r i)) (fun i => 1-r i) a κ ξ x y → γmin ≤ ∫ ω, (x 0 ω)^2 ∂P →
      ∀ i, wmin ≤ w i → ∀ j k, |limitCov σ2 (w i) (r i) (fun n => ∫ ω, x 0 ω*x n ω ∂P) j k| ≤ B := by
  refine ⟨16*σ2*(1+1/wmin)^2/((1-((decayZ κb Wb rb m)⁻¹)^2)^2*γmin), ?_⟩
  intro Ω _ P _ ξ v K a κ w r x y hξ ha hκ hκ1 hw hW hr0 hr1 hS hl hγ i hwi j k
  have hr1' (i : Fin K) : r i < 1 := (hr1 i).trans_lt hrb
  obtain ⟨c, l, F⟩ := loop_facts ha hκ hw hr0 hr1' (by linarith) hξ hl
  have hz := decayZ_gt hκb hWb hrb hm
  refine limitCov_bound F.mixture F.coef F.modes (hr0 i) (hr1' i) hσ hwmin hwi hγmin ?_
    (F.decay κb Wb rb m hκ1 hW hr1 hrb hm hS) (by positivity) (inv_lt_one_of_one_lt₀ hz) j k
  refine hγ.trans (le_of_eq ?_)
  exact integral_congr_ae (ae_of_all _ fun ω => by simp [pow_two])

end Tagged

section FiniteSample

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `M_T = ∑_{t=1}^T (x_{t-1}² + x_t²)`. -/
def sumSq (x : ℕ → ℝ) (T : ℕ) : ℝ := m0 x T+s22 x T

/-- `λ_η = 2 σ_f (M_T/η)^{1/2}`. -/
noncomputable def lamEta (σf η : ℝ) (x : ℕ → ℝ) (T : ℕ) : ℝ := 2*σf*Real.sqrt (sumSq x T/η)

/-- The estimator is defined and satisfies the two displayed bounds. -/
def GoodIV (σf η r w : ℝ) (x u : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : Prop :=
  ivDet x u ε T ω ≠ 0 ∧ |ivRate x u ε T ω-r| ≤ 4*(1+r)*lamEta σf η x T*sumSq x T/|dbar x u T| ∧
    |ivWeight x u ε T ω-w| ≤ 2*(1+r)*lamEta σf η x T*(|a11 x u T|+|a21 x u T|+2*lamEta σf η x T)/|dbar x u T|

/-- **S5.2, statement (c), for a fixed path.** `A₁ = a11`, `A₂ = a21`, `D̄_T = dbar`. For every path `x`, flow `u` with
`u_{t+1} = r u_t + w x_{t+1}`, sample size `T` and `η ∈ (0, 1)`: if `D̄_T ≠ 0` and `4 λ_η M_T ≤ |D̄_T|`, then with
probability at least `1 - η` the estimator is defined and both displayed bounds hold. The errors need only be
uncorrelated across dates with second moment `σ_f²`, which may be zero. -/
theorem supp_S5_2_c (P : Measure Ω) [IsProbabilityMeasure P] (ε : ℕ → Ω → ℝ) (σf : ℝ) (hσ : 0 ≤ σf)
    (hL2 : ∀ t, MemLp (ε t) 2 P) (hcov : ∀ s t, ∫ ω, ε s ω*ε t ω ∂P = if s = t then σf^2 else 0) (x u : ℕ → ℝ) (r w : ℝ)
    (hr : 0 ≤ r) (hu : ∀ t, u (t+1) = r*u t+w*x (t+1)) (T : ℕ) (η : ℝ) (hη : 0 < η) (hD : dbar x u T ≠ 0)
    (hcond : 4*lamEta σf η x T*sumSq x T ≤ |dbar x u T|) : P.real {ω | ¬ GoodIV σf η r w x u ε T ω} ≤ η := by
  rcases hσ.eq_or_lt with h0 | h0
  · -- no reporting noise: the estimator is exact
    subst h0
    have hz : ∀ᵐ ω ∂P, ∀ t, ε t ω = 0 := by
      rw [ae_all_iff]
      intro t
      have h1 := hcov t t
      simp only [ite_true] at h1
      have h2 : ∫ ω, (ε t ω)^2 ∂P = 0 := by
        rw [show ∫ ω, (ε t ω)^2 ∂P = ∫ ω, ε t ω*ε t ω ∂P from integral_congr_ae (ae_of_all _ fun ω => pow_two _), h1];
            ring
      have h3 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hL2 t).integrable_sq).mp h2
      filter_upwards [h3] with ω hω
      exact pow_eq_zero_iff two_ne_zero |>.mp hω
    have : P {ω | ¬ GoodIV 0 η r w x u ε T ω} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) hz
      intro hcon
      apply hω
      have hcon : ∀ t, ε t ω = 0 := hcon
      have e1 := ivS11_eq x u ε T ω
      have e2 := ivS21_eq x u ε T ω
      have e3 := ivH1_eq x u ε T r w hu ω
      have e4 := ivH2_eq x u ε T r w hu ω
      simp only [hcon, mul_zero, Finset.sum_const_zero, add_zero] at e1 e2 e3 e4
      have e5 : ivDet x u ε T ω = dbar x u T := by unfold ivDet dbar; rw [e1, e2]
      have e6 : ivRate x u ε T ω = r := by
        unfold ivRate; rw [e5, e3, e4, div_eq_iff hD]; unfold dbar; ring
      have e7 : ivWeight x u ε T ω = w := by
        unfold ivWeight; rw [e5, e1, e2, e3, e4, div_eq_iff hD]; unfold dbar; ring
      refine ⟨by rw [e5]; exact hD, ?_, ?_⟩
      · rw [e6, sub_self, abs_zero]; simp [lamEta]
      · rw [e7, sub_self, abs_zero]; simp [lamEta]
    rw [measureReal_def, this]; simpa using hη.le
  · have h := prop_tagged_finite_sample_explicit P ε σf h0 hL2 hcov x u r w hu T η hη hD (by
      unfold lamEta sumSq at hcond; linarith)
    rw [abs_of_nonneg hr] at h
    refine real_le_of_imp h fun ω hgood => ⟨hgood.1, ?_, ?_⟩
    · refine hgood.2.1.trans (le_of_eq ?_)
      unfold lamEta sumSq; ring
    · refine hgood.2.2.trans (le_of_eq ?_)
      unfold lamEta sumSq; ring

/-- **S5.2, statement (c), conditionally on the full path.** `Z` is the whole stationary path, with values in any
measurable space (for example all prices `(x_s)`, `s` an integer); prices and flows at dates `t ≥ 0` are functions of
`Z`; the reporting errors are independent of `Z`. For every measurable set `H` of paths that satisfy the recursion and
the two conditions, the probability that the path is in `H` and the conclusion fails is at most `η` times the
probability of `H`: the conditional failure probability given the full path is at most `η` wherever the conditions
hold. -/
theorem supp_S5_2_c_path {E : Type*} [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (ε : ℕ → Ω → ℝ)
    (σf : ℝ)
    (hσ : 0 ≤ σf) (hm : ∀ t, Measurable (ε t)) (hL2 : ∀ t, MemLp (ε t) 2 P)
    (hcov : ∀ s t, ∫ ω, ε s ω*ε t ω ∂P = if s = t then σf^2 else 0) (Z : Ω → E) (hZ : Measurable Z)
    (hind : IndepFun Z (fun ω t => ε t ω) P) (x u : ℕ → E → ℝ) (hx : ∀ t, Measurable (x t)) (hu : ∀ t, Measurable (u t))
    (r w : ℝ) (hr : 0 ≤ r) (T : ℕ) (η : ℝ) (hη : 0 < η) (H : Set E) (hH : MeasurableSet H)
    (hgood : ∀ z ∈ H, (∀ t, u (t+1) z = r*u t z+w*x (t+1) z) ∧ dbar (fun t => x t z) (fun t => u t z) T ≠ 0 ∧
      4*lamEta σf η (fun t => x t z) T*sumSq (fun t => x t z) T ≤ |dbar (fun t => x t z) (fun t => u t z) T|) :
    P {ω | Z ω ∈ H ∧ ¬ GoodIV σf η r w (fun t => x t (Z ω)) (fun t => u t (Z ω)) ε T ω} ≤
        ENNReal.ofReal η*P {ω | Z ω ∈ H} := by
  let V : Ω → ℕ → ℝ := fun ω t => ε t ω
  have hV : Measurable V := Measurable.of_eval hm
  have hpV : IsProbabilityMeasure (P.map V) := inferInstance
  have hprod : P.map (fun ω => (Z ω, V ω)) = (P.map Z).prod (P.map V) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hV.aemeasurable).mp hind
  let e0 : ℕ → (ℕ → ℝ) → ℝ := fun t z => z t
  let G : Set (E × (ℕ → ℝ)) := {z | z.1 ∈ H ∧ ¬ GoodIV σf η r w (fun t => x t z.1) (fun t => u t z.1) e0 T z.2}
  have c1 (t : ℕ) : Measurable fun z : E × (ℕ → ℝ) => x t z.1 := (hx t).comp measurable_fst
  have c2 (t : ℕ) : Measurable fun z : E × (ℕ → ℝ) => u t z.1 := (hu t).comp measurable_fst
  have c3 (t : ℕ) : Measurable fun z : E × (ℕ → ℝ) => e0 t z.2 := (measurable_pi_apply t).comp measurable_snd
  have hG : MeasurableSet G := by
    have s1 : Measurable fun z : E × (ℕ → ℝ) => m0 (fun t => x t z.1) T :=
      Finset.measurable_sum _ fun t _ => (c1 t).pow_const 2
    have s2 : Measurable fun z : E × (ℕ → ℝ) => s22 (fun t => x t z.1) T :=
      Finset.measurable_sum _ fun t _ => (c1 (t+1)).pow_const 2
    have s3 : Measurable fun z : E × (ℕ → ℝ) => s12 (fun t => x t z.1) T :=
      Finset.measurable_sum _ fun t _ => (c1 t).mul (c1 (t+1))
    have s4 : Measurable fun z : E × (ℕ → ℝ) => a11 (fun t => x t z.1) (fun t => u t z.1) T :=
      Finset.measurable_sum _ fun t _ => (c1 t).mul (c2 t)
    have s5 : Measurable fun z : E × (ℕ → ℝ) => a21 (fun t => x t z.1) (fun t => u t z.1) T :=
      Finset.measurable_sum _ fun t _ => (c1 (t+1)).mul (c2 t)
    have s6 : Measurable fun z : E × (ℕ → ℝ) => ivS11 (fun t => x t z.1) (fun t => u t z.1) e0 T z.2 :=
      Finset.measurable_sum _ fun t _ => (c1 t).mul ((c2 t).add (c3 t))
    have s7 : Measurable fun z : E × (ℕ → ℝ) => ivS21 (fun t => x t z.1) (fun t => u t z.1) e0 T z.2 :=
      Finset.measurable_sum _ fun t _ => (c1 (t+1)).mul ((c2 t).add (c3 t))
    have s8 : Measurable fun z : E × (ℕ → ℝ) => ivH1 (fun t => x t z.1) (fun t => u t z.1) e0 T z.2 :=
      Finset.measurable_sum _ fun t _ => (c1 t).mul ((c2 (t+1)).add (c3 (t+1)))
    have s9 : Measurable fun z : E × (ℕ → ℝ) => ivH2 (fun t => x t z.1) (fun t => u t z.1) e0 T z.2 :=
      Finset.measurable_sum _ fun t _ => (c1 (t+1)).mul ((c2 (t+1)).add (c3 (t+1)))
    have d1 : Measurable fun z : E × (ℕ → ℝ) => dbar (fun t => x t z.1) (fun t => u t z.1) T :=
        (s4.mul s2).sub (s3.mul s5)
    have d2 : Measurable fun z : E × (ℕ → ℝ) => ivDet (fun t => x t z.1) (fun t => u t z.1) e0 T z.2 :=
      (s6.mul s2).sub (s3.mul s7)
    have d3 : Measurable fun z : E × (ℕ → ℝ) => ivRate (fun t => x t z.1) (fun t => u t z.1) e0 T z.2 :=
      ((s8.mul s2).sub (s3.mul s9)).div d2
    have d4 : Measurable fun z : E × (ℕ → ℝ) => ivWeight (fun t => x t z.1) (fun t => u t z.1) e0 T z.2 :=
      ((s6.mul s9).sub (s7.mul s8)).div d2
    have d5 : Measurable fun z : E × (ℕ → ℝ) => sumSq (fun t => x t z.1) T := s1.add s2
    have d6 : Measurable fun z : E × (ℕ → ℝ) => lamEta σf η (fun t => x t z.1) T :=
      ((d5.div_const η).sqrt).const_mul _
    have abs' {f : E × (ℕ → ℝ) → ℝ} (hf : Measurable f) : Measurable fun z => |f z| :=
      continuous_abs.measurable.comp hf
    refine (measurable_fst hH).inter (MeasurableSet.compl ?_)
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · exact (measurableSet_eq_fun d2 measurable_const).compl
    · exact measurableSet_le (abs' (d3.sub_const r)) (((d6.const_mul _).mul d5).div (abs' d1))
    · exact measurableSet_le (abs' (d4.sub_const w))
        (((d6.const_mul _).mul (((abs' s4).add (abs' s5)).add (d6.const_mul 2))).div (abs' d1))
  have e1 : P {ω | Z ω ∈ H ∧ ¬ GoodIV σf η r w (fun t => x t (Z ω)) (fun t => u t (Z ω)) ε T ω} =
      ((P.map Z).prod (P.map V)) G := by
    rw [← hprod, Measure.map_apply (hZ.prodMk hV) hG]; rfl
  have e2 : P {ω | Z ω ∈ H} = (P.map Z) H := (Measure.map_apply hZ hH).symm
  rw [e1, e2, Measure.prod_apply hG]
  have hb (p : E) : (P.map V) (Prod.mk p ⁻¹' G) ≤ H.indicator (fun _ => ENNReal.ofReal η) p := by
    by_cases hp : p ∈ H
    · rw [indicator_of_mem hp, Measure.map_apply hV (measurable_prodMk_left hG)]
      obtain ⟨g1, g2, g3⟩ := hgood p hp
      have h := supp_S5_2_c P ε σf hσ hL2 hcov (fun t => x t p) (fun t => u t p) r w hr g1 T η hη g2 g3
      rw [measureReal_def, ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη.le] at h
      exact (measure_mono fun ω hω => hω.2).trans h
    · rw [indicator_of_notMem hp, nonpos_iff_eq_zero]
      have : Prod.mk p ⁻¹' G = ∅ := by
        ext z; simp only [mem_preimage, mem_empty_iff_false, iff_false]; exact fun h => hp h.1
      rw [this, measure_empty]
  refine (lintegral_mono hb).trans ?_
  rw [lintegral_indicator_const hH]

end FiniteSample

end Paper1Revision95B
