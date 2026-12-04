import Mathlib.Tactic

/-!
# Paper 1, revision 76: temporal aggregation (Technical Appendix, Proposition `prop:aggregation`)

Technical Appendix, Section `app:aggregation`. The minute economy is the closed loop of the main text read with a
period of one minute: persistence `a`, impact `κ`, class activity weights `q i`, memory rates `r i`. Its loop gain at
a real `z` above every memory rate is `a / z + κ ∑ i, q i (1 - r i) / (z - r i)`, the budget is `a + κ ∑ i, q i`,
and the persistence `ρ` of the economy is the root of "loop gain = 1" above the memory rates.

* `memory_term_lower`, `memory_term_upper`: for `0 ≤ r < z ≤ 1`, `1 / z ≤ (1 - r) / (z - r)`; and for `r ≤ R < z ≤ 1`,
  `(1 - r) / (z - r) ≤ (1 - R) / (z - R)`.
* `loopGain_lower`, `loopGain_upper`: the loop gain lies between `budget / z` and `budget (1 - R) / (z - R)`, where
  `R` bounds the memory rates.
* `root_bracket`: a root `ρ` of "loop gain = 1" with `R < ρ ≤ 1` satisfies
  `budget ≤ ρ ≤ 1 - (1 - budget) (1 - R)`.
* `one_class_root`: with one class and `a = 0`, the upper end is the root.
* `impulse_le_pow`: the impulse response of the autoregression `x_t = ∑ j, c j x_{t-1-j} + u_t` with nonnegative
  coefficients is nonnegative and at most `ρ ^ m`, whenever `∑ j < m, c j / ρ ^ (j + 1) ≤ 1` for every `m`.
* `geom_partial_le`, `tail_energy_le`: every partial sum of the squared impulse response from lag `n` on is at most
  `ρ ^ (2 n) / (1 - ρ ^ 2)`.
* `corr_sq_le_share`: the Cauchy-Schwarz step. If the covariance of the close with a variable `Z` is the covariance
  of its predictable part `P` with `Z`, then the squared correlation is at most `Var P / Var X`.

On paper only: that `ρ` is the spectral radius of the economy, that the loop-gain condition holds at `ρ` for the
model's coefficients, the split of the close into the day's shocks and a predictable part, the equality case of the
bound, and every number of the section.
-/

namespace Paper1Revision76

open Finset

theorem memory_term_lower (r z : ℝ) (hr : 0 ≤ r) (hrz : r < z) (hz1 : z ≤ 1) :
    1 / z ≤ (1 - r) / (z - r) := by
  have hz : 0 < z := lt_of_le_of_lt hr hrz
  have hzr : 0 < z - r := by linarith
  rw [div_le_div_iff₀ hz hzr]
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hz1)]

theorem memory_term_upper (r R z : ℝ) (hrR : r ≤ R) (hRz : R < z) (hz1 : z ≤ 1) :
    (1 - r) / (z - r) ≤ (1 - R) / (z - R) := by
  have h1 : 0 < z - r := by linarith
  have h2 : 0 < z - R := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg (sub_nonneg.mpr hrR) (sub_nonneg.mpr hz1)]

/-- The loop gain of the minute economy at a real `z` above the memory rates. -/
noncomputable def loopGain {K : ℕ} (a κ : ℝ) (q r : Fin K → ℝ) (z : ℝ) : ℝ :=
  a / z + κ * ∑ i, q i * ((1 - r i) / (z - r i))

theorem loopGain_lower {K : ℕ} (a κ : ℝ) (q r : Fin K → ℝ) (z : ℝ) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 ≤ r i) (hrz : ∀ i, r i < z) (hz1 : z ≤ 1) :
    (a + κ * ∑ i, q i) / z ≤ loopGain a κ q r z := by
  unfold loopGain
  have h : (∑ i, q i) / z ≤ ∑ i, q i * ((1 - r i) / (z - r i)) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    have hi := memory_term_lower (r i) z (hr i) (hrz i) hz1
    calc q i / z = q i * (1 / z) := by ring
      _ ≤ q i * ((1 - r i) / (z - r i)) := mul_le_mul_of_nonneg_left hi (hq i)
  have h2 : κ * ((∑ i, q i) / z) ≤ κ * ∑ i, q i * ((1 - r i) / (z - r i)) :=
    mul_le_mul_of_nonneg_left h hκ
  have h3 : (a + κ * ∑ i, q i) / z = a / z + κ * ((∑ i, q i) / z) := by ring
  rw [h3]
  linarith

theorem loopGain_upper {K : ℕ} (a κ R : ℝ) (q r : Fin K → ℝ) (z : ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hR0 : 0 ≤ R) (hrR : ∀ i, r i ≤ R) (hRz : R < z) (hz1 : z ≤ 1) :
    loopGain a κ q r z ≤ (a + κ * ∑ i, q i) * ((1 - R) / (z - R)) := by
  unfold loopGain
  have h0 : a / z ≤ a * ((1 - R) / (z - R)) := by
    have hi := memory_term_lower R z hR0 hRz hz1
    calc a / z = a * (1 / z) := by ring
      _ ≤ a * ((1 - R) / (z - R)) := mul_le_mul_of_nonneg_left hi ha
  have h : ∑ i, q i * ((1 - r i) / (z - r i)) ≤ (∑ i, q i) * ((1 - R) / (z - R)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (memory_term_upper (r i) R z (hrR i) hRz hz1) (hq i)
  have h2 := mul_le_mul_of_nonneg_left h hκ
  have h3 : (a + κ * ∑ i, q i) * ((1 - R) / (z - R))
      = a * ((1 - R) / (z - R)) + κ * ((∑ i, q i) * ((1 - R) / (z - R))) := by ring
  rw [h3]
  linarith

theorem root_bracket {K : ℕ} (a κ R ρ : ℝ) (q r : Fin K → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 ≤ r i) (hR0 : 0 ≤ R) (hrR : ∀ i, r i ≤ R) (hRρ : R < ρ) (hρ1 : ρ ≤ 1)
    (hroot : loopGain a κ q r ρ = 1) :
    a + κ * ∑ i, q i ≤ ρ ∧ ρ ≤ 1 - (1 - (a + κ * ∑ i, q i)) * (1 - R) := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt hR0 hRρ
  have hlow := loopGain_lower a κ q r ρ hκ hq hr (fun i => lt_of_le_of_lt (hrR i) hRρ) hρ1
  have hup := loopGain_upper a κ R q r ρ ha hκ hq hR0 hrR hRρ hρ1
  rw [hroot] at hlow hup
  constructor
  · rwa [div_le_one hρ0] at hlow
  · have hd : 0 < ρ - R := by linarith
    have h1 : 1 ≤ (a + κ * ∑ i, q i) * (1 - R) / (ρ - R) := by
      rwa [mul_div_assoc]
    rw [le_div_iff₀ hd] at h1
    linarith

theorem one_class_root (s r : ℝ) (hr : r < 1) (hs : 0 < s) :
    s * ((1 - r) / ((1 - (1 - s) * (1 - r)) - r)) = 1 := by
  have h : (1 - (1 - s) * (1 - r)) - r = s * (1 - r) := by ring
  rw [h]
  have h1 : (1 : ℝ) - r ≠ 0 := by linarith
  have h2 : s ≠ 0 := ne_of_gt hs
  field_simp

theorem impulse_le_pow (ψ c : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hc : ∀ j, 0 ≤ c j) (h0 : ψ 0 = 1)
    (hrec : ∀ m, ψ (m + 1) = ∑ j ∈ range (m + 1), c j * ψ (m - j))
    (hg : ∀ m, ∑ j ∈ range m, c j / ρ ^ (j + 1) ≤ 1) :
    ∀ m, 0 ≤ ψ m ∧ ψ m ≤ ρ ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp [h0]
    | succ k =>
      rw [hrec k]
      constructor
      · apply Finset.sum_nonneg
        intro j _
        have hjk : k - j < k + 1 := by omega
        exact mul_nonneg (hc j) (ih (k - j) hjk).1
      · have hterm : ∀ j ∈ range (k + 1), c j * ψ (k - j) ≤ ρ ^ (k + 1) * (c j / ρ ^ (j + 1)) := by
          intro j hj
          have hjle : j ≤ k := by
            have := Finset.mem_range.mp hj
            omega
          have hjk : k - j < k + 1 := by omega
          have hψ := (ih (k - j) hjk).2
          have hpow : ρ ^ (k + 1) = ρ ^ (k - j) * ρ ^ (j + 1) := by
            rw [← pow_add]
            congr 1
            omega
          have hpos : ρ ^ (j + 1) ≠ 0 := ne_of_gt (pow_pos hρ _)
          calc c j * ψ (k - j) ≤ c j * ρ ^ (k - j) := mul_le_mul_of_nonneg_left hψ (hc j)
            _ = ρ ^ (k + 1) * (c j / ρ ^ (j + 1)) := by
              rw [hpow]
              field_simp
        calc ∑ j ∈ range (k + 1), c j * ψ (k - j)
            ≤ ∑ j ∈ range (k + 1), ρ ^ (k + 1) * (c j / ρ ^ (j + 1)) := Finset.sum_le_sum hterm
          _ = ρ ^ (k + 1) * ∑ j ∈ range (k + 1), c j / ρ ^ (j + 1) := by rw [Finset.mul_sum]
          _ ≤ ρ ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left (hg (k + 1)) (le_of_lt (pow_pos hρ _))
          _ = ρ ^ (k + 1) := mul_one _

theorem geom_partial_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    ∑ m ∈ range N, x ^ m ≤ 1 / (1 - x) := by
  have h : ∀ M : ℕ, (∑ m ∈ range M, x ^ m) * (1 - x) = 1 - x ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  have hpos : 0 < 1 - x := by linarith
  rw [le_div_iff₀ hpos, h N]
  have hN : 0 ≤ x ^ N := pow_nonneg hx0 N
  linarith

theorem tail_energy_le (ψ : ℕ → ℝ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hψ : ∀ m, 0 ≤ ψ m ∧ ψ m ≤ ρ ^ m) (n N : ℕ) :
    ∑ m ∈ range N, ψ (n + m) ^ 2 ≤ ρ ^ (2 * n) / (1 - ρ ^ 2) := by
  have hx0 : 0 ≤ ρ ^ 2 := by positivity
  have hx1 : ρ ^ 2 < 1 := by nlinarith
  have hterm : ∀ m ∈ range N, ψ (n + m) ^ 2 ≤ ρ ^ (2 * n) * (ρ ^ 2) ^ m := by
    intro m _
    have h := hψ (n + m)
    calc ψ (n + m) ^ 2 ≤ (ρ ^ (n + m)) ^ 2 := pow_le_pow_left₀ h.1 h.2 2
      _ = ρ ^ (2 * n) * (ρ ^ 2) ^ m := by ring
  calc ∑ m ∈ range N, ψ (n + m) ^ 2 ≤ ∑ m ∈ range N, ρ ^ (2 * n) * (ρ ^ 2) ^ m := Finset.sum_le_sum hterm
    _ = ρ ^ (2 * n) * ∑ m ∈ range N, (ρ ^ 2) ^ m := by rw [Finset.mul_sum]
    _ ≤ ρ ^ (2 * n) * (1 / (1 - ρ ^ 2)) :=
        mul_le_mul_of_nonneg_left (geom_partial_le _ hx0 hx1 N) (by positivity)
    _ = ρ ^ (2 * n) / (1 - ρ ^ 2) := by ring

theorem corr_sq_le_share (cov varP varX varZ : ℝ) (hX : 0 < varX) (hZ : 0 < varZ)
    (hcs : cov ^ 2 ≤ varP * varZ) : cov ^ 2 / (varX * varZ) ≤ varP / varX := by
  rw [div_le_div_iff₀ (mul_pos hX hZ) hX]
  nlinarith [mul_le_mul_of_nonneg_right hcs (le_of_lt hX)]

end Paper1Revision76
