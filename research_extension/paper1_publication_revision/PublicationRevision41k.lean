import PublicationRevision41i

/-!
# Paper 1: the one-line rates of Theorems 7.1(ii) (upper bound), 7.5(ii) (one passive record per regime) and 7.5(iv)

Files 41f and 41i proved these parts in finite-sample form, with the fit depth `L`, the truncation `N` and the
record lengths free. Here the free parameters are chosen and the bounds reduced to the paper's one-line rates.

* `log_depth_exists`: for `0 ≤ x < 1`, a depth `L ≤ A(1 + log(1/δ))` makes `c₀ L x^L ≤ δ`.
* `thm_7_1_ii_upper_log` — **Theorem 7.1(ii), "a record of that length up to a logarithm suffices"**: on a compact
  class, for every accuracy `ε` there are `A, B` (free of `Δ`, the record and the economy) such that for every
  `Δ ∈ (0, 1]` a depth `L ≤ A(1 + log(1/Δ))` and any record length `n ≥ L + B L Δ^{-(4K−2)}` recover every node and
  merged weight within `ε`, except with probability `2β`.
* `pilot_passive_effect_rate` — **Theorem 7.5(ii) with one passive record per regime, with a rate**: records of
  length `n₀, n₁ ≥ L + B L² ε^{-2}`, `L ≤ A(1 + log(1/ε))`, estimate the budget effect within `ε` except with
  probability `4β`; that is `n = O(ε^{-2} β^{-1} log²(1/ε))`, as in Theorem 7.1(i).
* `thm_7_5_iv_power_rate` — **Theorem 7.5(iv), the rate as a power of `n`**: with truncation `N = l − j` the removed
  groups' effective moment `j` is estimated within `C' (log n)^{3/2} n^{-γ/2}`, `γ = log(f/b)/log(1/b)`, except with
  probability `2β`, for all large `n`, uniformly over the populations of the class.
-/

open MeasureTheory ProbabilityTheory Finset Set Filter Topology
open scoped NNReal ENNReal

namespace Paper1Revision41

theorem self_mul_pow_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (L : ℕ) : (L : ℝ) * y ^ L ≤ 1 / (1 - y) := by
  have h1 : (L : ℝ) * y ^ L = ∑ _k ∈ range L, y ^ L := by simp
  have h2 : ∑ _k ∈ range L, y ^ L ≤ ∑ k ∈ range L, y ^ k :=
    sum_le_sum fun k hk => pow_le_pow_of_le_one hy0 hy1.le (mem_range.1 hk).le
  have h3 : ∑ k ∈ range L, y ^ k ≤ 1 / (1 - y) := by
    rw [geom_sum_eq hy1.ne L]
    have h1y : 0 < 1 - y := by linarith
    rw [show (y ^ L - 1) / (y - 1) = (1 - y ^ L) / (1 - y) by
      rw [← neg_sub, ← neg_sub (1 : ℝ) y, neg_div_neg_eq]]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hy0 L]) h1y.le
  rw [h1]; exact h2.trans h3

/-- **Logarithmic depth.** For `0 ≤ x < 1` and `c₀ ≥ 0` there is `A` such that for every `δ ∈ (0, 1]` some depth
`L ≥ max L₀ 1` with `L ≤ A (1 + log(1/δ))` has `c₀ L x^L ≤ δ`. -/
theorem log_depth_exists (c0 x : ℝ) (L0 : ℕ) (hc0 : 0 ≤ c0) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ A > 0, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ L : ℕ, L0 ≤ L ∧ 1 ≤ L ∧ (L : ℝ) ≤ A * (1 + Real.log (1 / δ)) ∧ c0 * L * x ^ L ≤ δ := by
  set q : ℝ := (1 + x) / 2 with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  set y : ℝ := x / q with hy
  have hy0 : 0 ≤ y := div_nonneg hx0 hq0.le
  have hy1 : y < 1 := by rw [hy, div_lt_one hq0, hq]; linarith
  have hxy : x = y * q := by rw [hy]; field_simp
  set M : ℝ := (c0 + 1) / (1 - y) with hM
  have hM1 : 1 ≤ M := by
    rw [hM, le_div_iff₀ (by linarith)]; nlinarith
  have hM0 : 0 < M := by linarith
  set ℓ : ℝ := Real.log (1 / q) with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hq0, hq1⟩)
  have hlogq : Real.log q = -ℓ := by rw [hℓ, one_div, Real.log_inv, neg_neg]
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  refine ⟨L0 + 2 + Real.log M / ℓ + 1 / ℓ, by positivity, ?_⟩
  intro δ hδ hδ1
  have hlδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.2 ⟨hδ, hδ1⟩)
  have hlMδ : Real.log (M / δ) = Real.log M + Real.log (1 / δ) := by
    rw [div_eq_mul_one_div, Real.log_mul hM0.ne' (by positivity)]
  set a : ℝ := Real.log (M / δ) / ℓ with ha
  have ha0 : 0 ≤ a := by rw [ha, hlMδ]; positivity
  set L1 : ℕ := ⌈a⌉₊
  refine ⟨L0 + 1 + L1, by omega, by omega, ?_, ?_⟩
  · have hc := Nat.ceil_lt_add_one ha0
    have : ((L0 + 1 + L1 : ℕ) : ℝ) = L0 + 1 + (L1 : ℝ) := by push_cast; ring
    rw [this]
    have e : a = Real.log M / ℓ + Real.log (1 / δ) / ℓ := by rw [ha, hlMδ, add_div]
    have hA1 : Real.log (1 / δ) / ℓ ≤ (L0 + 2 + Real.log M / ℓ + 1 / ℓ) * Real.log (1 / δ) := by
      have : (0 : ℝ) ≤ (L0 + 2 + Real.log M / ℓ) * Real.log (1 / δ) := by positivity
      rw [div_eq_mul_one_div, mul_comm]; nlinarith
    have hpos : (0 : ℝ) ≤ Real.log M / ℓ := by positivity
    have hℓi : (0 : ℝ) ≤ 1 / ℓ := by positivity
    have key : ((L0 : ℝ) + 2 + Real.log M / ℓ + 1 / ℓ) * (1 + Real.log (1 / δ)) =
        ((L0 : ℝ) + 2 + Real.log M / ℓ + 1 / ℓ) + ((L0 : ℝ) + 2 + Real.log M / ℓ + 1 / ℓ) * Real.log (1 / δ) := by
      ring
    rw [key]; linarith
  · -- `c0 L x^L ≤ M q^L ≤ M q^{L1} ≤ δ`
    have hb := self_mul_pow_le hy0 hy1 (L0 + 1 + L1)
    have hstep1 : c0 * ((L0 + 1 + L1 : ℕ) : ℝ) * x ^ (L0 + 1 + L1) ≤ M * q ^ (L0 + 1 + L1) := by
      rw [hxy, mul_pow]
      have hqL : 0 ≤ q ^ (L0 + 1 + L1) := by positivity
      have : c0 * (((L0 + 1 + L1 : ℕ) : ℝ) * y ^ (L0 + 1 + L1)) ≤ (c0 + 1) * (1 / (1 - y)) := by
        have h0 : 0 ≤ ((L0 + 1 + L1 : ℕ) : ℝ) * y ^ (L0 + 1 + L1) := by positivity
        have h1 : 0 ≤ 1 / (1 - y) := by rw [one_div]; exact inv_nonneg.2 (by linarith)
        nlinarith
      have hM' : (c0 + 1) * (1 / (1 - y)) = M := by rw [hM]; ring
      calc c0 * ((L0 + 1 + L1 : ℕ) : ℝ) * (y ^ (L0 + 1 + L1) * q ^ (L0 + 1 + L1))
          = c0 * (((L0 + 1 + L1 : ℕ) : ℝ) * y ^ (L0 + 1 + L1)) * q ^ (L0 + 1 + L1) := by ring
        _ ≤ M * q ^ (L0 + 1 + L1) := by rw [← hM']; exact mul_le_mul_of_nonneg_right this hqL
    have hstep2 : q ^ (L0 + 1 + L1) ≤ q ^ L1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have hstep3 : q ^ L1 ≤ δ / M := by
      have hcl : a ≤ (L1 : ℝ) := Nat.le_ceil a
      rw [← Real.exp_log (pow_pos hq0 L1), ← Real.exp_log (div_pos hδ hM0), Real.log_pow, hlogq,
        Real.exp_le_exp]
      have : Real.log (δ / M) = -Real.log (M / δ) := by
        rw [← Real.log_inv, inv_div]
      rw [this]
      have : Real.log (M / δ) = a * ℓ := by rw [ha]; field_simp
      rw [this]; nlinarith
    calc c0 * ((L0 + 1 + L1 : ℕ) : ℝ) * x ^ (L0 + 1 + L1) ≤ M * q ^ (L0 + 1 + L1) := hstep1
      _ ≤ M * (δ / M) := mul_le_mul_of_nonneg_left (hstep2.trans hstep3) hM0.le
      _ = δ := by field_simp


theorem pronyRecovers_mono {K : ℕ} {rc Δ : ℝ} {khat : ℕ → ℝ} {s ω : Fin K → ℝ} {e e' : ℝ}
    (h : PronyRecovers K rc Δ khat s ω e) (he : e ≤ e') : PronyRecovers K rc Δ khat s ω e' :=
  ⟨h.1, fun x h1 h2 h3 i => ⟨(h.2 x h1 h2 h3 i).1.trans he, (h.2 x h1 h2 h3 i).2.trans he⟩⟩

theorem div_sqrt_le {k T β Y : ℝ} (hk : 0 ≤ k) (hβ : 0 < β) (hY : 0 < Y) (hT0 : 0 < T)
    (hT : k ^ 2 / (Y ^ 2 * β) ≤ T) : k / Real.sqrt (T * β) ≤ Y := by
  have hs : 0 < Real.sqrt (T * β) := Real.sqrt_pos.2 (mul_pos hT0 hβ)
  rw [div_le_iff₀ hs]
  have h1 : k ^ 2 ≤ Y ^ 2 * (T * β) := by
    rw [div_le_iff₀ (by positivity)] at hT; nlinarith
  have h2 : Real.sqrt (k ^ 2) ≤ Real.sqrt (Y ^ 2 * (T * β)) := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq hk, Real.sqrt_mul (sq_nonneg Y), Real.sqrt_sq hY.le] at h2

/-- **Theorem 7.1(ii), upper bound, as a rate.** -/
theorem thm_7_1_ii_upper_log {K : ℕ} (hK : 1 ≤ K) (C : PronyClass K) (κ m rbar Wbar β ε : ℝ)
    (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar) (hβ : 0 < β) (hε : 0 < ε) :
    ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, 2 * K ≤ L ∧ (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) ∧
      ∀ n : ℕ, (L : ℝ) + B * L / Δ ^ (4 * K - 2) ≤ n →
      ∀ rc : ℝ, |rc| < 1 → Δ ≤ 1 - |rc| →
      ∀ sn ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Set.Icc C.ωmin C.ωmax) →
      ∀ (a σ : ℝ), 0 ≤ a → 0 < σ →
        (∀ i, rc + Δ * sn i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar →
        a + κ * ∑ i, ω i / (1 - (rc + Δ * sn i)) ≤ 1 - m →
      ∀ (ψ : ℕ → ℝ), ψ 0 = 1 →
        (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR univ ω (fun i => rc + Δ * sn i) a κ k * ψ (j - k)) →
      (recordLaw n ψ σ).real {y | ¬ PronyRecovers K rc Δ (passiveTapSeq n L hL a κ y) sn ω ε} ≤ 2 * β := by
  obtain ⟨c₁, hc₁, Lc, hLc, hrec⟩ := passive_prony_recovery C
  set P : ℝ := 2 ^ (2 * K) with hPdef
  have hP : 0 < P := by positivity
  set e1 : ℝ := min (ε / Lc) c₁ with he1def
  have he1 : 0 < e1 := lt_min (div_pos hε hLc) hc₁
  set e2 : ℝ := min 1 (e1 / (2 * P)) with he2def
  have he2 : 0 < e2 := lt_min one_pos (by positivity)
  have he21 : e2 ≤ 1 := min_le_left _ _
  have he2' : e2 ≤ e1 / (2 * P) := min_le_right _ _
  have h1r : 0 < 1 - rbar := by linarith
  set c0 : ℝ := 8 * Wbar / ((1 - rbar) * m ^ 2) with hc0def
  have hc0 : 0 ≤ c0 := div_nonneg (by linarith) (by positivity)
  obtain ⟨A0, hA0, hdepth⟩ := log_depth_exists c0 rbar (2 * K) hc0 hr0 hr1
  have hle2 : 0 ≤ Real.log (1 / e2) :=
    Real.log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.2 ⟨he2, he21⟩)
  set A : ℝ := A0 * (1 + Real.log (1 / e2) + ((2 * K - 1 : ℕ) : ℝ)) with hAdef
  have hA : 0 < A := by positivity
  set B1 : ℝ := 2048 * P ^ 2 / (κ ^ 2 * m ^ 4 * e1 ^ 2 * β) with hB1def
  set B : ℝ := B1 + 128 * A / (m ^ 4 * β) with hBdef
  have hB1 : 0 < B1 := by positivity
  have hB : 0 < B := by positivity
  refine ⟨A, hA, B, hB, ?_⟩
  intro Δ hΔ hΔ1
  set D : ℝ := Δ ^ (2 * K - 1) with hDdef
  have hD : 0 < D := by positivity
  have hD1 : D ≤ 1 := pow_le_one₀ hΔ.le hΔ1
  have hpow : Δ ^ (4 * K - 2) = D ^ 2 := by rw [hDdef, ← pow_mul]; congr 1; omega
  have hδ : 0 < e2 * D := mul_pos he2 hD
  have hδ1 : e2 * D ≤ 1 := by
    calc e2 * D ≤ 1 * 1 := mul_le_mul he21 hD1 hD.le zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨L, hL0, hL1, hLA, htail⟩ := hdepth (e2 * D) hδ hδ1
  have hlΔ : 0 ≤ Real.log (1 / Δ) :=
    Real.log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.2 ⟨hΔ, hΔ1⟩)
  have hLA' : (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) := by
    have hlog : Real.log (1 / (e2 * D)) = Real.log (1 / e2) + ((2 * K - 1 : ℕ) : ℝ) * Real.log (1 / Δ) := by
      rw [one_div, mul_inv, Real.log_mul (inv_ne_zero he2.ne') (inv_ne_zero hD.ne'), hDdef, ← inv_pow,
        Real.log_pow, one_div, one_div]
    rw [hlog] at hLA
    have hk0 : (0 : ℝ) ≤ ((2 * K - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have : A0 * (1 + (Real.log (1 / e2) + ((2 * K - 1 : ℕ) : ℝ) * Real.log (1 / Δ))) ≤
        A * (1 + Real.log (1 / Δ)) := by
      rw [hAdef]
      have h3 : 0 ≤ A0 * ((1 + Real.log (1 / e2)) * Real.log (1 / Δ)) := by positivity
      nlinarith
    linarith
  refine ⟨L, by omega, hL0, hLA', ?_⟩
  intro n hn rc hrc hΔrc sn hsn ω hω a σ ha hσ hr hWω hS ψ hψ0 hrecψ
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hBL : 0 < B * L / Δ ^ (4 * K - 2) := by positivity
  have hLn : L < n := by
    have : (L : ℝ) < n := by linarith
    exact_mod_cast this
  set T : ℝ := ((n - L : ℕ) : ℝ) with hTdef
  have hTeq : T = (n : ℝ) - L := by rw [hTdef, Nat.cast_sub hLn.le]
  have hTB : B * L / Δ ^ (4 * K - 2) ≤ T := by rw [hTeq]; linarith
  have hT0 : 0 < T := lt_of_lt_of_le hBL hTB
  -- `L ≤ A/Δ ≤ A/Δ^{4K-2}`
  have hLΔ : (L : ℝ) ≤ A / Δ ^ (4 * K - 2) := by
    have hlog1 : Real.log (1 / Δ) ≤ 1 / Δ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hpw : Δ ^ (4 * K - 2) ≤ Δ := pow_le_of_le_one hΔ.le hΔ1 (by omega)
    have h1 : A * (1 + Real.log (1 / Δ)) ≤ A / Δ := by
      rw [show A / Δ = A * (1 / Δ) by ring]; exact mul_le_mul_of_nonneg_left (by linarith) hA.le
    have h2 : A / Δ ≤ A / Δ ^ (4 * K - 2) := div_le_div_of_nonneg_left hA.le (by positivity) hpw
    linarith
  have hT128 : 128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ T := by
    have h1 : 128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ 128 * A / (m ^ 4 * β) * L / Δ ^ (4 * K - 2) := by
      rw [show 128 * A / (m ^ 4 * β) * L / Δ ^ (4 * K - 2) = 128 * L * (A / Δ ^ (4 * K - 2)) / (m ^ 4 * β) by
        ring]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hLΔ (by positivity)
    have h2 : 128 * A / (m ^ 4 * β) * L / Δ ^ (4 * K - 2) ≤ B * L / Δ ^ (4 * K - 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by rw [hBdef]; linarith) hLpos.le
    linarith
  -- the smallness / accuracy condition
  set η : ℝ := 8 * Real.sqrt L / κ * (2 * Real.sqrt 2 / (m ^ 2 * Real.sqrt (T * β)) +
      κ * Wbar * rbar ^ L / (1 - rbar) / m ^ 2) with hηdef
  have hsL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
  have hsLL : Real.sqrt L ≤ L := by
    have h1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.2 (by exact_mod_cast hL1)
    calc Real.sqrt L = Real.sqrt L * 1 := (mul_one _).symm
      _ ≤ Real.sqrt L * Real.sqrt L := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = L := hsL
  have hnoise : 8 * Real.sqrt L / κ * (2 * Real.sqrt 2 / (m ^ 2 * Real.sqrt (T * β))) ≤ e1 * D / (2 * P) := by
    have e : 8 * Real.sqrt L / κ * (2 * Real.sqrt 2 / (m ^ 2 * Real.sqrt (T * β))) =
        (16 * Real.sqrt 2 * Real.sqrt L / (κ * m ^ 2)) / Real.sqrt (T * β) := by
      field_simp; ring
    rw [e]
    refine div_sqrt_le (by positivity) hβ (by positivity) hT0 ?_
    have hk2 : (16 * Real.sqrt 2 * Real.sqrt L / (κ * m ^ 2)) ^ 2 = 512 * L / (κ ^ 2 * m ^ 4) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hLpos.le]; ring
    rw [hk2]
    have : 512 * L / (κ ^ 2 * m ^ 4) / ((e1 * D / (2 * P)) ^ 2 * β) = B1 * L / Δ ^ (4 * K - 2) := by
      rw [hpow, hB1def]; field_simp; ring
    rw [this]
    refine le_trans ?_ hTB
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by rw [hBdef]; linarith [show 0 ≤ 128 * A / (m ^ 4 * β) by positivity])
      hLpos.le
  have htail' : 8 * Real.sqrt L / κ * (κ * Wbar * rbar ^ L / (1 - rbar) / m ^ 2) ≤ e1 * D / (2 * P) := by
    have e : 8 * Real.sqrt L / κ * (κ * Wbar * rbar ^ L / (1 - rbar) / m ^ 2) =
        c0 * Real.sqrt L * rbar ^ L := by
      rw [hc0def]; field_simp
    rw [e]
    have h1 : c0 * Real.sqrt L * rbar ^ L ≤ c0 * L * rbar ^ L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsLL hc0) (pow_nonneg hr0 _)
    have h2 : e2 * D ≤ e1 * D / (2 * P) := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right he2' hD.le
    linarith
  have hsmall : P * η * D⁻¹ ≤ e1 := by
    have hη : η ≤ e1 * D / P := by
      rw [hηdef, mul_add]
      have : e1 * D / (2 * P) + e1 * D / (2 * P) = e1 * D / P := by field_simp; ring
      linarith
    calc P * η * D⁻¹ ≤ P * (e1 * D / P) * D⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hD.le)
          exact mul_le_mul_of_nonneg_left hη hP.le
      _ = e1 := by field_simp
  have h := hrec rc Δ hrc hΔ hΔrc sn hsn ω hω a κ m rbar Wbar σ β n L (by omega) ha hκ hm hr0 hr1 hσ hβ hr hWω hS
    (by omega) hLn hT128 ψ hψ0 hrecψ
  simp only at h
  have h' := h (hsmall.trans (min_le_right _ _))
  refine (measureReal_mono ?_).trans h'
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy ⊢
  intro hp
  apply hy
  refine pronyRecovers_mono hp ?_
  calc Lc * (P * η * D⁻¹) ≤ Lc * e1 := mul_le_mul_of_nonneg_left hsmall hLc.le
    _ ≤ Lc * (ε / Lc) := mul_le_mul_of_nonneg_left (min_le_left _ _) hLc.le
    _ = ε := by field_simp

/-- The budget radius of Theorem 6.2 is at most `ε` once the tail and the record length are controlled. -/
theorem passiveRadius_le (κ m rbar Wbar β ε : ℝ) (L : ℕ) (T : ℝ) (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar)
    (hr1 : rbar < 1) (hW : 0 ≤ Wbar) (hβ : 0 < β) (hε : 0 < ε) (hL1 : 1 ≤ L) (hT0 : 0 < T)
    (htail : (8 / m ^ 2 + 1) * (κ * Wbar / (1 - rbar)) * L * rbar ^ L ≤ ε / 2)
    (hT : 2048 * (L : ℝ) ^ 2 / (m ^ 4 * β * ε ^ 2) ≤ T) :
    passiveRadius κ m rbar Wbar β L T ≤ ε := by
  have h1r : 0 < 1 - rbar := by linarith
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hsL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
  set ρ : ℝ := κ * Wbar * rbar ^ L / (1 - rbar) with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact div_nonneg (by positivity) h1r.le
  have hform : passiveRadius κ m rbar Wbar β L T =
      (16 * Real.sqrt 2 * L / m ^ 2) / Real.sqrt (T * β) + (8 * L / m ^ 2 * ρ + ρ) := by
    unfold passiveRadius
    rw [← hρ]
    have hs : 0 < Real.sqrt (T * β) := Real.sqrt_pos.2 (mul_pos hT0 hβ)
    have e1 : κ * Real.sqrt L * (8 * Real.sqrt L / κ * (2 * Real.sqrt 2 / (m ^ 2 * Real.sqrt (T * β)) +
        ρ / m ^ 2)) = 8 * (Real.sqrt L * Real.sqrt L) * (2 * Real.sqrt 2 / (m ^ 2 * Real.sqrt (T * β)) +
        ρ / m ^ 2) := by field_simp
    rw [e1, hsL]
    field_simp
    ring
  rw [hform]
  have hnoise : (16 * Real.sqrt 2 * L / m ^ 2) / Real.sqrt (T * β) ≤ ε / 2 := by
    refine div_sqrt_le (by positivity) hβ (by positivity) hT0 ?_
    have : (16 * Real.sqrt 2 * L / m ^ 2) ^ 2 / ((ε / 2) ^ 2 * β) = 2048 * (L : ℝ) ^ 2 / (m ^ 4 * β * ε ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; field_simp; ring
    rw [this]; exact hT
  have htl : 8 * L / m ^ 2 * ρ + ρ ≤ ε / 2 := by
    have e : (8 / m ^ 2 + 1) * (κ * Wbar / (1 - rbar)) * L * rbar ^ L = (8 / m ^ 2 + 1) * L * ρ := by
      rw [hρ]; ring
    rw [e] at htail
    have : 8 * L / m ^ 2 * ρ + ρ ≤ (8 / m ^ 2 + 1) * L * ρ := by
      have : ρ ≤ L * ρ := le_mul_of_one_le_left hρ0 hL1'
      have e2 : (8 / m ^ 2 + 1) * L * ρ = 8 * L / m ^ 2 * ρ + L * ρ := by ring
      linarith
    linarith
  linarith

/-- **Theorem 7.5(ii) with one passive record in each regime, with the rate.** -/
theorem pilot_passive_effect_rate (κ m rbar Wbar β : ℝ) (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar)
    (hr1 : rbar < 1) (hW : 0 ≤ Wbar) (hβ : 0 < β) :
    ∃ A > 0, ∃ B > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, (L : ℝ) ≤ A * (1 + Real.log (1 / ε)) ∧
      ∀ n₀ n₁ : ℕ, (L : ℝ) + B * L ^ 2 / ε ^ 2 ≤ n₀ → (L : ℝ) + B * L ^ 2 / ε ^ 2 ≤ n₁ →
      ∀ {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ) (a σ₀ σ₁ : ℝ),
        0 ≤ a → 0 < σ₀ → 0 < σ₁ →
        (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 rbar) → ∑ i ∈ s, w i ≤ Wbar →
        a + κ * ∑ i ∈ s, w i / (1 - r i) ≤ 1 - m →
      ∀ (ψ₀ ψ₁ : ℕ → ℝ), ψ₀ 0 = 1 → ψ₁ 0 = 1 →
        (∀ j, ψ₀ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR s w r a κ k * ψ₀ (j - k)) →
        (∀ j, ψ₁ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR (s.filter fun i => ¬ p i) w r a κ k * ψ₁ (j - k)) →
      ∀ (P : Measure (EuclideanSpace ℝ (Fin n₀) × EuclideanSpace ℝ (Fin n₁))) [IsProbabilityMeasure P],
        P.map Prod.fst = recordLaw n₀ ψ₀ σ₀ → P.map Prod.snd = recordLaw n₁ ψ₁ σ₁ →
        P.real {y | ε < |(passiveBudgetFit n₀ L hL a y.1 - passiveBudgetFit n₁ L hL a y.2) -
          budgetEffect s p w r κ|} ≤ 4 * β := by
  have h1r : 0 < 1 - rbar := by linarith
  set c0 : ℝ := 4 * ((8 / m ^ 2 + 1) * (κ * Wbar / (1 - rbar))) with hc0def
  have hc0 : 0 ≤ c0 := by
    rw [hc0def]; exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (div_nonneg (by positivity) h1r.le))
  obtain ⟨A0, hA0, hdepth⟩ := log_depth_exists c0 rbar 1 hc0 hr0 hr1
  set A : ℝ := A0 * (1 + Real.log 4) with hAdef
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hA : 0 < A := by positivity
  set B : ℝ := 8192 / (m ^ 4 * β) with hBdef
  have hB : 0 < B := by positivity
  refine ⟨A, hA, B, hB, ?_⟩
  intro ε hε hε1
  obtain ⟨L, hL0, hL1, hLA, htail⟩ := hdepth (ε / 4) (by positivity) (by linarith)
  have hlε : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.2 ⟨hε, hε1⟩)
  have hLA' : (L : ℝ) ≤ A * (1 + Real.log (1 / ε)) := by
    have hlog : Real.log (1 / (ε / 4)) = Real.log 4 + Real.log (1 / ε) := by
      rw [one_div_div, div_eq_mul_one_div, Real.log_mul (by norm_num) (by positivity)]
    rw [hlog] at hLA
    have : A0 * (1 + (Real.log 4 + Real.log (1 / ε))) ≤ A * (1 + Real.log (1 / ε)) := by
      rw [hAdef]
      have : 0 ≤ A0 * (Real.log 4 * Real.log (1 / ε)) := by positivity
      nlinarith
    linarith
  refine ⟨L, by omega, hLA', ?_⟩
  intro n₀ n₁ hn₀ hn₁ ι s p _ w r a σ₀ σ₁ ha hσ₀ hσ₁ hw hr hWs hS ψ₀ ψ₁ hψ₀ hψ₁ hrec₀ hrec₁ P _ hP₀ hP₁
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hBL : 0 < B * L ^ 2 / ε ^ 2 := by positivity
  have key : ∀ n : ℕ, (L : ℝ) + B * L ^ 2 / ε ^ 2 ≤ n →
      L < n ∧ 128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ ((n - L : ℕ) : ℝ) ∧
      passiveRadius κ m rbar Wbar β L ((n - L : ℕ) : ℝ) ≤ ε / 2 := by
    intro n hn
    have hLn : L < n := by
      have : (L : ℝ) < n := by linarith
      exact_mod_cast this
    have hTeq : ((n - L : ℕ) : ℝ) = (n : ℝ) - L := Nat.cast_sub hLn.le
    have hTB : B * L ^ 2 / ε ^ 2 ≤ ((n - L : ℕ) : ℝ) := by rw [hTeq]; linarith
    have hT0 : 0 < ((n - L : ℕ) : ℝ) := lt_of_lt_of_le hBL hTB
    refine ⟨hLn, ?_, ?_⟩
    · refine le_trans ?_ hTB
      rw [hBdef]
      have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
      rw [show 8192 / (m ^ 4 * β) * (L : ℝ) ^ 2 / ε ^ 2 = 8192 * L ^ 2 / (m ^ 4 * β) / ε ^ 2 by ring]
      calc 128 * (L : ℝ) ^ 2 / (m ^ 4 * β) ≤ 8192 * L ^ 2 / (m ^ 4 * β) := by
            apply div_le_div_of_nonneg_right _ (by positivity); nlinarith [sq_nonneg (L : ℝ)]
        _ ≤ 8192 * L ^ 2 / (m ^ 4 * β) / ε ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            exact mul_le_of_le_one_right (by positivity) hε2
    · refine passiveRadius_le κ m rbar Wbar β (ε / 2) L _ hκ hm hr0 hr1 hW hβ (by positivity) hL1 hT0 ?_ ?_
      · have : c0 * L * rbar ^ L = 4 * ((8 / m ^ 2 + 1) * (κ * Wbar / (1 - rbar)) * L * rbar ^ L) := by
          rw [hc0def]; ring
        rw [this] at htail; linarith
      · refine le_trans (le_of_eq ?_) hTB
        rw [hBdef]; field_simp; ring
  obtain ⟨hLn₀, hT₀, hR₀⟩ := key n₀ hn₀
  obtain ⟨hLn₁, hT₁, hR₁⟩ := key n₁ hn₁
  have h := pilot_passive_effect s p w r a κ m rbar Wbar σ₀ σ₁ β n₀ n₁ L ha hκ hm hr0 hr1 hσ₀ hσ₁ hβ hw hr hWs
    hS hL0 hLn₀ hLn₁ hT₀ hT₁ ψ₀ ψ₁ hψ₀ hψ₁ hrec₀ hrec₁ P hP₀ hP₁
  refine (measureReal_mono ?_).trans h
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy ⊢
  linarith

section PowerRate

open Paper1Revision31 Paper1Revision33 CurrentMM

/-- **Theorem 7.5(iv), the rate as a single power of `n`.** With the truncation `N = l − j` at the fit order
`l = ⌈log n/(2 log(1/b))⌉`, the estimate of the removed groups' effective moment `j` is within
`C' (log n)^{3/2} n^{-γ/2}`, `γ = log(f/b)/log(1/b) > 0`, except with probability `2β`, for all large `n`,
uniformly over finite populations in the class (any number of groups, any spacing). With the root floor
`f = r̄ + μ` this is the exponent `γ(r̄ + μ)/2` of Theorem 7.3(iv). -/
theorem thm_7_5_iv_power_rate (a t c b μ f U m β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 < b)
    (hf1 : f < 1) (hf : a + t < f) (hfμ : b + μ ≤ f) (hμ : 0 < μ)
    (hU : 0 ≤ U) (hm : 0 < m) (hβ : 0 < β) (hβ1 : β < 1) (j : ℕ) :
    0 < Real.log (f / b) / Real.log (1 / b) ∧
    ∃ C' > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ) (D D' σ σ' : ℝ)
        (ψ ψ' : ℕ → ℝ),
      0 < σ → 0 < σ' → D ∈ Icc f 1 → D' ∈ Icc f 1 → (∑ i ∈ s, w i) ≤ U →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 b) →
      D - 1 + dealerImpact a t c D * finiteStieltjes s w r D = 0 →
      D' - 1 + dealerImpact a t c D' * finiteStieltjes (s.filter fun i => ¬ p i) w r D' = 0 →
      ψ 0 = 1 →
      (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
        populationTap s w r D a (dealerImpact a t c D) k * ψ (j - k)) →
      ψ' 0 = 1 →
      (∀ j, ψ' (j + 1) = ∑ k ∈ Finset.range (j + 1),
        populationTap (s.filter fun i => ¬ p i) w r D' a (dealerImpact a t c D') k * ψ' (j - k)) →
      a / D + (dealerImpact a t c D / D) * finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1 - m →
      a / D' + (dealerImpact a t c D' / D') *
        finiteStieltjes (s.filter fun i => ¬ p i) (effectiveMass w r D' a) r 1 ≤ 1 - m →
      ∀ (P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P],
        P.map Prod.fst = recordLaw n ψ σ → P.map Prod.snd = recordLaw n ψ' σ' →
        P.real {y | ¬ |removedMomentEstimate a t c f n (Paper1Revision34.fitOrder b n) j
              (Paper1Revision34.fitOrder b n - j) y.1 y.2 -
            ∑ i ∈ s.filter p, w i * r i ^ j * ((D - a) / (D - r i))| ≤
          C' * (Real.log n * Real.sqrt (Real.log n)) *
            (n : ℝ) ^ (-(Real.log (f / b) / Real.log (1 / b) / 2))} ≤ 2 * β := by
  have hb1 : b < 1 := by linarith
  have hbf : b < f := by linarith
  have hf0 : 0 < f := by linarith
  set Lb : ℝ := Real.log (1 / b) with hLbdef
  have hLb : 0 < Lb := by rw [hLbdef, one_div]; exact Real.log_pos (one_lt_inv_iff₀.2 ⟨hb, hb1⟩)
  set Lf : ℝ := Real.log (1 / f) with hLfdef
  have hLf0 : 0 ≤ Lf := by rw [hLfdef, one_div]; exact Real.log_nonneg (one_le_inv_iff₀.2 ⟨hf0, hf1.le⟩)
  have hlogfb : Real.log (f / b) = Lb - Lf := by
    rw [Real.log_div hf0.ne' hb.ne', hLbdef, hLfdef, one_div, one_div, Real.log_inv, Real.log_inv]; ring
  have hfbpos : 0 < Real.log (f / b) := Real.log_pos ((one_lt_div hb).2 hbf)
  set γ : ℝ := Real.log (f / b) / Lb with hγdef
  have hγ : 0 < γ := div_pos hfbpos hLb
  have hγ' : γ = 1 - Lf / Lb := by rw [hγdef, hlogfb]; field_simp
  have hγLb : γ * Lb = Real.log (f / b) := by rw [hγdef]; field_simp
  refine ⟨hγ, ?_⟩
  obtain ⟨C, hC, hev⟩ := thm_7_5_iv_removed_moment_rate a t c b μ f U m β ha ht hc hb hf1 hf hfμ hμ hU hm hβ hβ1
  set κ1 : ℝ := 1 / (2 * Lb) + 1 with hκ1def
  have hκ1 : 0 < κ1 := by positivity
  set G0 : ℝ := C * f⁻¹ * (κ1 * Real.sqrt κ1) with hG0def
  have hG0 : 0 < G0 := by positivity
  set C' : ℝ := |pilotJ a t c μ f U| * (G0 + (f / b) ^ j) + 1 with hC'def
  have hC' : 0 < C' := by positivity
  refine ⟨C', hC', ?_⟩
  have htend : Tendsto (fun n : ℕ => Real.log n ^ 2 * (n : ℝ) ^ (-(γ / 2))) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (half_pos hγ)).tendsto_div_nhds_zero
    refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 ≤ (n : ℝ) := by positivity
    simp only [Function.comp_apply]
    rw [Real.rpow_two, Real.rpow_neg hpos, div_eq_mul_inv]
  have hsm := htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (G0 + 1) by positivity))
  filter_upwards [hev, hsm, eventually_ge_atTop (⌈Real.exp (2 * Lb * (j + 1))⌉₊ + 3)] with n hn hsmn hn3
  obtain ⟨hl, hln, hrate⟩ := hn
  intro ι s p _ w r D D' σ σ' ψ ψ' hσ hσ' hD hD' hUW hw hr hroot hroot' h0 hrec h0' hrec' hbud hbud'
    P _ hP0 hP1
  set l := Paper1Revision34.fitOrder b n with hldef
  have hn1 : 1 < n := by omega
  obtain ⟨-, hlo, hhi⟩ := Paper1Revision34.fit_order_bounds b n hb hb1 hn1
  have h2Lb : -2 * Real.log b = 2 * Lb := by rw [hLbdef, one_div, Real.log_inv]; ring
  rw [h2Lb] at hlo hhi
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast (le_trans (by omega) hn3)
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log n := by
    have : Real.exp 1 ≤ n := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) this
  have hlj : j + 1 ≤ l := by
    have hE : Real.exp (2 * Lb * (j + 1)) ≤ n :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (le_trans (Nat.le_add_right _ 3) hn3))
    have h1 : 2 * Lb * (j + 1) ≤ Real.log n := by
      rw [← Real.log_exp (2 * Lb * (j + 1))]; exact Real.log_le_log (Real.exp_pos _) hE
    have h2 : ((j : ℝ) + 1) ≤ l := le_trans (by rw [le_div_iff₀ (by positivity)]; linarith) hlo
    exact_mod_cast h2
  set N := l - j with hNdef
  have hN1 : 1 ≤ N := by omega
  have hjN : j + N ≤ l := by omega
  have hNl : (N : ℝ) ≤ l := by exact_mod_cast (Nat.sub_le l j)
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hlκ : (l : ℝ) ≤ κ1 * Real.log n := by
    have : κ1 * Real.log n = Real.log n / (2 * Lb) + Real.log n := by rw [hκ1def]; ring
    linarith
  -- the three elementary bounds
  have hfN : (f ^ N)⁻¹ ≤ (f ^ l)⁻¹ :=
    inv_anti₀ (pow_pos hf0 _) (pow_le_pow_of_le_one hf0.le hf1.le (by omega))
  have hfl : (f ^ l)⁻¹ * (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ f⁻¹ * (n : ℝ) ^ (-(γ / 2)) := by
    have e1 : (f ^ l)⁻¹ = Real.exp (l * Lf) := by
      rw [← inv_pow, Real.exp_nat_mul, hLfdef, one_div, Real.exp_log (inv_pos.2 hf0)]
    have e2 : f⁻¹ = Real.exp Lf := by rw [hLfdef, one_div, Real.exp_log (inv_pos.2 hf0)]
    rw [e1, e2, Real.rpow_def_of_pos hnpos, Real.rpow_def_of_pos hnpos, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    have h1 : (l : ℝ) * Lf ≤ (Real.log n / (2 * Lb) + 1) * Lf := mul_le_mul_of_nonneg_right hhi hLf0
    have h2 : (Real.log n / (2 * Lb) + 1) * Lf = Lf + Real.log n * (Lf / Lb) / 2 := by field_simp; ring
    have h3 : Real.log n * (-(γ / 2)) = -(Real.log n) / 2 + Real.log n * (Lf / Lb) / 2 := by rw [hγ']; ring
    have h4 : Real.log n * (-(1 / 2) : ℝ) = -(Real.log n) / 2 := by ring
    rw [h3, h4]; linarith
  have hbl : (b / f) ^ l ≤ (n : ℝ) ^ (-(γ / 2)) := by
    have e1 : (b / f) ^ l = Real.exp (l * Real.log (b / f)) := by
      rw [Real.exp_nat_mul, Real.exp_log (div_pos hb hf0)]
    have e2 : Real.log (b / f) = -(γ * Lb) := by rw [hγLb, ← Real.log_inv, inv_div]
    rw [e1, e2, Real.rpow_def_of_pos hnpos, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_right hlo (show 0 ≤ γ * Lb by positivity)
    have h2 : Real.log n / (2 * Lb) * (γ * Lb) = Real.log n * γ / 2 := by field_simp
    have h3 : (l : ℝ) * -(γ * Lb) = -((l : ℝ) * (γ * Lb)) := by ring
    have h4 : Real.log n * (-(γ / 2)) = -(Real.log n * γ / 2) := by ring
    rw [h3, h4]; linarith
  have hbN : (b / f) ^ N ≤ (f / b) ^ j * (n : ℝ) ^ (-(γ / 2)) := by
    have hsplit : (b / f) ^ l = (b / f) ^ N * (b / f) ^ j := by rw [← pow_add]; congr 1; omega
    have hinv : (b / f) ^ j * (f / b) ^ j = 1 := by
      rw [← mul_pow, div_mul_div_comm, mul_comm b f, div_self (by positivity), one_pow]
    calc (b / f) ^ N = (b / f) ^ l * (f / b) ^ j := by rw [hsplit, mul_assoc, hinv, mul_one]
      _ ≤ (n : ℝ) ^ (-(γ / 2)) * (f / b) ^ j := mul_le_mul_of_nonneg_right hbl (by positivity)
      _ = _ := mul_comm _ _
  -- the main bound
  have hrp : 0 ≤ (n : ℝ) ^ (-(γ / 2)) := Real.rpow_nonneg hnpos.le _
  have hsq1 : 1 ≤ Real.sqrt (Real.log n) := Real.one_le_sqrt.2 hlog1
  have hX1 : (n : ℝ) ^ (-(γ / 2)) ≤ Real.log n * Real.sqrt (Real.log n) * (n : ℝ) ^ (-(γ / 2)) :=
    le_mul_of_one_le_left hrp (one_le_mul_of_one_le_of_one_le hlog1 hsq1)
  have hsl : Real.sqrt l ≤ Real.sqrt κ1 * Real.sqrt (Real.log n) := by
    rw [← Real.sqrt_mul hκ1.le]; exact Real.sqrt_le_sqrt hlκ
  have hhalf : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hnpos.le _
  have hterm1 : N * (f ^ N)⁻¹ * (C * Real.sqrt l * (n : ℝ) ^ (-(1 / 2) : ℝ)) ≤
      G0 * (Real.log n * Real.sqrt (Real.log n) * (n : ℝ) ^ (-(γ / 2))) := by
    calc N * (f ^ N)⁻¹ * (C * Real.sqrt l * (n : ℝ) ^ (-(1 / 2) : ℝ))
        ≤ l * (f ^ l)⁻¹ * (C * Real.sqrt l * (n : ℝ) ^ (-(1 / 2) : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul hNl hfN (inv_nonneg.2 (pow_nonneg hf0.le _)) hl0
      _ = C * l * Real.sqrt l * ((f ^ l)⁻¹ * (n : ℝ) ^ (-(1 / 2) : ℝ)) := by ring
      _ ≤ C * l * Real.sqrt l * (f⁻¹ * (n : ℝ) ^ (-(γ / 2))) :=
          mul_le_mul_of_nonneg_left hfl (by positivity)
      _ ≤ C * (κ1 * Real.log n) * (Real.sqrt κ1 * Real.sqrt (Real.log n)) * (f⁻¹ * (n : ℝ) ^ (-(γ / 2))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlκ hC.le) hsl (Real.sqrt_nonneg _) (by positivity)
      _ = G0 * (Real.log n * Real.sqrt (Real.log n) * (n : ℝ) ^ (-(γ / 2))) := by rw [hG0def]; ring
  have hXsq : Real.log n * Real.sqrt (Real.log n) * (n : ℝ) ^ (-(γ / 2)) ≤
      Real.log n ^ 2 * (n : ℝ) ^ (-(γ / 2)) := by
    have hs : Real.sqrt (Real.log n) ≤ Real.log n := by
      calc Real.sqrt (Real.log n) = Real.sqrt (Real.log n) * 1 := (mul_one _).symm
        _ ≤ Real.sqrt (Real.log n) * Real.sqrt (Real.log n) :=
            mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg _)
        _ = Real.log n := Real.mul_self_sqrt (by linarith)
    apply mul_le_mul_of_nonneg_right _ hrp
    rw [sq]; exact mul_le_mul_of_nonneg_left hs (by linarith)
  have hsmall : N * (f ^ N)⁻¹ * (C * Real.sqrt l * (n : ℝ) ^ (-(1 / 2) : ℝ)) ≤ 1 := by
    have h1 : G0 * (Real.log n ^ 2 * (n : ℝ) ^ (-(γ / 2))) ≤ G0 * (1 / (G0 + 1)) :=
      mul_le_mul_of_nonneg_left hsmn.le hG0.le
    have h2 : G0 * (1 / (G0 + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    calc _ ≤ G0 * (Real.log n * Real.sqrt (Real.log n) * (n : ℝ) ^ (-(γ / 2))) := hterm1
      _ ≤ G0 * (Real.log n ^ 2 * (n : ℝ) ^ (-(γ / 2))) := mul_le_mul_of_nonneg_left hXsq hG0.le
      _ ≤ 1 := h1.trans h2
  have hmain := hrate s p w r D D' σ σ' ψ ψ' hσ hσ' hD hD' hUW hw hr hroot hroot' h0 hrec h0' hrec' hbud hbud'
    P hP0 hP1 j N hN1 hjN hsmall
  refine (measureReal_mono ?_).trans hmain
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy ⊢
  intro hle
  apply hy
  refine hle.trans ?_
  set X := Real.log n * Real.sqrt (Real.log n) * (n : ℝ) ^ (-(γ / 2)) with hXdef
  have hX0 : 0 ≤ X := le_trans hrp hX1
  have hI0 : 0 ≤ N * (f ^ N)⁻¹ * (C * Real.sqrt l * (n : ℝ) ^ (-(1 / 2) : ℝ)) + (b / f) ^ N := by positivity
  have hI : N * (f ^ N)⁻¹ * (C * Real.sqrt l * (n : ℝ) ^ (-(1 / 2) : ℝ)) + (b / f) ^ N ≤
      (G0 + (f / b) ^ j) * X := by
    have : (b / f) ^ N ≤ (f / b) ^ j * X :=
      hbN.trans (mul_le_mul_of_nonneg_left hX1 (by positivity))
    linarith [hterm1]
  calc pilotJ a t c μ f U * (N * (f ^ N)⁻¹ * (C * Real.sqrt l * (n : ℝ) ^ (-(1 / 2) : ℝ)) + (b / f) ^ N)
      ≤ |pilotJ a t c μ f U| * (N * (f ^ N)⁻¹ * (C * Real.sqrt l * (n : ℝ) ^ (-(1 / 2) : ℝ)) + (b / f) ^ N) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hI0
    _ ≤ |pilotJ a t c μ f U| * ((G0 + (f / b) ^ j) * X) := mul_le_mul_of_nonneg_left hI (abs_nonneg _)
    _ ≤ C' * X := by
        rw [hC'def]
        have : |pilotJ a t c μ f U| * ((G0 + (f / b) ^ j) * X) =
            |pilotJ a t c μ f U| * (G0 + (f / b) ^ j) * X := by ring
        rw [this, add_mul]; linarith
    _ = C' * (Real.log n * Real.sqrt (Real.log n)) * (n : ℝ) ^ (-(γ / 2)) := by rw [hXdef]; ring

end PowerRate

end Paper1Revision41
