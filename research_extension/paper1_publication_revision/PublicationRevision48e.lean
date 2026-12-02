import PublicationRevision48d
import PublicationRevision48a

/-!
# Paper 1, Theorem 7.1(ii): upper bound and decision with a confidence factor polylogarithmic in `1/β`

File 41k (`thm_7_1_ii_upper_log`) and file 48a (`thm_7_1_ii_decide`) carry the Chebyshev factor `β^{-1}` of
Revision 40 in the record length. With the exponential bound of file 48d (`passive_record_rate_exp`) the same
statements hold with `β^{-1}` replaced by `(1 + log(2(L² + L)/β))²`:

* `confLog L β = log(2(L² + L)/β) = log(2(L² + L)) + log(1/β)` (`confLog_eq`), and
  `2(L² + L) e^{-confLog L β} = β` (`confLog_spec`);
* `passive_prony_recovery_exp`: the finite-sample Prony step with the exponential failure probability;
* `thm_7_1_ii_upper_logconf` — **Theorem 7.1(ii), upper bound**: for every accuracy `ε` there are `A, B`
  depending only on the class and `(κ, m, r̄, W̄, ε)` — **not on `β`** — such that for every `Δ ∈ (0, 1]` a depth
  `L ≤ A(1 + log(1/Δ))` and, for every `β ∈ (0, 1]`, every record length
  `n ≥ L + B L (1 + log(2(L² + L)/β))² Δ^{-(4K−2)}` recover every node and merged weight within `ε` except with
  probability `β`;
* `thm_7_1_ii_decide_logconf` — **Theorem 7.1(ii), "and hence to decide"**, with the same record length: the
  plug-in decisions of file 48a are correct except with probability `β`.
-/

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

namespace Paper1Revision48

open Paper1Revision41 CurrentMM

/-- The confidence logarithm `log(2(L² + L)/β)`. -/
noncomputable def confLog (L : ℕ) (β : ℝ) : ℝ := Real.log (2 * ((L : ℝ) ^ 2 + L) / β)

theorem confLog_eq (L : ℕ) (hL : 1 ≤ L) (β : ℝ) (hβ : 0 < β) :
    confLog L β = Real.log (2 * ((L : ℝ) ^ 2 + L)) + Real.log (1 / β) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  unfold confLog
  rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]

theorem confLog_spec (L : ℕ) (hL : 1 ≤ L) (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    0 ≤ confLog L β ∧ 2 * ((L : ℝ) ^ 2 + L) * Real.exp (-(confLog L β)) = β := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hc : 0 < 2 * ((L : ℝ) ^ 2 + L) := by positivity
  have h1 : 1 ≤ 2 * ((L : ℝ) ^ 2 + L) / β := by
    rw [le_div_iff₀ hβ]; nlinarith
  refine ⟨Real.log_nonneg h1, ?_⟩
  unfold confLog
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  field_simp

/-- `k/√T ≤ Y` once `k²/Y² ≤ T`. -/
theorem div_sqrt_le_of_sq {k T Y : ℝ} (hk : 0 ≤ k) (hY : 0 < Y) (hT0 : 0 < T) (hT : k ^ 2 / Y ^ 2 ≤ T) :
    k / Real.sqrt T ≤ Y := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
  rw [div_le_iff₀ hs]
  have h1 : k ^ 2 ≤ Y ^ 2 * T := by rw [div_le_iff₀ (by positivity)] at hT; linarith
  have h2 : Real.sqrt (k ^ 2) ≤ Real.sqrt (Y ^ 2 * T) := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq hk, Real.sqrt_mul (sq_nonneg Y), Real.sqrt_sq hY.le] at h2

/-- **Theorem 6.2(ii) with exponential failure probability** (the Prony step of file 41f on top of
`passive_record_rate_exp`). -/
theorem passive_prony_recovery_exp {K : ℕ} (C : PronyClass K) :
    ∃ c₁ > 0, ∃ Lc > 0, ∀ rc Δ : ℝ, |rc| < 1 → 0 < Δ → Δ ≤ 1 - |rc| →
      ∀ sn ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Set.Icc C.ωmin C.ωmax) →
      ∀ (a κ m rbar Wbar σ ℓ : ℝ) (n L : ℕ) (hL : 0 < L),
        0 ≤ a → 0 < κ → 0 < m → 0 ≤ rbar → rbar < 1 → 0 < σ → 0 ≤ ℓ →
        (∀ i, rc + Δ * sn i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar →
        a + κ * ∑ i, ω i / (1 - (rc + Δ * sn i)) ≤ 1 - m →
        2 * K ≤ L → L < n → 8 * L * (1 + 4 * ℓ) ≤ m ^ 2 * Real.sqrt ((n - L : ℕ) : ℝ) →
      ∀ (ψ : ℕ → ℝ), ψ 0 = 1 →
        (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR univ ω (fun i => rc + Δ * sn i) a κ k * ψ (j - k)) →
      2 ^ (2 * K) * (8 * Real.sqrt L / κ * (2 * (1 + 4 * ℓ) / (m ^ 2 * Real.sqrt ((n - L : ℕ) : ℝ)) +
        κ * Wbar * rbar ^ L / (1 - rbar) / m ^ 2)) * (Δ ^ (2 * K - 1))⁻¹ ≤ c₁ →
      (recordLaw n ψ σ).real {y | ¬ PronyRecovers K rc Δ (passiveTapSeq n L hL a κ y) sn ω
        (Lc * (2 ^ (2 * K) * (8 * Real.sqrt L / κ * (2 * (1 + 4 * ℓ) / (m ^ 2 * Real.sqrt ((n - L : ℕ) : ℝ)) +
          κ * Wbar * rbar ^ L / (1 - rbar) / m ^ 2)) * (Δ ^ (2 * K - 1))⁻¹))} ≤
        2 * ((L : ℝ) ^ 2 + L) * Real.exp (-ℓ) := by
  obtain ⟨c₁, hc₁, Lc, hLc, hdet⟩ := kernel_prony_deterministic C.S C.compact C.γ C.γpos C.sep C.box
    C.ωmin C.ωmax C.ωmin_pos C.ωle
  refine ⟨c₁, hc₁, Lc, hLc, ?_⟩
  intro rc Δ hrc hΔ hΔ1 sn hsn ω hω a κ m rbar Wbar σ ℓ n L hL ha hκ hm hrbar0 hrbar hσ hℓ hr hW hS hKL
    hLn hT ψ hψ0 hrec hsmall
  set η := 8 * Real.sqrt L / κ * (2 * (1 + 4 * ℓ) / (m ^ 2 * Real.sqrt ((n - L : ℕ) : ℝ)) +
        κ * Wbar * rbar ^ L / (1 - rbar) / m ^ 2) with hηdef
  have hwpos : ∀ i ∈ (univ : Finset (Fin K)), 0 ≤ ω i := fun i _ => C.ωmin_pos.le.trans (hω i).1
  have h := passive_record_rate_exp univ ω (fun i => rc + Δ * sn i) a κ m rbar Wbar σ ℓ n L
    ha hκ hm hrbar0 hrbar hσ hℓ hwpos (fun i _ => hr i) hW hS hL hLn hT ψ hψ0 hrec
  dsimp only at h
  refine (measureReal_mono ?_).trans h
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rintro ⟨h1, -⟩
  apply hy
  have hη0 : 0 ≤ η := by
    have : 0 ≤ ‖κ⁻¹ • Paper1Revision40.passiveThetaFit n L hL a y -
        WithLp.toLp 2 (fun j : Fin L => Paper1Revision40.kernelTap univ ω (fun i => rc + Δ * sn i) j.val)‖ :=
      norm_nonneg _
    exact this.trans h1
  refine hdet rc Δ hrc hΔ hΔ1 sn hsn ω hω _ η hη0 (fun j hj => ?_) hsmall
  have hjL : j < L := by omega
  have hcomp := PiLp.norm_apply_le (κ⁻¹ • Paper1Revision40.passiveThetaFit n L hL a y -
      WithLp.toLp 2 (fun j : Fin L => Paper1Revision40.kernelTap univ ω (fun i => rc + Δ * sn i) j.val))
    ⟨j, hjL⟩
  simp only [passiveTapSeq, hjL, ↓reduceDIte]
  refine le_trans ?_ (hcomp.trans h1)
  rw [Real.norm_eq_abs]
  simp [Paper1Revision40.kernelTap, atomTaps]

/-- **Theorem 7.1(ii), upper bound, with confidence factor `(1 + log(2(L² + L)/β))²`.** The constants `A, B` do
not depend on `β`. -/
theorem thm_7_1_ii_upper_logconf {K : ℕ} (hK : 1 ≤ K) (C : PronyClass K) (κ m rbar Wbar ε : ℝ)
    (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar) (hε : 0 < ε) :
    ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, 2 * K ≤ L ∧ (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) ∧
      ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∀ n : ℕ, (L : ℝ) + B * L * (1 + confLog L β) ^ 2 / Δ ^ (4 * K - 2) ≤ n →
      ∀ rc : ℝ, |rc| < 1 → Δ ≤ 1 - |rc| →
      ∀ sn ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Set.Icc C.ωmin C.ωmax) →
      ∀ (a σ : ℝ), 0 ≤ a → 0 < σ →
        (∀ i, rc + Δ * sn i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar →
        a + κ * ∑ i, ω i / (1 - (rc + Δ * sn i)) ≤ 1 - m →
      ∀ (ψ : ℕ → ℝ), ψ 0 = 1 →
        (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR univ ω (fun i => rc + Δ * sn i) a κ k * ψ (j - k)) →
      (recordLaw n ψ σ).real {y | ¬ PronyRecovers K rc Δ (passiveTapSeq n L hL a κ y) sn ω ε} ≤ β := by
  obtain ⟨c₁, hc₁, Lc, hLc, hrec⟩ := passive_prony_recovery_exp C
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
  set B1 : ℝ := 16384 * P ^ 2 / (κ ^ 2 * m ^ 4 * e1 ^ 2) with hB1def
  set B : ℝ := B1 + 1024 * A / m ^ 4 with hBdef
  have hB1 : 0 < B1 := by positivity
  have hB : 0 < B := by positivity
  have h1024 : 0 ≤ 1024 * A / m ^ 4 := by positivity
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
  intro β hβ hβ1 n hn rc hrc hΔrc sn hsn ω hω a σ ha hσ hr hWω hS ψ hψ0 hrecψ
  obtain ⟨hℓ0, hℓβ⟩ := confLog_spec L hL1 β hβ hβ1
  set ℓ := confLog L β with hℓdef
  set Λ : ℝ := 1 + ℓ with hΛdef
  have hΛ : 1 ≤ Λ := by linarith
  have h4Λ : 1 + 4 * ℓ ≤ 4 * Λ := by linarith
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hBL : 0 < B * L * Λ ^ 2 / Δ ^ (4 * K - 2) := by positivity
  have hLn : L < n := by
    have : (L : ℝ) < n := by linarith
    exact_mod_cast this
  set T : ℝ := ((n - L : ℕ) : ℝ) with hTdef
  have hTeq : T = (n : ℝ) - L := by rw [hTdef, Nat.cast_sub hLn.le]
  have hTB : B * L * Λ ^ 2 / Δ ^ (4 * K - 2) ≤ T := by rw [hTeq]; linarith
  have hT0 : 0 < T := lt_of_lt_of_le hBL hTB
  -- `L ≤ A/Δ^{4K-2}`
  have hLΔ : (L : ℝ) ≤ A / Δ ^ (4 * K - 2) := by
    have hlog1 : Real.log (1 / Δ) ≤ 1 / Δ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hpw : Δ ^ (4 * K - 2) ≤ Δ := pow_le_of_le_one hΔ.le hΔ1 (by omega)
    have h1 : A * (1 + Real.log (1 / Δ)) ≤ A / Δ := by
      rw [show A / Δ = A * (1 / Δ) by ring]; exact mul_le_mul_of_nonneg_left (by linarith) hA.le
    have h2 : A / Δ ≤ A / Δ ^ (4 * K - 2) := div_le_div_of_nonneg_left hA.le (by positivity) hpw
    linarith
  -- the Gram condition `8 L (1 + 4ℓ) ≤ m² √T`
  have hgram : 8 * L * (1 + 4 * ℓ) ≤ m ^ 2 * Real.sqrt T := by
    have h1 : (32 * L * Λ / m ^ 2) ^ 2 ≤ T := by
      have e : (32 * L * Λ / m ^ 2) ^ 2 = 1024 * L * Λ ^ 2 * L / m ^ 4 := by
        rw [div_pow]; ring
      rw [e]
      have h2 : 1024 * L * Λ ^ 2 * L / m ^ 4 ≤ 1024 * L * Λ ^ 2 * (A / Δ ^ (4 * K - 2)) / m ^ 4 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hLΔ (by positivity)
      have h3 : 1024 * L * Λ ^ 2 * (A / Δ ^ (4 * K - 2)) / m ^ 4 ≤ B * L * Λ ^ 2 / Δ ^ (4 * K - 2) := by
        rw [show 1024 * L * Λ ^ 2 * (A / Δ ^ (4 * K - 2)) / m ^ 4 =
          (1024 * A / m ^ 4) * L * Λ ^ 2 / Δ ^ (4 * K - 2) by ring]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by rw [hBdef]; linarith) hLpos.le
      linarith
    have h2 : 32 * L * Λ / m ^ 2 ≤ Real.sqrt T := by
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at this
    have h3 : 32 * L * Λ ≤ m ^ 2 * Real.sqrt T := by
      rw [div_le_iff₀ (by positivity)] at h2; linarith
    have h4 : 8 * (L : ℝ) * (1 + 4 * ℓ) ≤ 8 * L * (4 * Λ) := mul_le_mul_of_nonneg_left h4Λ (by positivity)
    linarith
  -- the noise part of the tap radius
  set η : ℝ := 8 * Real.sqrt L / κ * (2 * (1 + 4 * ℓ) / (m ^ 2 * Real.sqrt T) +
      κ * Wbar * rbar ^ L / (1 - rbar) / m ^ 2) with hηdef
  have hsL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
  have hsLL : Real.sqrt L ≤ L := by
    have h1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.2 (by exact_mod_cast hL1)
    calc Real.sqrt L = Real.sqrt L * 1 := (mul_one _).symm
      _ ≤ Real.sqrt L * Real.sqrt L := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = L := hsL
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
  have hnoise : 8 * Real.sqrt L / κ * (2 * (1 + 4 * ℓ) / (m ^ 2 * Real.sqrt T)) ≤ e1 * D / (2 * P) := by
    have h1 : 8 * Real.sqrt L / κ * (2 * (1 + 4 * ℓ) / (m ^ 2 * Real.sqrt T)) ≤
        (64 * Real.sqrt L * Λ / (κ * m ^ 2)) / Real.sqrt T := by
      have e : 8 * Real.sqrt L / κ * (2 * (1 + 4 * ℓ) / (m ^ 2 * Real.sqrt T)) =
          (16 * Real.sqrt L * (1 + 4 * ℓ) / (κ * m ^ 2)) / Real.sqrt T := by
        field_simp; ring
      rw [e]
      apply div_le_div_of_nonneg_right _ hsT.le
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : 16 * Real.sqrt L * (1 + 4 * ℓ) ≤ 16 * Real.sqrt L * (4 * Λ) :=
        mul_le_mul_of_nonneg_left h4Λ (by positivity)
      linarith
    refine h1.trans (div_sqrt_le_of_sq (by positivity) (by positivity) hT0 ?_)
    have hk2 : (64 * Real.sqrt L * Λ / (κ * m ^ 2)) ^ 2 = 4096 * L * Λ ^ 2 / (κ ^ 2 * m ^ 4) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hLpos.le]; ring
    rw [hk2]
    have : 4096 * L * Λ ^ 2 / (κ ^ 2 * m ^ 4) / (e1 * D / (2 * P)) ^ 2 = B1 * L * Λ ^ 2 / Δ ^ (4 * K - 2) := by
      rw [hpow, hB1def]; field_simp; ring
    rw [this]
    refine le_trans ?_ hTB
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by rw [hBdef]; linarith) hLpos.le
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
  have h := hrec rc Δ hrc hΔ hΔrc sn hsn ω hω a κ m rbar Wbar σ ℓ n L (by omega) ha hκ hm hr0 hr1 hσ hℓ0 hr
    hWω hS hL0 hLn hgram ψ hψ0 hrecψ (hsmall.trans (min_le_right _ _))
  rw [hℓβ] at h
  refine (measureReal_mono ?_).trans h
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy ⊢
  intro hp
  apply hy
  refine pronyRecovers_mono hp ?_
  calc Lc * (P * η * D⁻¹) ≤ Lc * e1 := mul_le_mul_of_nonneg_left hsmall hLc.le
    _ ≤ Lc * (ε / Lc) := mul_le_mul_of_nonneg_left (min_le_left _ _) hLc.le
    _ = ε := by field_simp

/-- **Theorem 7.1(ii), "and hence to decide", with confidence factor `(1 + log(2(L² + L)/β))²`.** As
`thm_7_1_ii_decide` (file 48a), with `A, B` free of `β` and failure probability `β`. -/
theorem thm_7_1_ii_decide_logconf {K : ℕ} (hK : 1 ≤ K) (C : PronyClass K) (κ m rbar Wbar μd ν : ℝ)
    (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar)
    (hμd : 0 < μd) (hν : 0 < ν) :
    ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, 2 * K ≤ L ∧ (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) ∧
      ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∀ n : ℕ, (L : ℝ) + B * L * (1 + confLog L β) ^ 2 / Δ ^ (4 * K - 2) ≤ n →
      ∀ rc : ℝ, |rc| < 1 → Δ ≤ 1 - |rc| →
      ∀ sn ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Set.Icc C.ωmin C.ωmax) →
      ∀ (a σ : ℝ), 0 ≤ a → 0 < σ →
        (∀ i, rc + Δ * sn i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar →
        a + κ * ∑ i, ω i / (1 - (rc + Δ * sn i)) ≤ 1 - m →
      ∀ (ψ : ℕ → ℝ), ψ 0 = 1 →
        (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR univ ω (fun i => rc + Δ * sn i) a κ k * ψ (j - k)) →
      (∀ (hne : (univ : Finset (Fin K)).Nonempty) (sbar : ℝ),
        μd ≤ |haltLargestBudget hne a κ rc Δ (sn, ω) - sbar| →
        (recordLaw n ψ σ).real {y | ¬ (haltLargestBudget hne a κ rc Δ
            (pronyEstimate K rc Δ (passiveTapSeq n L hL a κ y)) ≤ sbar ↔
          haltLargestBudget hne a κ rc Δ (sn, ω) ≤ sbar)} ≤ β) ∧
      (∀ rcut sbar : ℝ, (∀ i, ν * Δ ≤ |rc + Δ * sn i - rcut|) →
        μd ≤ |horizonBudget a κ rc Δ rcut (sn, ω) - sbar| →
        (recordLaw n ψ σ).real {y | ¬ (horizonBudget a κ rc Δ rcut
            (pronyEstimate K rc Δ (passiveTapSeq n L hL a κ y)) ≤ sbar ↔
          horizonBudget a κ rc Δ rcut (sn, ω) ≤ sbar)} ≤ β) := by
  obtain ⟨hε0, hεa, hεν, hεh, hεr⟩ := decisionAccuracy_spec K hκ hr1 hW hμd hν
  set ε := decisionAccuracy K κ rbar Wbar μd ν with hεdef
  obtain ⟨A, hA, B, hB, hmain⟩ := thm_7_1_ii_upper_logconf hK C κ m rbar Wbar ε hκ hm hr0 hr1 hW hε0
  refine ⟨A, hA, B, hB, ?_⟩
  intro Δ hΔ hΔ1
  obtain ⟨L, hL, hKL, hLA, hrec⟩ := hmain Δ hΔ hΔ1
  refine ⟨L, hL, hKL, hLA, ?_⟩
  intro β hβ hβ1 n hn rc hrc hΔrc sn hsn ω hω a σ ha hσ hr hWω hS ψ hψ0 hψrec
  have hfail := hrec β hβ hβ1 n hn rc hrc hΔrc sn hsn ω hω a σ ha hσ hr hWω hS ψ hψ0 hψrec
  have hω0 : ∀ i, 0 ≤ ω i := fun i => C.ωmin_pos.le.trans (hω i).1
  have hωW : ∀ i, ω i ≤ Wbar := fun i =>
    (single_le_sum (fun j _ => hω0 j) (mem_univ i)).trans hWω
  have hrb : ∀ i, rc + Δ * sn i ≤ rbar := fun i => (hr i).2
  constructor
  · intro hne sbar hmarg
    refine (measureReal_mono ?_).trans hfail
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    intro hp
    apply hy
    exact halt_decision_of_recovery hne sn ω _ hκ.le hΔ.le hΔ1 hrb hr1 hω0 hωW hε0.le hεa
      (pronyEstimate_close hp) (lt_of_lt_of_le hεh hmarg)
  · intro rcut sbar hsep hmarg
    refine (measureReal_mono ?_).trans hfail
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    intro hp
    apply hy
    refine horizon_decision_of_recovery sn ω _ hκ.le hΔ.le hΔ1 hrb hr1 hω0 hωW hε0.le hεa
      (pronyEstimate_close hp) (fun i => ?_) (lt_of_lt_of_le hεr hmarg)
    calc Δ * ε < Δ * ν := mul_lt_mul_of_pos_left hεν hΔ
      _ = ν * Δ := mul_comm _ _
      _ ≤ _ := hsep i

end Paper1Revision48
