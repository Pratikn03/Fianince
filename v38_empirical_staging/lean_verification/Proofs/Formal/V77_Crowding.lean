import Mathlib

/-!
# thm:unified_netting_scaling (iii) — cross-pod crowding

`S_{m,B} = C_B + e_{m,B}`, so `S_{M,B} = M C_B + E_{M,B}`.  As in the printed statement the
two-sided local-limit bounds (eq. crowd_llt) are hypotheses of the theorem; the variance identity
and the order `max{M⁻¹B^{-1/2}, M^{-1/2}B⁻¹}` of the atom are proved.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped Real

namespace V77Crowding

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Variance of the crowded sum: equal pod variances `V` and pairwise correlation `ρ` give
`Var(Σ_m S_m) = [M + M(M-1)ρ] V`. -/
theorem crowd_variance {S : ℕ → Ω → ℝ} (h2 : ∀ m, MemLp (S m) 2 P) {V ρ : ℝ}
    (hV : ∀ m, Var[S m; P] = V) (hρ : ∀ m m', m ≠ m' → cov[S m, S m'; P] = ρ * V) (M : ℕ) :
    Var[∑ m ∈ Finset.range M, S m; P] = (M + M * (M - 1) * ρ) * V := by
  rw [← covariance_self (Finset.aemeasurable_sum _ fun m _ => (h2 m).aemeasurable),
    covariance_sum_left' (fun m _ => h2 m) (memLp_finset_sum' _ fun m _ => h2 m)]
  have : ∀ m ∈ Finset.range M, cov[S m, ∑ m' ∈ Finset.range M, S m'; P] =
      V + (M - 1) * (ρ * V) := by
    intro m hm
    rw [covariance_sum_right' (fun m _ => h2 m) (h2 m), ← Finset.add_sum_erase _ _ hm,
      covariance_self (h2 m).aemeasurable, hV]
    rw [Finset.sum_congr rfl fun m' hm' => hρ m m' (Finset.ne_of_mem_erase hm').symm]
    rw [Finset.sum_const, Finset.card_erase_of_mem hm, Finset.card_range, nsmul_eq_mul,
      Nat.cast_sub (by have := Finset.mem_range.1 hm; omega)]
    simp
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- If in addition `Var(S_{m,B})/(B σ²) → 1`, the ratio of `Var(S_{M,B})` to
`[M + M(M-1)ρ] B σ²` tends to one, uniformly in `M ≥ 1` (it does not depend on `M`). -/
theorem crowd_variance_ratio {S : ℕ → ℕ → Ω → ℝ} (h2 : ∀ B m, MemLp (S B m) 2 P) {V : ℕ → ℝ}
    {ρ σ2 : ℝ} (hρ0 : 0 < ρ)
    (hV : ∀ B m, Var[S B m; P] = V B)
    (hρ : ∀ B m m', m ≠ m' → cov[S B m, S B m'; P] = ρ * V B)
    (hlr : Tendsto (fun B : ℕ => V B / (B * σ2)) atTop (𝓝 1)) :
    ∀ ε > 0, ∀ᶠ B : ℕ in atTop, ∀ M : ℕ, 1 ≤ M →
      |Var[∑ m ∈ Finset.range M, S B m; P] / ((M + M * (M - 1) * ρ) * (B * σ2)) - 1| < ε := by
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.1 hlr) ε hε] with B hB M hM
  rw [Real.dist_eq] at hB
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hpos : (0 : ℝ) < M + M * (M - 1) * ρ := by
    have : (0 : ℝ) ≤ M * (M - 1) * ρ := by
      have : (0 : ℝ) ≤ M - 1 := by linarith
      positivity
    linarith
  rw [crowd_variance (h2 B) (hV B) (hρ B), mul_div_mul_left _ _ hpos.ne']
  exact hB

/-! ## The kernel sum -/

lemma kernel_sum {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / (1 + a * ((i : ℝ) + 1) ^ 2) ≤ π / 2 / √a := by
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  have hsq : √a ^ 2 = a := Real.sq_sqrt ha.le
  have hanti : AntitoneOn (fun x : ℝ => 1 / (1 + a * x ^ 2)) (Icc 0 (0 + n)) := by
    intro x hx y hy hxy
    have := hx.1
    simp only
    gcongr
  have h := hanti.sum_le_integral
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at h
  refine h.trans ?_
  have e : ∀ x : ℝ, 1 / (1 + a * x ^ 2) = 1 / (1 + (√a * x) ^ 2) := fun x => by
    rw [mul_pow, hsq]
  simp only [e]
  rw [intervalIntegral.integral_comp_mul_left (fun y => 1 / (1 + y ^ 2)) hs.ne',
    integral_one_div_one_add_sq]
  simp only [mul_zero, Real.arctan_zero, sub_zero, smul_eq_mul]
  rw [div_eq_inv_mul (π / 2)]
  gcongr
  exact (Real.arctan_lt_pi_div_two _).le

lemma kernel_sum_int {a : ℝ} (ha : 0 < a) (s : Finset ℤ) :
    ∑ k ∈ s, 1 / (1 + a * (k : ℝ) ^ 2) ≤ 1 + π / √a := by
  set f : ℤ → ℝ := fun k => 1 / (1 + a * (k : ℝ) ^ 2) with hf
  have hnn : ∀ k, 0 ≤ f k := fun k => by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ∈ s, k.natAbs ≤ N :=
    ⟨s.sup Int.natAbs, fun k hk => Finset.le_sup (f := Int.natAbs) hk⟩
  have hsub : s ⊆ Finset.Icc (-(N : ℤ)) N := fun k hk => by
    have := hN k hk; rw [Finset.mem_Icc]; omega
  have heven : f.Even := fun k => by simp [hf]
  calc ∑ k ∈ s, f k ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _
    _ = 2 • ∑ m ∈ Finset.range (N + 1), f m - f 0 := Finset.sum_Icc_of_even_eq_range heven N
    _ = 1 + 2 * ∑ i ∈ Finset.range N, 1 / (1 + a * ((i : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_range_succ']; simp [hf]; ring
    _ ≤ 1 + 2 * (π / 2 / √a) := by gcongr; exact kernel_sum ha N
    _ = _ := by ring

/-- **(iii) Order of the atom under crowding.**  `C_B` (common factor) and `E_{M,B}` (sum of the
idiosyncratic terms) are independent integer variables obeying the two-sided local-limit bounds
(crowd_llt) with constants `0 < c < C`; the lower bounds hold on admissible sets `AC B`, `AE M B`
such that `{k : k ∈ AC B, -Mk ∈ AE M B}` contains `0` and meets every window of `g` consecutive
integers.  Then `P(M·C_B + E = 0) = Θ(max{M⁻¹B^{-1/2}, M^{-1/2}B⁻¹})` with constants free of
`M` and `B`. -/
theorem crowding {Cf : ℕ → Ω → ℤ} {E : ℕ → ℕ → Ω → ℤ} (hCm : ∀ B, Measurable (Cf B))
    (hEm : ∀ M B, Measurable (E M B)) (hind : ∀ M B, IndepFun (Cf B) (E M B) P)
    {c C : ℝ} (hc : 0 < c) (hcC : c < C) {M0 B0 : ℕ} (hM0 : 1 ≤ M0) (hB0 : 1 ≤ B0)
    (AC : ℕ → Set ℤ) (AE : ℕ → ℕ → Set ℤ) {g : ℕ} (hg : 0 < g)
    (hupC : ∀ B, B0 ≤ B → ∀ k, P.real {ω | Cf B ω = k} ≤ C / √B)
    (hupE : ∀ M B, M0 ≤ M → B0 ≤ B → ∀ j : ℤ,
      P.real {ω | E M B ω = j} ≤ C / √(M * B) * (1 + (j : ℝ) ^ 2 / (M * B))⁻¹)
    (hloC : ∀ B, B0 ≤ B → ∀ k ∈ AC B, |(k : ℝ)| ≤ √B → c / √B ≤ P.real {ω | Cf B ω = k})
    (hloE : ∀ M B, M0 ≤ M → B0 ≤ B → ∀ j ∈ AE M B, |(j : ℝ)| ≤ √(M * B) →
      c / √(M * B) ≤ P.real {ω | E M B ω = j})
    (hK0 : ∀ M B, M0 ≤ M → B0 ≤ B → (0 : ℤ) ∈ AC B ∧ (0 : ℤ) ∈ AE M B)
    (hgap : ∀ M B, M0 ≤ M → B0 ≤ B → ∀ x : ℤ, ∃ k, x ≤ k ∧ k < x + g ∧ k ∈ AC B ∧
      -(M : ℤ) * k ∈ AE M B) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ M B : ℕ, M0 ≤ M → B0 ≤ B →
      c₁ * max (1 / (M * √B)) (1 / (√M * B)) ≤ P.real {ω | M * Cf B ω + E M B ω = 0} ∧
      P.real {ω | M * Cf B ω + E M B ω = 0} ≤ c₂ * max (1 / (M * √B)) (1 / (√M * B)) := by
  have hC : 0 < C := hc.trans hcC
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨c ^ 2 / (4 * g), C ^ 2 * (1 + π), by positivity, by positivity, fun M B hM hB => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0.trans hM
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB0.trans hB
  set m := √(M : ℝ) with hm
  set b := √(B : ℝ) with hb
  have hm1 : 1 ≤ m := by rw [hm]; simpa using Real.sqrt_le_sqrt hM1
  have hb1 : 1 ≤ b := by rw [hb]; simpa using Real.sqrt_le_sqrt hB1
  have hmm : (M : ℝ) = m * m := (Real.mul_self_sqrt (by linarith)).symm
  have hbb : (B : ℝ) = b * b := (Real.mul_self_sqrt (by linarith)).symm
  have hmb : √((M : ℝ) * B) = m * b := Real.sqrt_mul (by linarith) _
  have hMZ : (M : ℤ) ≠ 0 := by have := hM0.trans hM; omega
  -- the two orders, written with `R = √(B/M) = b/m`
  set R := b / m with hR
  have hR0 : 0 < R := by positivity
  set T := 1 / (m * b * b) with hT
  have hT0 : 0 < T := by positivity
  have o1 : 1 / ((M : ℝ) * b) = T * R := by rw [hmm, hT, hR]; field_simp
  have o2 : 1 / (m * (B : ℝ)) = T := by rw [hbb, hT, mul_assoc]
  rw [o1, o2]
  have hmax1 : max (T * R) T ≤ T * (1 + R) := by
    apply max_le <;> nlinarith [mul_pos hT0 hR0]
  have hmax2 : T * (1 + R) ≤ 2 * max (T * R) T := by
    linarith [le_max_left (T * R) T, le_max_right (T * R) T]
  -- decomposition over the value of `C_B`
  set A : ℤ → Set Ω := fun k => {ω | Cf B ω = k} ∩ {ω | E M B ω = -(M : ℤ) * k} with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k =>
    (hCm B (measurableSet_singleton k)).inter (hEm M B (measurableSet_singleton _))
  have hAd : Pairwise (Function.onFun Disjoint A) := fun i j hij => by
    refine disjoint_left.2 fun ω h1 h2 => hij ?_
    exact (h1.1 : Cf B ω = i).symm.trans h2.1
  have hset : {ω | M * Cf B ω + E M B ω = 0} = ⋃ k, A k := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, hA, mem_inter_iff]
    constructor
    · intro h; exact ⟨Cf B ω, rfl, by linarith⟩
    · rintro ⟨k, h1, h2⟩; rw [h1, h2]; ring
  have hAP : ∀ k, P.real (A k) = P.real {ω | Cf B ω = k} * P.real {ω | E M B ω = -(M : ℤ) * k} :=
    fun k => by
      have := (hind M B).measure_inter_preimage_eq_mul {k} {-(M : ℤ) * k}
        (measurableSet_singleton _) (measurableSet_singleton _)
      simp only [measureReal_def, ← ENNReal.toReal_mul]
      exact congrArg ENNReal.toReal this
  have hfin : ∀ s : Finset ℤ, P.real (⋃ k ∈ s, A k) = ∑ k ∈ s, P.real (A k) := fun s =>
    measureReal_biUnion_finset (fun i _ j _ hij => hAd hij) fun k _ => hAm k
  constructor
  · -- lower bound
    choose κ hκ1 hκ2 hκ3 hκ4 using hgap M B hM hB
    have hcell : ∀ k : ℤ, |(k : ℝ)| ≤ R → k ∈ AC B → -(M : ℤ) * k ∈ AE M B →
        c ^ 2 * T ≤ P.real (A k) := by
      intro k hk h1 h2
      have hkb : |(k : ℝ)| ≤ b := hk.trans (div_le_self (by positivity) hm1)
      have hkE : |((-(M : ℤ) * k : ℤ) : ℝ)| ≤ √((M : ℝ) * B) := by
        push_cast
        rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ M), hmb]
        calc _ ≤ (M : ℝ) * R := by gcongr
          _ = m * b := by rw [hmm, hR]; field_simp
      have a1 := hloC B hB k h1 hkb
      have a2 := hloE M B hM hB _ h2 hkE
      rw [hAP]
      calc c ^ 2 * T = c / b * (c / √((M : ℝ) * B)) := by rw [hmb, hT]; field_simp
        _ ≤ _ := by gcongr
    have hcount : ∃ s : Finset ℤ, (∀ k ∈ s, |(k : ℝ)| ≤ R ∧ k ∈ AC B ∧ -(M : ℤ) * k ∈ AE M B) ∧
        (1 + R) / (4 * g) ≤ s.card := by
      have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
      by_cases hRg : R < g
      · refine ⟨{0}, ?_, ?_⟩
        · intro k hk
          rw [Finset.mem_singleton] at hk; subst hk
          exact ⟨by simpa using hR0.le, (hK0 M B hM hB).1, by simpa using (hK0 M B hM hB).2⟩
        · simp only [Finset.card_singleton, Nat.cast_one]
          rw [div_le_one (by positivity)]; linarith
      · push Not at hRg
        set J := ⌊R / g⌋₊
        have hJ1 : (J : ℝ) ≤ R / g := Nat.floor_le (by positivity)
        have hJ2 : R / g < J + 1 := Nat.lt_floor_add_one _
        have hJ3 : (1 : ℝ) ≤ J := by
          have : 1 ≤ J := Nat.one_le_floor_iff _ |>.2 ((one_le_div hg').2 hRg)
          exact_mod_cast this
        have hinj : Function.Injective fun j : ℕ => κ ((j : ℤ) * g) := by
          intro i j hij
          simp only at hij
          have a1 := hκ1 ((i : ℤ) * g); have a2 := hκ2 ((i : ℤ) * g)
          have a3 := hκ1 ((j : ℤ) * g); have a4 := hκ2 ((j : ℤ) * g)
          rw [hij] at a1 a2
          have hgz : (0 : ℤ) < g := by exact_mod_cast hg
          have h5 : (i : ℤ) < j + 1 := by nlinarith
          have h6 : (j : ℤ) < i + 1 := by nlinarith
          omega
        refine ⟨(Finset.range J).image fun j : ℕ => κ ((j : ℤ) * g), ?_, ?_⟩
        · intro k hk
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
          refine ⟨?_, hκ3 _, hκ4 _⟩
          have a1 : (((j : ℤ) * g : ℤ) : ℝ) ≤ κ ((j : ℤ) * g) := by exact_mod_cast hκ1 _
          have a2 : (κ ((j : ℤ) * g) : ℝ) < (((j : ℤ) * g + g : ℤ) : ℝ) := by exact_mod_cast hκ2 _
          push_cast at a1 a2
          have hj' : (j : ℝ) + 1 ≤ J := by exact_mod_cast Finset.mem_range.1 hj
          have h0 : (0 : ℝ) ≤ j * g := by positivity
          rw [abs_of_nonneg (h0.trans a1)]
          have : ((j : ℝ) + 1) * g ≤ R := by
            calc _ ≤ (J : ℝ) * g := by gcongr
              _ ≤ R / g * g := by gcongr
              _ = R := by field_simp
          linarith
        · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
          have h7 : (1 + R) / (4 * g) = (1 / g + R / g) / 4 := by field_simp
          have h8 : (1 : ℝ) / g ≤ 1 := by rw [div_le_one hg']; exact hg1
          rw [h7]; linarith
    obtain ⟨s, hs, hcard⟩ := hcount
    calc c ^ 2 / (4 * g) * max (T * R) T ≤ c ^ 2 / (4 * g) * (T * (1 + R)) := by gcongr
      _ = (1 + R) / (4 * g) * (c ^ 2 * T) := by ring
      _ ≤ s.card * (c ^ 2 * T) := by gcongr
      _ = ∑ _k ∈ s, c ^ 2 * T := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ s, P.real (A k) :=
          Finset.sum_le_sum fun k hk => hcell k (hs k hk).1 (hs k hk).2.1 (hs k hk).2.2
      _ = P.real (⋃ k ∈ s, A k) := (hfin s).symm
      _ ≤ _ := by rw [hset]; exact measureReal_mono (iUnion₂_subset fun k _ => subset_iUnion A k)
  · -- upper bound
    have hcell : ∀ k : ℤ, P.real (A k) ≤ C ^ 2 * T * (1 / (1 + (m / b) ^ 2 * (k : ℝ) ^ 2)) := by
      intro k
      have a1 := hupC B hB k
      have a2 := hupE M B hM hB (-(M : ℤ) * k)
      rw [hAP]
      have e : (1 + (((-(M : ℤ) * k : ℤ) : ℝ)) ^ 2 / (M * B)) = 1 + (m / b) ^ 2 * (k : ℝ) ^ 2 := by
        push_cast; rw [hmm, hbb]; field_simp
      rw [e] at a2
      calc _ ≤ C / b * (C / √((M : ℝ) * B) * (1 + (m / b) ^ 2 * (k : ℝ) ^ 2)⁻¹) := by gcongr
        _ = _ := by rw [hmb, hT]; field_simp
    have hsum : ∀ s : Finset ℤ, ∑ k ∈ s, P.real (A k) ≤ C ^ 2 * T * (1 + π * R) := fun s => by
      calc _ ≤ ∑ k ∈ s, C ^ 2 * T * (1 / (1 + (m / b) ^ 2 * (k : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun k _ => hcell k
        _ = C ^ 2 * T * ∑ k ∈ s, 1 / (1 + (m / b) ^ 2 * (k : ℝ) ^ 2) := by rw [Finset.mul_sum]
        _ ≤ C ^ 2 * T * (1 + π / √((m / b) ^ 2)) := by
            gcongr; exact kernel_sum_int (by positivity) s
        _ = _ := by rw [Real.sqrt_sq (by positivity), hR]; congr 2; field_simp
    have hbig : P.real {ω | M * Cf B ω + E M B ω = 0} ≤ C ^ 2 * T * (1 + π * R) := by
      rw [hset, measureReal_def, measure_iUnion hAd hAm]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      have : ∑ k ∈ s, P (A k) = ENNReal.ofReal (∑ k ∈ s, P.real (A k)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
        exact Finset.sum_congr rfl fun k _ => (ofReal_measureReal (measure_ne_top _ _)).symm
      rw [this]; exact ENNReal.ofReal_le_ofReal (hsum s)
    refine hbig.trans ?_
    calc C ^ 2 * T * (1 + π * R) = C ^ 2 * (T + π * (T * R)) := by ring
      _ ≤ C ^ 2 * (max (T * R) T + π * max (T * R) T) := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_left _ _
      _ = _ := by ring

/-- Which term wins: `M⁻¹B^{-1/2}` when `M ≤ B`, `M^{-1/2}B⁻¹` when `B ≤ M`; and `M⁻¹B^{-1/2}`
up to the factor `√κ` when `M ≤ κB`, `κ ≥ 1`. -/
theorem crowding_regimes {M B : ℝ} (hM : 0 < M) (hB : 0 < B) :
    (M ≤ B → max (1 / (M * √B)) (1 / (√M * B)) = 1 / (M * √B)) ∧
    (B ≤ M → max (1 / (M * √B)) (1 / (√M * B)) = 1 / (√M * B)) ∧
    (∀ κ, 1 ≤ κ → M ≤ κ * B → 1 / (M * √B) ≤ max (1 / (M * √B)) (1 / (√M * B)) ∧
      max (1 / (M * √B)) (1 / (√M * B)) ≤ √κ * (1 / (M * √B))) := by
  have hm := Real.sqrt_pos.2 hM
  have hb := Real.sqrt_pos.2 hB
  have e1 : 1 / (√M * B) = √M / √B * (1 / (M * √B)) := by
    have a : B = √B * √B := (Real.mul_self_sqrt hB.le).symm
    have b : M = √M * √M := (Real.mul_self_sqrt hM.le).symm
    have a' : 1 / (√M * B) = 1 / (√M * (√B * √B)) := by rw [← a]
    have b' : 1 / (M * √B) = 1 / (√M * √M * √B) := by rw [← b]
    rw [a', b']; field_simp
  have hp : 0 < 1 / (M * √B) := by positivity
  refine ⟨fun h => max_eq_left ?_, fun h => max_eq_right ?_, fun κ hκ h => ⟨le_max_left _ _, ?_⟩⟩
  · rw [e1]
    have : √M / √B ≤ 1 := (div_le_one hb).2 (Real.sqrt_le_sqrt h)
    nlinarith
  · rw [e1]
    have : 1 ≤ √M / √B := (one_le_div hb).2 (Real.sqrt_le_sqrt h)
    nlinarith
  · have h1 : 1 ≤ √κ := by simpa using Real.sqrt_le_sqrt hκ
    have h2 : √M / √B ≤ √κ := by
      rw [div_le_iff₀ hb, ← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt h
    apply max_le
    · nlinarith
    · rw [e1]; gcongr

end V77Crowding
