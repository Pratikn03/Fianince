import Mathlib

/-!
# Supplement S11: volume tiers (prop:wid_tiers)

`Sched` is a schedule with rates `r 0 > r 1 > … > r n` from thresholds `0 = θ 0 < … < θ n`.
`rate` is the rate in force at volume `X` (`rate_eq`), `Tm` the bill with marginal tiers
(`Tm_integral`) and `Ta X = rate X * X` the bill with all-units tiers, which drops by `J i` at a
threshold (`Ta_eq`).

* (i) `own_volume`, `own_marginal`, `own_allunits`, `own_unbounded`, `small_trade`.
* (ii) `patience` (any concave Lipschitz bill), `patience_tiers`, `rβ_antitone`, `rβ_zero`, `rβ_one`,
  `rβ_example`.  The proof of sufficiency is not the printed one: it verifies that
  `max(0, value of trading at full speed from here on)` bounds the value of every plan.
* (iii) `status_marginal`, `status_allunits`, `status_own_bill`, `all_sizes_iff`,
  `all_sizes_marginal`, `all_sizes_allunits`, `own_bill_locks`, `normal_example`.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace V77Tiers

structure Sched where
  n : ℕ
  r : ℕ → ℝ
  θ : ℕ → ℝ
  r_lt : ∀ i < n, r (i + 1) < r i
  θ_zero : θ 0 = 0
  θ_lt : ∀ i < n, θ i < θ (i + 1)

namespace Sched
variable (S : Sched)

/-- Rate in force at volume `X`. -/
noncomputable def rate (X : ℝ) : ℝ :=
  S.r S.n + ∑ i ∈ Finset.range S.n, (S.r i - S.r (i + 1)) * if X < S.θ (i + 1) then 1 else 0

/-- Bill with marginal tiers. -/
noncomputable def Tm (X : ℝ) : ℝ :=
  S.r S.n * X + ∑ i ∈ Finset.range S.n, (S.r i - S.r (i + 1)) * min X (S.θ (i + 1))

/-- Bill with all-units tiers. -/
noncomputable def Ta (X : ℝ) : ℝ := S.rate X * X

/-- Drop of the all-units bill at the threshold `θ (i+1)`. -/
noncomputable def J (i : ℕ) : ℝ := (S.r i - S.r (i + 1)) * S.θ (i + 1)

variable {S}

lemma θ_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S.n) : S.θ i ≤ S.θ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (S.θ_lt j (by omega)).le

lemma θ_pos {i : ℕ} (hi : i < S.n) : 0 < S.θ (i + 1) := by
  have h1 := S.θ_lt i hi
  have h2 := θ_mono (S := S) (Nat.zero_le i) hi.le
  rw [S.θ_zero] at h2; linarith

lemma Δ_pos {i : ℕ} (hi : i < S.n) : 0 < S.r i - S.r (i + 1) := sub_pos.2 (S.r_lt i hi)

lemma J_pos {i : ℕ} (hi : i < S.n) : 0 < S.J i := mul_pos (Δ_pos hi) (θ_pos hi)

lemma tele (r : ℕ → ℝ) {k m : ℕ} (hkm : k ≤ m) :
    ∑ i ∈ Finset.range m, (r i - r (i + 1)) * (if k ≤ i then (1 : ℝ) else 0) = r k - r m := by
  induction m, hkm using Nat.le_induction with
  | base =>
    rw [sub_self]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [ite_eq_right (by have := Finset.mem_range.1 hi; omega), mul_zero]
  | succ m hkm ih => rw [Finset.sum_range_succ, ih, ite_eq_left hkm]; ring

/-- In the tier from `θ k` to `θ (k+1)` (the last tier has no upper end) the rate is `r k`. -/
theorem rate_eq {k : ℕ} (hk : k ≤ S.n) {X : ℝ} (h1 : k = 0 ∨ S.θ k ≤ X)
    (h2 : k = S.n ∨ X < S.θ (k + 1)) : S.rate X = S.r k := by
  have h : ∀ i ∈ Finset.range S.n, (S.r i - S.r (i + 1)) * (if X < S.θ (i + 1) then (1 : ℝ) else 0) =
      (S.r i - S.r (i + 1)) * (if k ≤ i then (1 : ℝ) else 0) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    congr 1
    refine if_congr ?_ rfl rfl
    constructor
    · intro hX
      by_contra hc
      rcases h1 with h | h
      · omega
      · have := θ_mono (S := S) (by omega : i + 1 ≤ k) hk
        linarith
    · intro hki
      rcases h2 with h | h
      · omega
      · exact h.trans_le (θ_mono (S := S) (by omega) (by omega))
  rw [rate, Finset.sum_congr rfl h, tele _ hk]; ring

lemma rate_ge (X : ℝ) : S.r S.n ≤ S.rate X := by
  unfold rate
  have : 0 ≤ ∑ i ∈ Finset.range S.n, (S.r i - S.r (i + 1)) * (if X < S.θ (i + 1) then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (Δ_pos (Finset.mem_range.1 hi)).le (by split_ifs <;> norm_num)
  linarith

lemma rate_le (X : ℝ) : S.rate X ≤ S.r 0 := by
  have h := tele S.r (Nat.zero_le S.n)
  have h2 : ∑ i ∈ Finset.range S.n, (S.r i - S.r (i + 1)) * (if X < S.θ (i + 1) then (1 : ℝ) else 0) ≤
      ∑ i ∈ Finset.range S.n, (S.r i - S.r (i + 1)) * (if 0 ≤ i then (1 : ℝ) else 0) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (by simp; split_ifs <;> norm_num)
      (Δ_pos (Finset.mem_range.1 hi)).le
  unfold rate; linarith

lemma rate_anti : Antitone S.rate := fun X Y h => by
  unfold rate
  gcongr with i hi
  · exact (Δ_pos (Finset.mem_range.1 hi)).le
  · split_ifs with a b
    · exact le_rfl
    · exact absurd (h.trans_lt a) b
    · exact zero_le_one
    · exact le_rfl

lemma rate_last {X : ℝ} (hX : S.θ S.n ≤ X) : S.rate X = S.r S.n :=
  rate_eq le_rfl (Or.inr hX) (Or.inl rfl)

lemma rate_meas : Measurable S.rate := S.rate_anti.measurable

/-- `T = T_c - Σ J_i 1{X ≥ θ_i}`. -/
theorem Ta_eq (X : ℝ) : S.Ta X =
    S.Tm X - ∑ i ∈ Finset.range S.n, S.J i * if S.θ (i + 1) ≤ X then 1 else 0 := by
  unfold Ta Tm rate J
  rw [add_mul, Finset.sum_mul, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : X < S.θ (i + 1)
  · rw [ite_eq_left h, ite_eq_right (not_le.2 h), min_eq_left h.le]; ring
  · rw [ite_eq_right h, ite_eq_left (not_lt.1 h), min_eq_right (not_lt.1 h)]; ring

lemma Tm_zero : S.Tm 0 = 0 := by
  unfold Tm
  rw [mul_zero, zero_add]
  exact Finset.sum_eq_zero fun i hi => by
    rw [min_eq_left (θ_pos (Finset.mem_range.1 hi)).le, mul_zero]

/-- The marginal-tier bill is the integral of the rate. -/
theorem Tm_integral {X : ℝ} (hX : 0 ≤ X) : S.Tm X = ∫ z in (0 : ℝ)..X, S.rate z := by
  have h1 : ∀ θ : ℝ, 0 ≤ θ → ∫ z in (0 : ℝ)..X, (if z < θ then (1 : ℝ) else 0) = min X θ := by
    intro θ hθ
    have e : (fun z : ℝ => if z < θ then (1 : ℝ) else 0) = (Iio θ).indicator fun _ => 1 := by
      ext z; simp [indicator_apply]
    rw [intervalIntegral.integral_of_le hX, e, setIntegral_indicator measurableSet_Iio,
      setIntegral_const, smul_eq_mul, mul_one]
    rcases lt_or_ge X θ with h | h
    · have : Ioc 0 X ∩ Iio θ = Ioc 0 X := inter_eq_left.2 fun z hz => hz.2.trans_lt h
      rw [this, min_eq_left h.le]; simp [measureReal_def, hX]
    · have : Ioc 0 X ∩ Iio θ = Ioo 0 θ := by
        ext z; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        exact ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, h'.2.le.trans h⟩, h'.2⟩⟩
      rw [this, min_eq_right h]; simp [measureReal_def, hθ]
  have hi : ∀ θ : ℝ, IntervalIntegrable (fun z : ℝ => if z < θ then (1 : ℝ) else 0) volume 0 X := by
    intro θ
    have : Antitone fun z : ℝ => if z < θ then (1 : ℝ) else 0 := fun a b hab => by
      simp only; split_ifs with p q
      · exact le_rfl
      · exact absurd (hab.trans_lt p) q
      · exact zero_le_one
      · exact le_rfl
    exact this.intervalIntegrable
  unfold rate Tm
  have hS : IntervalIntegrable (fun z : ℝ => ∑ i ∈ Finset.range S.n,
      (S.r i - S.r (i + 1)) * if z < S.θ (i + 1) then (1 : ℝ) else 0) volume 0 X := by
    have := IntervalIntegrable.sum (Finset.range S.n) (f := fun i (z : ℝ) =>
      (S.r i - S.r (i + 1)) * if z < S.θ (i + 1) then (1 : ℝ) else 0)
      fun i _ => (hi _).const_mul _
    convert this using 1
    ext z; simp
  rw [intervalIntegral.integral_add intervalIntegrable_const hS,
    intervalIntegral.integral_finsetSum fun i _ => (hi _).const_mul _]
  simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
  rw [sub_zero, mul_comm X]
  congr 1
  exact Finset.sum_congr rfl fun i hi' => by rw [h1 _ (θ_pos (Finset.mem_range.1 hi')).le]

/-- A Lipschitz constant. -/
noncomputable def L (S : Sched) : ℝ := |S.r S.n| + ∑ i ∈ Finset.range S.n, (S.r i - S.r (i + 1))

lemma L_nonneg : 0 ≤ S.L := add_nonneg (abs_nonneg _)
  (Finset.sum_nonneg fun _ hi => (Δ_pos (Finset.mem_range.1 hi)).le)

lemma Tm_lip (X Y : ℝ) : |S.Tm X - S.Tm Y| ≤ S.L * |X - Y| := by
  have e : S.Tm X - S.Tm Y = S.r S.n * (X - Y) + ∑ i ∈ Finset.range S.n,
      (S.r i - S.r (i + 1)) * (min X (S.θ (i + 1)) - min Y (S.θ (i + 1))) := by
    unfold Tm; simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [e, L, add_mul, Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hΔ := (Δ_pos (Finset.mem_range.1 hi)).le
  rw [abs_mul, abs_of_nonneg hΔ]
  refine mul_le_mul_of_nonneg_left ?_ hΔ
  have := abs_min_sub_min_le_max X (S.θ (i + 1)) Y (S.θ (i + 1))
  simpa using this

lemma Tm_concave : ConcaveOn ℝ (Ici 0) S.Tm := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, Tm]
  have h : ∀ i ∈ Finset.range S.n, a * ((S.r i - S.r (i + 1)) * min x (S.θ (i + 1))) +
      b * ((S.r i - S.r (i + 1)) * min y (S.θ (i + 1))) ≤
      (S.r i - S.r (i + 1)) * min (a * x + b * y) (S.θ (i + 1)) := by
    intro i hi
    have h1 : a * min x (S.θ (i + 1)) + b * min y (S.θ (i + 1)) ≤
        min (a * x + b * y) (S.θ (i + 1)) := by
      refine le_min ?_ ?_
      · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
      · calc _ ≤ a * S.θ (i + 1) + b * S.θ (i + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
                (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
          _ = _ := by rw [← add_mul, hab, one_mul]
    have := mul_le_mul_of_nonneg_left h1 (Δ_pos (Finset.mem_range.1 hi)).le
    linarith
  have := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  linarith

lemma Tm_ge {X : ℝ} (hX : 0 ≤ X) : S.r S.n * X ≤ S.Tm X := by
  have : 0 ≤ ∑ i ∈ Finset.range S.n, (S.r i - S.r (i + 1)) * min X (S.θ (i + 1)) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (Δ_pos (Finset.mem_range.1 hi)).le
      (le_min hX (θ_pos (Finset.mem_range.1 hi)).le)
  unfold Tm; linarith

lemma Tm_last {X : ℝ} (hX : S.θ S.n ≤ X) :
    S.Tm X = S.r S.n * X + ∑ i ∈ Finset.range S.n, S.J i := by
  unfold Tm J
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [min_eq_right ((θ_mono (S := S) (Finset.mem_range.1 hi) le_rfl).trans hX)]

/-! ## (i) -/

/-- **prop:wid_tiers (i)**.  `Pr`: gross profits as functions of volume, at most `ḡ X` on the volumes
`A` within reach, one of them equal to `ḡ X`. -/
theorem own_volume {T : ℝ → ℝ} {g : ℝ} {A : Set ℝ} {Pr : Set (ℝ → ℝ)}
    (hP : ∀ p ∈ Pr, ∀ X ∈ A, p X ≤ g * X) (hrich : (fun X => g * X) ∈ Pr) :
    (∀ p ∈ Pr, ∀ X ∈ A, p X - T X ≤ 0) ↔ ∀ X ∈ A, g * X ≤ T X :=
  ⟨fun h X hX => by have := h _ hrich X hX; linarith,
    fun h p hp X hX => by linarith [hP p hp X hX, h X hX]⟩

/-- Marginal tiers, capacity `B`. -/
theorem own_marginal {g B : ℝ} (hB : 0 < B) :
    (∀ X ∈ Ioc 0 B, g * X ≤ S.Tm X) ↔ g ≤ S.Tm B / B := by
  rw [le_div_iff₀ hB]
  refine ⟨fun h => h B ⟨hB, le_rfl⟩, fun h X hX => ?_⟩
  have h1 := S.Tm_concave.2 (mem_Ici.2 hB.le) (mem_Ici.2 le_rfl) (div_pos hX.1 hB).le
    (sub_nonneg.2 ((div_le_one hB).2 hX.2)) (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero, Tm_zero] at h1
  rw [div_mul_cancel₀ _ hB.ne'] at h1
  calc g * X = X / B * (g * B) := by field_simp
    _ ≤ X / B * S.Tm B := mul_le_mul_of_nonneg_left h (div_pos hX.1 hB).le
    _ ≤ _ := h1

/-- All-units tiers, capacity `B`. -/
theorem own_allunits {g B : ℝ} (hB : 0 < B) :
    (∀ X ∈ Ioc 0 B, g * X ≤ S.Ta X) ↔ g ≤ S.rate B := by
  constructor
  · intro h
    exact le_of_mul_le_mul_right (h B ⟨hB, le_rfl⟩) hB
  · intro h X hX
    exact mul_le_mul_of_nonneg_right (h.trans (S.rate_anti hX.2)) hX.1.le

lemma θn_nonneg : 0 ≤ S.θ S.n := by
  have := θ_mono (S := S) (Nat.zero_le S.n) le_rfl
  rwa [S.θ_zero] at this

/-- Unlimited capacity: `r_n ≥ ḡ` for both kinds of tier. -/
theorem own_unbounded {g : ℝ} :
    ((∀ X ∈ Ioi 0, g * X ≤ S.Tm X) ↔ g ≤ S.r S.n) ∧
      ((∀ X ∈ Ioi 0, g * X ≤ S.Ta X) ↔ g ≤ S.r S.n) := by
  have h0 := S.θn_nonneg
  constructor
  · constructor
    · intro h
      by_contra hc
      push Not at hc
      set C := ∑ i ∈ Finset.range S.n, S.J i
      have hC : 0 ≤ C := Finset.sum_nonneg fun i hi => (J_pos (Finset.mem_range.1 hi)).le
      set X := S.θ S.n + (C + 1) / (g - S.r S.n) with hX
      have hd : 0 < g - S.r S.n := by linarith
      have hq : 0 < (C + 1) / (g - S.r S.n) := by positivity
      have h1 := h X (mem_Ioi.2 (by linarith))
      rw [Tm_last (by linarith)] at h1
      have h2 : (g - S.r S.n) * ((C + 1) / (g - S.r S.n)) = C + 1 := by field_simp
      nlinarith [mul_nonneg hd.le h0]
    · intro h X hX
      exact (mul_le_mul_of_nonneg_right h (le_of_lt hX)).trans (Tm_ge (le_of_lt hX))
  · constructor
    · intro h
      have h1 := h (S.θ S.n + 1) (mem_Ioi.2 (by linarith))
      unfold Ta at h1
      rw [rate_last (by linarith)] at h1
      exact le_of_mul_le_mul_right h1 (by linarith)
    · intro h X hX
      exact mul_le_mul_of_nonneg_right (h.trans (rate_ge X)) (le_of_lt hX)

/-- On small volumes both bills are `r₀ X`, so a small trade fails to pay iff `r₀ ≥ ḡ`. -/
theorem small_trade : ∃ δ > 0, ∀ X ∈ Ioo 0 δ, S.Tm X = S.r 0 * X ∧ S.Ta X = S.r 0 * X ∧
    ∀ g, (g * X ≤ S.Tm X ↔ g ≤ S.r 0) ∧ (g * X ≤ S.Ta X ↔ g ≤ S.r 0) := by
  have key : ∀ X, 0 < X → (S.n = 0 ∨ X < S.θ 1) → S.Tm X = S.r 0 * X ∧ S.Ta X = S.r 0 * X := by
    intro X _ h
    have h1 : S.rate X = S.r 0 := rate_eq (Nat.zero_le _) (Or.inl rfl) (h.imp Eq.symm id)
    refine ⟨?_, by rw [Ta, h1]⟩
    have h2 := Ta_eq (S := S) X
    rw [Ta, h1, Finset.sum_eq_zero, sub_zero] at h2
    · exact h2.symm
    · intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [ite_eq_right, mul_zero]
      rcases h with h | h
      · omega
      · exact not_le.2 (h.trans_le (θ_mono (S := S) (by omega) (by omega)))
  have fin : ∀ X, 0 < X → (S.n = 0 ∨ X < S.θ 1) → S.Tm X = S.r 0 * X ∧ S.Ta X = S.r 0 * X ∧
      ∀ g, (g * X ≤ S.Tm X ↔ g ≤ S.r 0) ∧ (g * X ≤ S.Ta X ↔ g ≤ S.r 0) := by
    intro X hX h
    obtain ⟨a, b⟩ := key X hX h
    exact ⟨a, b, fun g => by rw [a, b]; exact ⟨mul_le_mul_iff_left₀ hX, mul_le_mul_iff_left₀ hX⟩⟩
  rcases Nat.eq_zero_or_pos S.n with h | h
  · exact ⟨1, one_pos, fun X hX => fin X hX.1 (Or.inl h)⟩
  · exact ⟨S.θ 1, θ_pos h, fun X hX => fin X hX.1 (Or.inr hX.2)⟩

end Sched

/-! ## (ii) Patience -/

section Patience

/-- `r_β` for a bill `T` and trades of at most `b` per period. -/
noncomputable def rβ (T : ℝ → ℝ) (b β : ℝ) : ℝ :=
  (1 - β) * ∑' t : ℕ, β ^ t * ((T ((t + 1) * b) - T (t * b)) / b)

/-- Discounted value of the plan `y`: profit `ḡ y_t` less the added bill. -/
noncomputable def value (T : ℝ → ℝ) (g β : ℝ) (y : ℕ → ℝ) : ℝ :=
  ∑' t : ℕ, β ^ t * (g * y t -
    (T (∑ i ∈ Finset.range (t + 1), y i) - T (∑ i ∈ Finset.range t, y i)))

variable {T : ℝ → ℝ} {g b β C : ℝ}

/-- Gain from a full trade at volume `X`. -/
noncomputable def d (T : ℝ → ℝ) (g b X : ℝ) : ℝ := g * b - T (X + b) + T X

/-- Value of trading at full speed from volume `X` on. -/
noncomputable def full (T : ℝ → ℝ) (g b β X : ℝ) : ℝ := ∑' j : ℕ, β ^ j * d T g b (X + j * b)

/-- Its truncation. -/
noncomputable def fullN (T : ℝ → ℝ) (g b β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | N + 1, X => d T g b X + β * fullN T g b β N (X + b)

lemma fullN_eq (N : ℕ) (X : ℝ) :
    fullN T g b β N X = ∑ j ∈ Finset.range N, β ^ j * d T g b (X + j * b) := by
  induction N generalizing X with
  | zero => simp [fullN]
  | succ N ih =>
    rw [fullN, ih, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show X + b + j * b = X + ((j + 1 : ℕ) : ℝ) * b by push_cast; ring]; ring
    · simp

lemma sum_bdd (hβ0 : 0 ≤ β) (hβ1 : β < 1) {a : ℕ → ℝ} {K : ℝ} (h : ∀ j, |a j| ≤ K) :
    Summable fun j => β ^ j * a j := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_right K) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 j)]
  exact mul_le_mul_of_nonneg_left (h j) (pow_nonneg hβ0 j)

lemma d_bdd (hL : ∀ x y, 0 ≤ x → 0 ≤ y → |T x - T y| ≤ C * |x - y|) (hb : 0 ≤ b) {X : ℝ}
    (hX : 0 ≤ X) : |d T g b X| ≤ |g * b| + C * b := by
  have h := hL (X + b) X (by linarith) hX
  rw [add_sub_cancel_left, abs_of_nonneg hb] at h
  have e : d T g b X = g * b - (T (X + b) - T X) := by unfold d; ring
  rw [e]
  exact (abs_sub _ _).trans (by linarith)

lemma full_sum (hL : ∀ x y, 0 ≤ x → 0 ≤ y → |T x - T y| ≤ C * |x - y|) (hb : 0 ≤ b)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {X : ℝ} (hX : 0 ≤ X) :
    Summable fun j : ℕ => β ^ j * d T g b (X + j * b) :=
  sum_bdd hβ0 hβ1 fun j => d_bdd hL hb (by positivity)

lemma full_rec (hL : ∀ x y, 0 ≤ x → 0 ≤ y → |T x - T y| ≤ C * |x - y|) (hb : 0 ≤ b)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {X : ℝ} (hX : 0 ≤ X) :
    full T g b β X = d T g b X + β * full T g b β (X + b) := by
  unfold full
  rw [(full_sum hL hb hβ0 hβ1 hX).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun j => ?_
    rw [show X + b + j * b = X + ((j + 1 : ℕ) : ℝ) * b by push_cast; ring]; ring

lemma fullN_tendsto (hL : ∀ x y, 0 ≤ x → 0 ≤ y → |T x - T y| ≤ C * |x - y|) (hb : 0 ≤ b)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {X : ℝ} (hX : 0 ≤ X) :
    Tendsto (fun N => fullN T g b β N X) atTop (𝓝 (full T g b β X)) := by
  simp only [fullN_eq]
  exact (full_sum hL hb hβ0 hβ1 hX).hasSum.tendsto_sum_nat

/-- Increments of a concave bill fall with volume. -/
lemma d_mono (hc : ConcaveOn ℝ (Ici 0) T) (hb : 0 < b) {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) :
    d T g b X ≤ d T g b Y := by
  have hp : 0 < Y + b - X := by linarith
  set t := b / (Y + b - X) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 0 ≤ 1 - t := by rw [sub_nonneg, ht, div_le_one hp]; linarith
  have htm : t * (Y + b - X) = b := by rw [ht]; field_simp
  have hXm : X ∈ Ici (0 : ℝ) := hX
  have hYm : Y + b ∈ Ici (0 : ℝ) := mem_Ici.2 (by linarith)
  have h1 := hc.2 hXm hYm ht1 ht0 (by ring)
  have h2 := hc.2 hXm hYm ht0 ht1 (by ring)
  simp only [smul_eq_mul] at h1 h2
  rw [show (1 - t) * X + t * (Y + b) = X + b by linear_combination htm] at h1
  rw [show t * X + (1 - t) * (Y + b) = Y by linear_combination -htm] at h2
  unfold d; linarith

lemma d_le_full (hc : ConcaveOn ℝ (Ici 0) T)
    (hL : ∀ x y, 0 ≤ x → 0 ≤ y → |T x - T y| ≤ C * |x - y|) (hb : 0 < b)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {X : ℝ} (hX : 0 ≤ X) : d T g b X ≤ max 0 (full T g b β X) := by
  rcases le_total (d T g b X) 0 with h | h
  · exact h.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have h1 : ∑' j : ℕ, β ^ j * d T g b X ≤ full T g b β X :=
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right _).tsum_le_tsum
      (fun j => mul_le_mul_of_nonneg_left (d_mono hc hb hX (by
        have : 0 ≤ (j : ℝ) * b := by positivity
        linarith)) (pow_nonneg hβ0 j)) (full_sum hL hb.le hβ0 hβ1 hX)
  refine le_trans ?_ h1
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
  have : 1 ≤ (1 - β)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
  nlinarith

lemma convN (hc : ConcaveOn ℝ (Ici 0) T) (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (N : ℕ) :
    ∀ U W, 0 ≤ U → 0 ≤ W → ∀ p q, 0 ≤ p → 0 ≤ q → p + q = 1 →
      β * fullN T g b β N (p * U + q * W) - T (p * U + q * W) ≤
        p * (β * fullN T g b β N U - T U) + q * (β * fullN T g b β N W - T W) := by
  induction N with
  | zero =>
    intro U W hU hW p q hp hq hpq
    have := hc.2 (mem_Ici.2 hU) (mem_Ici.2 hW) hp hq hpq
    simp only [smul_eq_mul] at this
    simp only [fullN]; linarith
  | succ N ih =>
    intro U W hU hW p q hp hq hpq
    have h1 := hc.2 (mem_Ici.2 hU) (mem_Ici.2 hW) hp hq hpq
    have h2 := ih (U + b) (W + b) (by linarith) (by linarith) p q hp hq hpq
    rw [show p * (U + b) + q * (W + b) = p * U + q * W + b by linear_combination b * hpq] at h2
    simp only [smul_eq_mul] at h1
    simp only [fullN, d]
    have h3 := mul_le_mul_of_nonneg_left h2 hβ0
    have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - β)
    have h5 : g * b = p * (g * b) + q * (g * b) := by rw [← add_mul, hpq, one_mul]
    have h6 := congrArg (β * ·) h5
    nlinarith

/-- One period: whatever is traded now, the gain plus the discounted bound is at most the bound. -/
lemma one_step (hc : ConcaveOn ℝ (Ici 0) T)
    (hL : ∀ x y, 0 ≤ x → 0 ≤ y → |T x - T y| ≤ C * |x - y|) (hb : 0 < b)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {X y : ℝ} (hX : 0 ≤ X) (hy0 : 0 ≤ y) (hy : y ≤ b) :
    g * y - (T (X + y) - T X) + β * max 0 (full T g b β (X + y)) ≤ max 0 (full T g b β X) := by
  set Φ := max 0 (full T g b β X) with hΦ
  have hΦ0 : 0 ≤ Φ := le_max_left _ _
  have hΦS : full T g b β X ≤ Φ := le_max_right _ _
  set t := y / b with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 0 ≤ 1 - t := by rw [sub_nonneg, ht, div_le_one hb]; exact hy
  have hty : t * b = y := by rw [ht]; field_simp
  have e : (1 - t) * X + t * (X + b) = X + y := by linear_combination hty
  have hXb : 0 ≤ X + b := by linarith
  have h1 := hc.2 (mem_Ici.2 hX) (mem_Ici.2 hXb) ht1 ht0 (by ring)
  simp only [smul_eq_mul] at h1
  rw [e] at h1
  have hd := d_le_full (g := g) hc hL hb hβ0 hβ1 hX
  rw [← hΦ] at hd
  rcases le_total (full T g b β (X + y)) 0 with h | h
  · rw [max_eq_left h, mul_zero, add_zero]
    have h2 := mul_le_mul_of_nonneg_left hd ht0
    unfold d at h2
    have h3 : t * Φ ≤ Φ := by nlinarith
    have h4 : g * y = t * (g * b) := by rw [← hty]; ring
    nlinarith
  · rw [max_eq_right h]
    have lim : β * full T g b β (X + y) - T (X + y) ≤
        (1 - t) * (β * full T g b β X - T X) + t * (β * full T g b β (X + b) - T (X + b)) := by
      have c1 := ((fullN_tendsto (g := g) hL hb.le hβ0 hβ1 (by linarith : 0 ≤ X + y)).const_mul
        β).sub_const (T (X + y))
      have c2 := ((((fullN_tendsto (g := g) hL hb.le hβ0 hβ1 hX).const_mul β).sub_const
        (T X)).const_mul (1 - t)).add ((((fullN_tendsto (g := g) hL hb.le hβ0 hβ1 hXb).const_mul
          β).sub_const (T (X + b))).const_mul t)
      refine le_of_tendsto_of_tendsto' c1 c2 fun N => ?_
      have := convN (g := g) hc hb.le hβ0 hβ1.le N X (X + b) hX hXb (1 - t) t ht1 ht0 (by ring)
      rwa [e] at this
    have hr := full_rec (g := g) hL hb.le hβ0 hβ1 hX
    unfold d at hr
    have h4 : g * y = t * (g * b) := by rw [← hty]; ring
    have h5 : β * full T g b β X ≤ Φ := by
      calc β * full T g b β X ≤ β * Φ := mul_le_mul_of_nonneg_left hΦS hβ0
        _ ≤ Φ := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 ht1
    have h7 := mul_le_mul_of_nonneg_left hΦS ht0
    have h8 : t * full T g b β X = t * (g * b - T (X + b) + T X) +
        t * (β * full T g b β (X + b)) := by rw [hr]; ring
    nlinarith

lemma plan_sum (hL : ∀ x y, 0 ≤ x → 0 ≤ y → |T x - T y| ≤ C * |x - y|) (hC : 0 ≤ C)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {y : ℕ → ℝ} (hy : ∀ t, y t ∈ Icc 0 b) :
    Summable fun t : ℕ => β ^ t * (g * y t -
      (T (∑ i ∈ Finset.range (t + 1), y i) - T (∑ i ∈ Finset.range t, y i))) := by
  refine sum_bdd (K := |g| * b + C * b) hβ0 hβ1 fun t => ?_
  have h0 : ∀ m, 0 ≤ ∑ i ∈ Finset.range m, y i := fun m => Finset.sum_nonneg fun i _ => (hy i).1
  have h1 := hL _ _ (h0 (t + 1)) (h0 t)
  rw [Finset.sum_range_succ, add_sub_cancel_left, abs_of_nonneg (hy t).1] at h1
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (hy t).1]; exact mul_le_mul_of_nonneg_left (hy t).2 (abs_nonneg g)
  · rw [Finset.sum_range_succ]; exact h1.trans (mul_le_mul_of_nonneg_left (hy t).2 hC)

/-- Every plan is worth at most `max(0, value of full speed)`. -/
theorem value_le (hc : ConcaveOn ℝ (Ici 0) T)
    (hL : ∀ x y, 0 ≤ x → 0 ≤ y → |T x - T y| ≤ C * |x - y|) (hC : 0 ≤ C) (hb : 0 < b)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {y : ℕ → ℝ} (hy : ∀ t, y t ∈ Icc 0 b) :
    value T g β y ≤ max 0 (full T g b β 0) := by
  have h0 : ∀ m, 0 ≤ ∑ i ∈ Finset.range m, y i := fun m => Finset.sum_nonneg fun i _ => (hy i).1
  have fin : ∀ H : ℕ, ∑ t ∈ Finset.range H, β ^ t * (g * y t -
      (T (∑ i ∈ Finset.range (t + 1), y i) - T (∑ i ∈ Finset.range t, y i))) +
      β ^ H * max 0 (full T g b β (∑ i ∈ Finset.range H, y i)) ≤ max 0 (full T g b β 0) := by
    intro H
    induction H with
    | zero => simp
    | succ H ih =>
      refine le_trans ?_ ih
      rw [Finset.sum_range_succ, add_assoc]
      have h1 := one_step (g := g) hc hL hb hβ0 hβ1 (h0 H) (hy H).1 (hy H).2
      rw [← Finset.sum_range_succ] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hβ0 H)
      have h3 : β ^ (H + 1) = β ^ H * β := pow_succ _ _
      rw [h3]
      nlinarith
  refine le_of_tendsto' (plan_sum hL hC hβ0 hβ1 hy).hasSum.tendsto_sum_nat fun H => ?_
  have h2 : 0 ≤ β ^ H * max 0 (full T g b β (∑ i ∈ Finset.range H, y i)) :=
    mul_nonneg (pow_nonneg hβ0 H) (le_max_left _ _)
  linarith [fin H]

lemma inc_sum (hL : ∀ x y, 0 ≤ x → 0 ≤ y → |T x - T y| ≤ C * |x - y|) (hb : 0 < b)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Summable fun t : ℕ => β ^ t * ((T ((t + 1) * b) - T (t * b)) / b) := by
  refine sum_bdd (K := C) hβ0 hβ1 fun t => ?_
  have h := hL ((t + 1) * b) (t * b) (by positivity) (by positivity)
  rw [show ((t : ℝ) + 1) * b - t * b = b by ring, abs_of_pos hb] at h
  rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; exact h

/-- Trading at full speed from zero earns `b (ḡ - r_β)/(1-β)`. -/
theorem full_zero (hL : ∀ x y, 0 ≤ x → 0 ≤ y → |T x - T y| ≤ C * |x - y|) (hb : 0 < b)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) : full T g b β 0 = b * (g - rβ T b β) / (1 - β) := by
  have hne : 1 - β ≠ 0 := by linarith
  have e : ∀ j : ℕ, β ^ j * d T g b (0 + j * b) =
      β ^ j * (g * b) - b * (β ^ j * ((T ((j + 1) * b) - T (j * b)) / b)) := fun j => by
    unfold d
    rw [show (0 : ℝ) + j * b + b = (j + 1) * b by ring, zero_add]; field_simp; ring
  unfold full rβ
  rw [tsum_congr e, ((summable_geometric_of_lt_one hβ0 hβ1).mul_right _).tsum_sub
    ((inc_sum hL hb hβ0 hβ1).mul_left b), tsum_mul_right, tsum_mul_left,
    tsum_geometric_of_lt_one hβ0 hβ1]
  field_simp

/-- **prop:wid_tiers (ii)** for any concave Lipschitz bill with trades in `[0, b]` per period:
no plan has positive value iff `ḡ ≤ r_β`. -/
theorem patience (hc : ConcaveOn ℝ (Ici 0) T)
    (hL : ∀ x y, 0 ≤ x → 0 ≤ y → |T x - T y| ≤ C * |x - y|) (hC : 0 ≤ C) (hb : 0 < b)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ y : ℕ → ℝ, (∀ t, y t ∈ Icc 0 b) → value T g β y ≤ 0) ↔ g ≤ rβ T b β := by
  have h1β : 0 < 1 - β := by linarith
  have hf := full_zero (g := g) hL hb hβ0 hβ1
  constructor
  · intro h
    have h1 := h (fun _ => b) fun _ => ⟨hb.le, le_rfl⟩
    have h2 : value T g β (fun _ => b) = full T g b β 0 := by
      unfold value full d
      refine tsum_congr fun t => ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rw [show (0 : ℝ) + t * b + b = (t + 1) * b by ring, zero_add]; ring
    rw [h2, hf] at h1
    by_contra hlt
    push Not at hlt
    exact absurd h1 (not_le.2 (div_pos (mul_pos hb (by linarith)) h1β))
  · intro h y hy
    refine (value_le (g := g) hc hL hC hb hβ0 hβ1 hy).trans (max_le le_rfl ?_)
    rw [hf]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith)) h1β.le

/-- If `c` is constant from `K` on, its discounted average is a polynomial in `β`. -/
lemma avg_poly (K : ℕ) : ∀ (c : ℕ → ℝ) (_ : ∀ t, K ≤ t → c t = c K), ∀ β : ℝ, 0 ≤ β → β < 1 →
    (1 - β) * ∑' t : ℕ, β ^ t * c t =
      c 0 - ∑ t ∈ Finset.range K, β ^ (t + 1) * (c t - c (t + 1)) := by
  induction K with
  | zero =>
    intro c h β h0 h1
    have hne : 1 - β ≠ 0 := by linarith
    rw [tsum_congr fun t => by rw [h t (Nat.zero_le t)], tsum_mul_right,
      tsum_geometric_of_lt_one h0 h1]
    simp [hne]
  | succ K ih =>
    intro c h β h0 h1
    have h2 := ih (fun t => c (t + 1)) (fun t ht => h (t + 1) (by omega)) β h0 h1
    have hs : Summable fun t : ℕ => β ^ t * c t := by
      rw [← summable_nat_add_iff (K + 1)]
      refine ((summable_geometric_of_lt_one h0 h1).mul_right (β ^ (K + 1) * c (K + 1))).congr
        fun t => ?_
      rw [h (t + (K + 1)) (by omega)]; ring
    rw [hs.tsum_eq_zero_add, Finset.sum_range_succ']
    have e : ∑' t : ℕ, β ^ (t + 1) * c (t + 1) = β * ∑' t : ℕ, β ^ t * c (t + 1) := by
      rw [← tsum_mul_left]; exact tsum_congr fun t => by ring
    have e2 : ∑ t ∈ Finset.range K, β ^ (t + 1 + 1) * (c (t + 1) - c (t + 1 + 1)) =
        β * ∑ t ∈ Finset.range K, β ^ (t + 1) * (c (t + 1) - c (t + 1 + 1)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [e, e2]
    simp only [pow_zero, one_mul, zero_add, pow_one]
    linear_combination β * h2

end Patience

section PatienceTiers
variable {S : Sched} {b : ℝ}

/-- Average rate on the `t`-th full trade. -/
noncomputable def c (S : Sched) (b : ℝ) (t : ℕ) : ℝ := (S.Tm ((t + 1) * b) - S.Tm (t * b)) / b

/-- **prop:wid_tiers (ii)** for marginal tiers. -/
theorem patience_tiers {g β : ℝ} (hb : 0 < b) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ y : ℕ → ℝ, (∀ t, y t ∈ Icc 0 b) → value S.Tm g β y ≤ 0) ↔ g ≤ rβ S.Tm b β :=
  patience S.Tm_concave (fun x y _ _ => S.Tm_lip x y) S.L_nonneg hb hβ0 hβ1

lemma c_anti (hb : 0 < b) (t : ℕ) : c S b (t + 1) ≤ c S b t := by
  have := d_mono (g := 0) S.Tm_concave hb (by positivity : 0 ≤ (t : ℝ) * b)
    (by nlinarith : (t : ℝ) * b ≤ (t + 1) * b)
  unfold d at this
  unfold c
  push_cast
  refine div_le_div_of_nonneg_right ?_ hb.le
  rw [show ((t : ℝ) + 1 + 1) * b = (t + 1) * b + b by ring]
  rw [show ((t : ℝ) + 1) * b = t * b + b by ring] at *
  linarith

lemma c_last (hb : 0 < b) {t : ℕ} (ht : S.θ S.n ≤ t * b) : c S b t = S.r S.n := by
  unfold c
  rw [Sched.Tm_last ht, Sched.Tm_last (by nlinarith)]
  field_simp; ring

lemma exK (S : Sched) (hb : 0 < b) : ∃ K : ℕ, S.θ S.n ≤ K * b := by
  obtain ⟨K, hK⟩ := exists_nat_ge (S.θ S.n / b)
  exact ⟨K, (div_le_iff₀ hb).1 hK⟩

lemma rβ_poly (hb : 0 < b) {K : ℕ} (hK : S.θ S.n ≤ K * b) {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) :
    rβ S.Tm b β =
      c S b 0 - ∑ t ∈ Finset.range K, β ^ (t + 1) * (c S b t - c S b (t + 1)) := by
  refine avg_poly K (c S b) (fun t ht => ?_) β h0 h1
  rw [c_last hb hK, c_last hb (hK.trans (by
    have : (K : ℝ) ≤ t := by exact_mod_cast ht
    exact mul_le_mul_of_nonneg_right this hb.le))]

/-- `r_β` is nonincreasing in `β`. -/
theorem rβ_antitone (hb : 0 < b) : AntitoneOn (rβ S.Tm b) (Ico 0 1) := by
  intro β hβ β' hβ' h
  obtain ⟨K, hK⟩ := exK S hb
  rw [rβ_poly hb hK hβ.1 hβ.2, rβ_poly hb hK hβ'.1 hβ'.2]
  refine sub_le_sub_left (Finset.sum_le_sum fun t _ => ?_) _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ.1 h _) (sub_nonneg.2 (c_anti hb t))

/-- `r_β → T(b)/b` as `β ↓ 0`. -/
theorem rβ_zero (hb : 0 < b) : Tendsto (rβ S.Tm b) (𝓝[>] 0) (𝓝 (S.Tm b / b)) := by
  obtain ⟨K, hK⟩ := exK S hb
  have hc : Continuous fun β : ℝ => c S b 0 -
      ∑ t ∈ Finset.range K, β ^ (t + 1) * (c S b t - c S b (t + 1)) := by fun_prop
  have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have e : c S b 0 - ∑ t ∈ Finset.range K, (0 : ℝ) ^ (t + 1) * (c S b t - c S b (t + 1)) =
      S.Tm b / b := by
    simp [c, Sched.Tm_zero]
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with β hβ using (rβ_poly hb hK hβ.1.le hβ.2).symm

/-- `r_β → r_n` as `β ↑ 1`. -/
theorem rβ_one (hb : 0 < b) : Tendsto (rβ S.Tm b) (𝓝[<] 1) (𝓝 (S.r S.n)) := by
  obtain ⟨K, hK⟩ := exK S hb
  have hc : Continuous fun β : ℝ => c S b 0 -
      ∑ t ∈ Finset.range K, β ^ (t + 1) * (c S b t - c S b (t + 1)) := by fun_prop
  have h1 := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have e : c S b 0 - ∑ t ∈ Finset.range K, (1 : ℝ) ^ (t + 1) * (c S b t - c S b (t + 1)) =
      S.r S.n := by
    simp only [one_pow, one_mul]
    rw [Finset.sum_range_sub', c_last hb hK]; ring
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with β hβ using (rβ_poly hb hK hβ.1.le hβ.2).symm

/-- Rates `3, 2, 1` from `0, 2, 5`. -/
noncomputable def ex321 : Sched where
  n := 2
  r := fun i => 3 - i
  θ := fun i => if i = 0 then 0 else if i = 1 then 2 else 5
  r_lt := fun i _ => by push_cast; linarith
  θ_zero := by simp
  θ_lt := fun i hi => by interval_cases i <;> norm_num

/-- In the example `r_β = 3 - β² - β⁵`; the four printed values. -/
theorem rβ_example : (∀ β, 0 ≤ β → β < 1 → rβ ex321.Tm 1 β = 3 - β ^ 2 - β ^ 5) ∧
    |rβ ex321.Tm 1 0.1 - 2.99| < 0.005 ∧ |rβ ex321.Tm 1 0.5 - 2.72| < 0.005 ∧
    |rβ ex321.Tm 1 0.9 - 1.60| < 0.005 ∧ |rβ ex321.Tm 1 0.99 - 1.07| < 0.005 := by
  have hT : ∀ X, ex321.Tm X = X + min X 2 + min X 5 := fun X => by
    simp [Sched.Tm, ex321, Finset.sum_range_succ]; ring
  have main : ∀ β : ℝ, 0 ≤ β → β < 1 → rβ ex321.Tm 1 β = 3 - β ^ 2 - β ^ 5 := by
    intro β h0 h1
    rw [rβ_poly (K := 5) one_pos (by simp [ex321]) h0 h1]
    simp only [c, hT, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring
  refine ⟨main, ?_, ?_, ?_, ?_⟩ <;> rw [main _ (by norm_num) (by norm_num), abs_lt] <;>
    constructor <;> norm_num

end PatienceTiers

/-! ## (iii) Tier status shared inside a firm -/

section Status
variable {S : Sched} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V s : Ω → ℝ}

lemma rate_right (x : ℝ) {a : ℝ} (_ : 0 ≤ a) : ∀ᶠ w in 𝓝[>] (0 : ℝ),
    ∀ i ∈ Finset.range S.n, x < S.θ (i + 1) → x + w * a < S.θ (i + 1) := by
  refine (Filter.eventually_all_finset _).2 fun i _ => ?_
  by_cases h : x < S.θ (i + 1)
  · have : Tendsto (fun w : ℝ => x + w * a) (𝓝[>] 0) (𝓝 x) := by
      have h1 : Tendsto (fun w : ℝ => x + w * a) (𝓝 0) (𝓝 (x + 0 * a)) :=
        (by fun_prop : Continuous fun w : ℝ => x + w * a).tendsto 0
      rw [zero_mul, add_zero] at h1; exact h1.mono_left nhdsWithin_le_nhds
    filter_upwards [this.eventually (gt_mem_nhds h)] with w hw _ using hw
  · exact Eventually.of_forall fun w h' => absurd h' h

/-- The marginal bill has right slope `rate x`, the rate is right-continuous. -/
lemma local_right (x : ℝ) {a : ℝ} (ha : 0 ≤ a) : ∀ᶠ w in 𝓝[>] (0 : ℝ),
    S.Tm (x + w * a) - S.Tm x = w * (S.rate x * a) ∧ S.rate (x + w * a) = S.rate x := by
  filter_upwards [rate_right (S := S) x ha, self_mem_nhdsWithin] with w hw hw0
  have hwa : 0 ≤ w * a := mul_nonneg (le_of_lt hw0) ha
  constructor
  · have e : S.Tm (x + w * a) - S.Tm x = S.r S.n * (w * a) + ∑ i ∈ Finset.range S.n,
        (S.r i - S.r (i + 1)) * (min (x + w * a) (S.θ (i + 1)) - min x (S.θ (i + 1))) := by
      unfold Sched.Tm; simp only [mul_sub, Finset.sum_sub_distrib]; ring
    have e2 : ∀ i ∈ Finset.range S.n,
        (S.r i - S.r (i + 1)) * (min (x + w * a) (S.θ (i + 1)) - min x (S.θ (i + 1))) =
        (S.r i - S.r (i + 1)) * (if x < S.θ (i + 1) then 1 else 0) * (w * a) := by
      intro i hi
      by_cases h : x < S.θ (i + 1)
      · rw [ite_eq_left h, min_eq_left (hw i hi h).le, min_eq_left h.le]; ring
      · rw [ite_eq_right h, min_eq_right (by linarith [not_lt.1 h]), min_eq_right (not_lt.1 h)]; ring
    rw [e, Finset.sum_congr rfl e2, ← Finset.sum_mul, Sched.rate]; ring
  · unfold Sched.rate
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    exact if_congr ⟨fun h => by linarith, hw i hi⟩ rfl rfl

lemma rate_bound (S : Sched) (x : ℝ) : |S.rate x| ≤ |S.r 0| + |S.r S.n| := by
  have h1 := S.rate_le x
  have h2 := S.rate_ge x
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (S.r S.n), abs_nonneg (S.r 0)]
  · linarith [le_abs_self (S.r 0), abs_nonneg (S.r S.n)]

omit [IsProbabilityMeasure P] in
lemma mean_prod (hV : Measurable V) (hs : Integrable s P) (hi : IndepFun V s P) :
    ∫ ω, S.rate (V ω) * |s ω| ∂P = (∫ ω, S.rate (V ω) ∂P) * ∫ ω, |s ω| ∂P := by
  have h := hi.comp (φ := S.rate) (ψ := fun x : ℝ => |x|) S.rate_meas (by fun_prop)
  exact h.integral_fun_mul_eq_mul_integral (S.rate_meas.comp hV).aestronglyMeasurable
    hs.aestronglyMeasurable.norm

lemma Tm_cont (S : Sched) : Continuous S.Tm := by unfold Sched.Tm; fun_prop

omit [IsProbabilityMeasure P] in
/-- **prop:wid_tiers (iii)**, marginal tiers: the firm's added bill per unit of exposure tends to
`E[r(V₀)] E|s|`.  No density is needed here. -/
theorem status_marginal (hV : Measurable V) (hs : Integrable s P) (hi : IndepFun V s P) :
    Tendsto (fun w => (∫ ω, (S.Tm (V ω + w * |s ω|) - S.Tm (V ω)) ∂P) / w) (𝓝[>] 0)
      (𝓝 ((∫ ω, S.rate (V ω) ∂P) * ∫ ω, |s ω| ∂P)) := by
  rw [← mean_prod hV hs hi]
  simp only [← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => S.L * |s ω|) ?_ ?_
    (hs.abs.const_mul _) ?_
  · refine Eventually.of_forall fun w => ?_
    have h1 : AEStronglyMeasurable (fun ω => V ω + w * |s ω|) P :=
      hV.aestronglyMeasurable.add (hs.aestronglyMeasurable.norm.const_mul w)
    exact ((((Tm_cont S).comp_aestronglyMeasurable h1).sub
      ((Tm_cont S).comp_aestronglyMeasurable hV.aestronglyMeasurable)).aemeasurable.div_const
        w).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : 0 < w := hw
    refine ae_of_all _ fun ω => ?_
    have := S.Tm_lip (V ω + w * |s ω|) (V ω)
    rw [add_sub_cancel_left, abs_mul, abs_abs, abs_of_pos hw'] at this
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hw', div_le_iff₀ hw']; linarith
  · refine ae_of_all _ fun ω => tendsto_const_nhds.congr' ?_
    filter_upwards [local_right (S := S) (V ω) (abs_nonneg (s ω)), self_mem_nhdsWithin] with w h hw
    have hw' : w ≠ 0 := ne_of_gt hw
    rw [h.1]; field_simp

omit [IsProbabilityMeasure P] in
/-- **prop:wid_tiers (iii)**, last sentence: judged by its own bill `r(V₀ + y) y` the strategy's
marginal charge is `E[r(V₀)] E|s|`. -/
theorem status_own_bill (hV : Measurable V) (hs : Integrable s P) (hi : IndepFun V s P) :
    Tendsto (fun w => (∫ ω, S.rate (V ω + w * |s ω|) * (w * |s ω|) ∂P) / w) (𝓝[>] 0)
      (𝓝 ((∫ ω, S.rate (V ω) ∂P) * ∫ ω, |s ω| ∂P)) := by
  rw [← mean_prod hV hs hi]
  simp only [← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω => (|S.r 0| + |S.r S.n|) * |s ω|) ?_ ?_ (hs.abs.const_mul _) ?_
  · refine Eventually.of_forall fun w => ?_
    have h1 : AEMeasurable (fun ω => V ω + w * |s ω|) P :=
      hV.aemeasurable.add (hs.aestronglyMeasurable.norm.aemeasurable.const_mul w)
    exact (((S.rate_meas.comp_aemeasurable h1).mul
      (hs.aestronglyMeasurable.norm.aemeasurable.const_mul w)).div_const w).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : 0 < w := hw
    refine ae_of_all _ fun ω => ?_
    have e : S.rate (V ω + w * |s ω|) * (w * |s ω|) / w = S.rate (V ω + w * |s ω|) * |s ω| := by
      field_simp
    rw [e, Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right (rate_bound S _) (abs_nonneg _)
  · refine ae_of_all _ fun ω => tendsto_const_nhds.congr' ?_
    filter_upwards [local_right (S := S) (V ω) (abs_nonneg (s ω)), self_mem_nhdsWithin] with w h hw
    have hw' : w ≠ 0 := ne_of_gt hw
    rw [h.2]; field_simp

/-- `μ` has a density `f` just below `θ`, continuous at `θ` (hence bounded near `θ`). -/
def DensityBelow (μ : Measure ℝ) (f : ℝ → ℝ) (θ : ℝ) : Prop :=
  ContinuousAt f θ ∧ ∃ δ > 0, IntervalIntegrable f volume (θ - δ) θ ∧
    ∀ h, 0 < h → h < δ → μ.real (Ico (θ - h) θ) = ∫ x in (θ - h)..θ, f x

lemma dens_lim {μ : Measure ℝ} {f : ℝ → ℝ} {θ : ℝ} (h : DensityBelow μ f θ) :
    Tendsto (fun h => μ.real (Ico (θ - h) θ) / h) (𝓝[>] 0) (𝓝 (f θ)) := by
  obtain ⟨hc, δ, hδ, hint, hd⟩ := h
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη, hf⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (by positivity)
  refine ⟨min δ η, lt_min hδ hη, fun {h} h0 hh => ?_⟩
  have h0' : 0 < h := h0
  rw [Real.dist_eq, sub_zero, abs_of_pos h0'] at hh
  have h1 : h < δ := hh.trans_le (min_le_left _ _)
  have h2 : h < η := hh.trans_le (min_le_right _ _)
  have hi : IntervalIntegrable f volume (θ - h) θ :=
    hint.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
                      exact Icc_subset_Icc (by linarith) le_rfl)
  have e : (∫ x in (θ - h)..θ, f x) - h * f θ = ∫ x in (θ - h)..θ, (f x - f θ) := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul]; ring
  have h3 : ‖∫ x in (θ - h)..θ, (f x - f θ)‖ ≤ ε / 2 * |θ - (θ - h)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le (by linarith)] at hx
    have := hf (x := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    rw [Real.dist_eq] at this; exact this.le
  rw [sub_sub_cancel, abs_of_pos h0', ← e, Real.norm_eq_abs] at h3
  rw [hd h h0' h1, Real.dist_eq]
  have e2 : (∫ x in (θ - h)..θ, f x) / h - f θ = ((∫ x in (θ - h)..θ, f x) - h * f θ) / h := by
    field_simp
  rw [e2, abs_div, abs_of_pos h0', div_lt_iff₀ h0']
  nlinarith

lemma dens_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {θ : ℝ}
    (h : DensityBelow μ f θ) : ∃ B, 0 ≤ B ∧ ∀ h, 0 ≤ h → μ.real (Ico (θ - h) θ) ≤ B * h := by
  have h1 := (dens_lim h).eventually (gt_mem_nhds (lt_add_one (f θ)))
  obtain ⟨η, hη, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have hη' : 0 < η := hη
  refine ⟨|f θ + 1| + 1 / η, by positivity, fun x hx => ?_⟩
  rcases hx.eq_or_lt with e | hx
  · rw [← e]; simp
  rcases lt_or_ge x η with c | c
  · have h2 : μ.real (Ico (θ - x) θ) / x < f θ + 1 := hs ⟨hx, c⟩
    rw [div_lt_iff₀ hx] at h2
    have h3 : 0 ≤ 1 / η * x := by positivity
    nlinarith [le_abs_self (f θ + 1)]
  · have h2 : 1 ≤ 1 / η * x := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hη']; linarith
    have h3 : μ.real (Ico (θ - x) θ) ≤ 1 := measureReal_le_one
    nlinarith [mul_nonneg (abs_nonneg (f θ + 1)) hx.le]

/-- Mass that a small added volume carries over the threshold. -/
lemma cross_lim (hV : Measurable V) (hs : Integrable s P) (hi : IndepFun V s P) {f : ℝ → ℝ} {θ : ℝ}
    (h : DensityBelow (P.map V) f θ) :
    Tendsto (fun w => (∫ ω, ((if θ ≤ V ω + w * |s ω| then (1 : ℝ) else 0) -
      if θ ≤ V ω then 1 else 0) ∂P) / w) (𝓝[>] 0) (𝓝 (f θ * ∫ ω, |s ω| ∂P)) := by
  have pV : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  have ps : IsProbabilityMeasure (P.map s) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  have hj := (indepFun_iff_map_prod_eq_prod_map_map hs.aemeasurable hV.aemeasurable).1 hi.symm
  obtain ⟨B, hB0, hB⟩ := dens_bound h
  -- integrate over `V` first
  have key : ∀ w, 0 < w → ∫ ω, ((if θ ≤ V ω + w * |s ω| then (1 : ℝ) else 0) -
      if θ ≤ V ω then 1 else 0) ∂P = ∫ x, (P.map V).real (Ico (θ - w * |x|) θ) ∂(P.map s) := by
    intro w hw
    let A : Set (ℝ × ℝ) := {p | θ ≤ p.2 + w * |p.1| ∧ p.2 < θ}
    have hA : MeasurableSet A :=
      (measurableSet_le measurable_const
        (by fun_prop : Measurable fun p : ℝ × ℝ => p.2 + w * |p.1|)).inter
        (measurableSet_lt measurable_snd measurable_const)
    have e1 : (fun ω => ((if θ ≤ V ω + w * |s ω| then (1 : ℝ) else 0) -
        if θ ≤ V ω then 1 else 0)) = fun ω => A.indicator (fun _ => (1 : ℝ)) (s ω, V ω) := by
      ext ω
      have hp : 0 ≤ w * |s ω| := by positivity
      by_cases h2 : θ ≤ V ω
      · have h1 : θ ≤ V ω + w * |s ω| := by linarith
        rw [ite_eq_left h1, ite_eq_left h2, indicator_of_notMem (fun h' => not_lt.2 h2 h'.2)]; ring
      · by_cases h1 : θ ≤ V ω + w * |s ω|
        · rw [ite_eq_left h1, ite_eq_right h2,
            indicator_of_mem (show (s ω, V ω) ∈ A from ⟨h1, not_le.1 h2⟩)]; ring
        · rw [ite_eq_right h1, ite_eq_right h2, indicator_of_notMem (fun h' => h1 h'.1)]; ring
    have hint : Integrable (A.indicator fun _ => (1 : ℝ)) ((P.map s).prod (P.map V)) :=
      (integrable_const _).indicator hA
    rw [e1]
    have e2 : ∫ ω, A.indicator (fun _ => (1 : ℝ)) (s ω, V ω) ∂P =
        ∫ p, A.indicator (fun _ => (1 : ℝ)) p ∂((P.map s).prod (P.map V)) := by
      rw [← hj, integral_map (hs.aemeasurable.prodMk hV.aemeasurable)
        ((measurable_const.indicator hA).aestronglyMeasurable)]
    rw [e2, integral_prod _ hint]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have e3 : (fun y => A.indicator (fun _ => (1 : ℝ)) (x, y)) =
        (Ico (θ - w * |x|) θ).indicator fun _ => 1 := by
      ext y
      by_cases hy : y ∈ Ico (θ - w * |x|) θ
      · rw [indicator_of_mem hy, indicator_of_mem
          (show (x, y) ∈ A from ⟨by linarith [hy.1], hy.2⟩)]
      · rw [indicator_of_notMem hy, indicator_of_notMem
          (fun h' : (x, y) ∈ A => hy ⟨by linarith [h'.1], h'.2⟩)]
    show ∫ y, A.indicator (fun _ => (1 : ℝ)) (x, y) ∂(P.map V) = _
    rw [e3, integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_one]
  have hsm : ∫ ω, |s ω| ∂P = ∫ x, |x| ∂(P.map s) := by
    rw [integral_map hs.aemeasurable (by fun_prop)]
  have hsi : Integrable (fun x : ℝ => |x|) (P.map s) :=
    (integrable_map_measure (by fun_prop) hs.aemeasurable).2 hs.abs
  rw [hsm, ← integral_const_mul]
  have main : Tendsto (fun w => ∫ x, (P.map V).real (Ico (θ - w * |x|) θ) / w ∂(P.map s)) (𝓝[>] 0)
      (𝓝 (∫ x, f θ * |x| ∂(P.map s))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => B * |x|) ?_ ?_
      (hsi.const_mul B) ?_
    · refine Eventually.of_forall fun w => ?_
      have hm : Monotone fun h : ℝ => (P.map V).real (Ico (θ - h) θ) := fun a b hab =>
        measureReal_mono (Ico_subset_Ico (by linarith) le_rfl)
      exact ((hm.measurable.comp (by fun_prop : Measurable fun x : ℝ => w * |x|)).div_const
        w).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : 0 < w := hw
      refine ae_of_all _ fun x => ?_
      have := hB (w * |x|) (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hw']; linarith
    · refine ae_of_all _ fun x => ?_
      rcases (abs_nonneg x).eq_or_lt with e | hx
      · rw [← e]; simp
      · have t1 : Tendsto (fun w : ℝ => w * |x|) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have : Tendsto (fun w : ℝ => w * |x|) (𝓝 0) (𝓝 (0 * |x|)) :=
              (by fun_prop : Continuous fun w : ℝ => w * |x|).tendsto 0
            rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with w hw using mul_pos hw hx
        refine (((dens_lim h).comp t1).mul_const |x|).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hw' : w ≠ 0 := ne_of_gt hw
        have := hx.ne'
        simp only [Function.comp]; field_simp
  refine main.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [key w hw, integral_div]

/-- **prop:wid_tiers (iii)**, all-units tiers: the marginal charge per unit traded is
`E[r(V₀)] - Σ J_i f(θ_i)`. -/
theorem status_allunits (hV : Measurable V) (hs : Integrable s P) (hi : IndepFun V s P)
    {f : ℝ → ℝ} (hf : ∀ i < S.n, DensityBelow (P.map V) f (S.θ (i + 1))) :
    Tendsto (fun w => (∫ ω, (S.Ta (V ω + w * |s ω|) - S.Ta (V ω)) ∂P) / w) (𝓝[>] 0)
      (𝓝 ((∫ ω, S.rate (V ω) ∂P - ∑ i ∈ Finset.range S.n, S.J i * f (S.θ (i + 1))) *
        ∫ ω, |s ω| ∂P)) := by
  have h1 := status_marginal (S := S) hV hs hi
  have h2 : Tendsto (fun w => ∑ i ∈ Finset.range S.n, S.J i *
      ((∫ ω, ((if S.θ (i + 1) ≤ V ω + w * |s ω| then (1 : ℝ) else 0) -
        if S.θ (i + 1) ≤ V ω then 1 else 0) ∂P) / w)) (𝓝[>] 0)
      (𝓝 (∑ i ∈ Finset.range S.n, S.J i * (f (S.θ (i + 1)) * ∫ ω, |s ω| ∂P))) :=
    tendsto_finsetSum _ fun i hi' =>
      (cross_lim hV hs hi (hf i (Finset.mem_range.1 hi'))).const_mul _
  have h3 := h1.sub h2
  have e : (∫ ω, S.rate (V ω) ∂P) * ∫ ω, |s ω| ∂P -
      ∑ i ∈ Finset.range S.n, S.J i * (f (S.θ (i + 1)) * ∫ ω, |s ω| ∂P) =
      (∫ ω, S.rate (V ω) ∂P - ∑ i ∈ Finset.range S.n, S.J i * f (S.θ (i + 1))) *
        ∫ ω, |s ω| ∂P := by
    rw [sub_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at h3
  refine h3.congr fun w => ?_
  have hVw : AEMeasurable (fun ω => V ω + w * |s ω|) P :=
    hV.aemeasurable.add (hs.aestronglyMeasurable.norm.aemeasurable.const_mul w)
  have i1 : Integrable (fun ω => S.Tm (V ω + w * |s ω|) - S.Tm (V ω)) P := by
    refine ((hs.abs.const_mul |w|).const_mul S.L).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact ((Tm_cont S).comp_aestronglyMeasurable hVw.aestronglyMeasurable).sub
        ((Tm_cont S).comp_aestronglyMeasurable hV.aestronglyMeasurable)
    · have := S.Tm_lip (V ω + w * |s ω|) (V ω)
      rwa [add_sub_cancel_left, abs_mul, abs_abs] at this
  have im : ∀ θ : ℝ, Measurable fun x : ℝ => if θ ≤ x then (1 : ℝ) else 0 := fun θ =>
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have i2 : ∀ i, Integrable (fun ω => S.J i * ((if S.θ (i + 1) ≤ V ω + w * |s ω| then (1 : ℝ) else 0) -
      if S.θ (i + 1) ≤ V ω then 1 else 0)) P := fun i => by
    refine Integrable.const_mul (Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => ?_)) _
    · exact (((im _).comp_aemeasurable hVw).sub
        ((im _).comp_aemeasurable hV.aemeasurable)).aestronglyMeasurable
    · split_ifs <;> norm_num
  have e2 : ∀ ω, S.Ta (V ω + w * |s ω|) - S.Ta (V ω) =
      (S.Tm (V ω + w * |s ω|) - S.Tm (V ω)) - ∑ i ∈ Finset.range S.n, S.J i *
        ((if S.θ (i + 1) ≤ V ω + w * |s ω| then (1 : ℝ) else 0) -
          if S.θ (i + 1) ≤ V ω then 1 else 0) := fun ω => by
    rw [S.Ta_eq, S.Ta_eq]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [integral_congr_ae (ae_of_all _ e2), integral_sub i1 (integrable_finsetSum _ fun i _ => i2 i),
    integral_finsetSum _ fun i _ => i2 i, sub_div, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; ring

end Status

/-- Added volume of every size is unprofitable at every `V₀` iff `T(X) - ḡX` is nondecreasing. -/
theorem all_sizes_iff {T : ℝ → ℝ} {g : ℝ} :
    (∀ v y, 0 ≤ v → 0 ≤ y → g * y ≤ T (v + y) - T v) ↔ MonotoneOn (fun X => T X - g * X) (Ici 0) := by
  constructor
  · intro h a ha b _ hab
    have := h a (b - a) ha (by linarith)
    rw [add_sub_cancel] at this
    simp only; linarith
  · intro h v y hv hy
    have := h (mem_Ici.2 hv) (mem_Ici.2 (by linarith : 0 ≤ v + y)) (by linarith)
    simp only at this; linarith

/-- Marginal tiers: this is `r_n ≥ ḡ`. -/
theorem all_sizes_marginal {S : Sched} {g : ℝ} :
    MonotoneOn (fun X => S.Tm X - g * X) (Ici 0) ↔ g ≤ S.r S.n := by
  constructor
  · intro h
    have h0 := S.θn_nonneg
    have := h (mem_Ici.2 h0) (mem_Ici.2 (by linarith : 0 ≤ S.θ S.n + 1)) (by linarith)
    simp only [Sched.Tm_last (le_refl (S.θ S.n)),
      Sched.Tm_last (by linarith : S.θ S.n ≤ S.θ S.n + 1)] at this
    linarith
  · intro h a _ b _ hab
    simp only [Sched.Tm]
    have : ∑ i ∈ Finset.range S.n, (S.r i - S.r (i + 1)) * min a (S.θ (i + 1)) ≤
        ∑ i ∈ Finset.range S.n, (S.r i - S.r (i + 1)) * min b (S.θ (i + 1)) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_min_right _ hab)
        (Sched.Δ_pos (Finset.mem_range.1 hi)).le
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hab)]

/-- All-units tiers with at least one threshold never satisfy it, whatever `ḡ`. -/
theorem all_sizes_allunits {S : Sched} (hn : 1 ≤ S.n) (g : ℝ) :
    ¬ MonotoneOn (fun X => S.Ta X - g * X) (Ici 0) := by
  intro h
  have hθ : 0 < S.θ 1 := Sched.θ_pos (S := S) (i := 0) hn
  have hr : S.r 1 < S.r 0 := S.r_lt 0 hn
  have h1 : S.rate (S.θ 1) = S.r 1 := Sched.rate_eq hn (Or.inr le_rfl) (by
    rcases Nat.lt_or_ge 1 S.n with c | c
    · exact Or.inr (S.θ_lt 1 c)
    · exact Or.inl (by omega))
  have h2 : ∀ X ∈ Ioo 0 (S.θ 1), S.r 0 * X - g * X ≤ S.r 1 * S.θ 1 - g * S.θ 1 := by
    intro X hX
    have := h (mem_Ici.2 hX.1.le) (mem_Ici.2 hθ.le) hX.2.le
    simp only [Sched.Ta] at this
    rwa [h1, Sched.rate_eq (Nat.zero_le _) (Or.inl rfl) (Or.inr hX.2)] at this
  have h3 : Tendsto (fun X => S.r 0 * X - g * X) (𝓝[<] (S.θ 1)) (𝓝 (S.r 0 * S.θ 1 - g * S.θ 1)) :=
    ((by fun_prop : Continuous fun X => S.r 0 * X - g * X).tendsto _).mono_left nhdsWithin_le_nhds
  have h4 := le_of_tendsto h3 (by filter_upwards [Ioo_mem_nhdsLT hθ] with X hX using h2 X hX)
  nlinarith

/-- Judged by its own bill, added volume of every size is unprofitable whenever `r_n ≥ ḡ`. -/
theorem own_bill_locks {S : Sched} {g : ℝ} (hg : g ≤ S.r S.n) (v : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    g * y ≤ S.rate (v + y) * y := mul_le_mul_of_nonneg_right (hg.trans (S.rate_ge _)) hy

/-- All-units rates `3` and `2` with threshold `100`. -/
noncomputable def ex32 : Sched where
  n := 1
  r := fun i => 3 - i
  θ := fun i => 100 * i
  r_lt := fun i _ => by push_cast; linarith
  θ_zero := by simp
  θ_lt := fun i _ => by push_cast; linarith

/-- The example with exactly normal other volume, mean `100`, standard deviation `10`: the marginal
charge per unit is `5/2 - 10/√(2π) ≈ -1.49`, although the lowest rate is `2`. -/
theorem normal_example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V s : Ω → ℝ} (hV : Measurable V) (hs : Integrable s P) (hi : IndepFun V s P)
    (hlaw : P.map V = gaussianReal 100 100) :
    Tendsto (fun w => (∫ ω, (ex32.Ta (V ω + w * |s ω|) - ex32.Ta (V ω)) ∂P) / w) (𝓝[>] 0)
      (𝓝 ((5 / 2 - 10 / √(2 * Real.pi)) * ∫ ω, |s ω| ∂P)) ∧
    -1.4895 < 5 / 2 - 10 / √(2 * Real.pi) ∧ 5 / 2 - 10 / √(2 * Real.pi) < -1.489 := by
  have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have hdens : ∀ i < ex32.n, DensityBelow (P.map V) (gaussianPDFReal 100 100) (ex32.θ (i + 1)) := by
      intro i _
      have hc : Continuous (gaussianPDFReal 100 100) := by unfold gaussianPDFReal; fun_prop
      refine ⟨hc.continuousAt, 1, one_pos, hc.intervalIntegrable _ _, fun h h0 _ => ?_⟩
      rw [hlaw, measureReal_def, gaussianReal_apply_eq_integral _ (by norm_num),
        ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _),
        intervalIntegral.integral_of_le (by linarith), integral_Ico_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
    have h := status_allunits hV hs hi hdens
    have half : (gaussianReal 100 100).real (Iio 100) = 1 / 2 := by
      have hna : NullSingletonClass (gaussianReal 100 100) :=
        nullSingletonClass_gaussianReal (by norm_num)
      have hmap : (gaussianReal 100 100).map (fun x => 200 - x) = gaussianReal 100 100 := by
        have := gaussianReal_map_const_sub (μ := 100) (v := 100) 200
        rw [this]; norm_num
      have h1 : (gaussianReal 100 100).real (Iio 100) = (gaussianReal 100 100).real (Ioi 100) := by
        conv_lhs => rw [← hmap]
        rw [map_measureReal_apply (by fun_prop) measurableSet_Iio]
        congr 1; ext x; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith
      have h2 : (gaussianReal 100 100).real (Ioi 100) = 1 - (gaussianReal 100 100).real (Iio 100) := by
        rw [← probReal_compl_eq_one_sub measurableSet_Iio, compl_Iio, measureReal_def,
          measureReal_def, measure_congr Ioi_ae_eq_Ici]
      linarith
    have hr : ∫ ω, ex32.rate (V ω) ∂P = 5 / 2 := by
      have e : ∀ x, ex32.rate x = 2 + (Iio (100 : ℝ)).indicator (fun _ => (1 : ℝ)) x := fun x => by
        simp only [Sched.rate, ex32, Finset.sum_range_one, indicator_apply, mem_Iio]
        norm_num
      have h1 : ∫ ω, ex32.rate (V ω) ∂P = ∫ x, ex32.rate x ∂(P.map V) :=
        (integral_map hV.aemeasurable ex32.rate_meas.aestronglyMeasurable).symm
      rw [h1, hlaw]
      simp only [e]
      rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Iio),
        integral_indicator_const _ measurableSet_Iio, half]
      simp; norm_num
    have hp : ∑ i ∈ Finset.range ex32.n, ex32.J i * gaussianPDFReal 100 100 (ex32.θ (i + 1)) =
        10 / √(2 * Real.pi) := by
      have hs100 : √(2 * Real.pi * 100) = √(2 * Real.pi) * 10 := by
        rw [Real.sqrt_mul (by positivity), show (100 : ℝ) = 10 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      simp [Sched.J, ex32, gaussianPDFReal, hs100]
      field_simp; norm_num
    rw [hr, hp] at h
    exact h
  · have h1 : 2.5066 < √(2 * Real.pi) := Real.lt_sqrt_of_sq_lt (by nlinarith [Real.pi_gt_d6])
    have h2 : 10 / √(2 * Real.pi) < 3.9895 := by rw [div_lt_iff₀ hpi]; nlinarith
    linarith
  · have h1 : √(2 * Real.pi) < 2.50668 :=
      (Real.sqrt_lt' (by norm_num)).2 (by nlinarith [Real.pi_lt_d4])
    have h2 : 3.989 < 10 / √(2 * Real.pi) := by rw [lt_div_iff₀ hpi]; nlinarith
    linarith

end V77Tiers

#print axioms V77Tiers.Sched.rate_eq
#print axioms V77Tiers.Sched.Ta_eq
#print axioms V77Tiers.Sched.Tm_integral
#print axioms V77Tiers.Sched.own_volume
#print axioms V77Tiers.Sched.own_marginal
#print axioms V77Tiers.Sched.own_allunits
#print axioms V77Tiers.Sched.own_unbounded
#print axioms V77Tiers.Sched.small_trade
#print axioms V77Tiers.patience
#print axioms V77Tiers.patience_tiers
#print axioms V77Tiers.rβ_antitone
#print axioms V77Tiers.rβ_zero
#print axioms V77Tiers.rβ_one
#print axioms V77Tiers.rβ_example
#print axioms V77Tiers.status_marginal
#print axioms V77Tiers.status_allunits
#print axioms V77Tiers.status_own_bill
#print axioms V77Tiers.all_sizes_iff
#print axioms V77Tiers.all_sizes_marginal
#print axioms V77Tiers.all_sizes_allunits
#print axioms V77Tiers.own_bill_locks
#print axioms V77Tiers.normal_example
