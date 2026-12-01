import PublicationRevision37d

/-!
# Paper 1, Revision 37e: scalar and tap-distance lemmas for the rate of Main Theorem 7.4(iii)

Helper results for the end-to-end rate in Revision 37f.

* `lemmaB_tap_distance`: the `ℓ²` distance between the zero-padded effective taps and the true
  effective taps over any number of lags (fitted part, pre-cut root correction, geometric tail).
* `stieltjes_estimate_from_taps_univ`: the Stage 2 plug-in bound of Revision 37 for populations
  indexed in any universe.
* `rate_comparisons`, `rate_log_bound`, `G_rate_bound`, `node_bound_near`, `node_bound_far`,
  `sigma_linear`, `sigma1_linear`, `tendsto_logpow`: the scalar inequalities behind the rate.
-/

open Set
open scoped BigOperators

namespace Paper1Revision37

theorem euclid_norm_eq_sqrt_range {N : ℕ} (f : ℕ → ℝ) :
    ‖(WithLp.toLp 2 (fun j : Fin N => f j) : EuclideanSpace ℝ (Fin N))‖ =
      Real.sqrt (∑ j ∈ Finset.range N, f j ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs]
  exact Fin.sum_univ_eq_sum_range (fun j => f j ^ 2) N

/-- The `ℓ²` distance between the padded effective taps and the true ones, over any number `N` of
lags: fitted part, root correction, and geometric tail. -/
theorem lemmaB_tap_distance {l : ℕ} (N : ℕ) (fit : EuclideanSpace ℝ (Fin l)) (φ : ℕ → ℝ)
    (e ei A b x0 x1 : ℝ) (hb0 : 0 ≤ b) (hb1 : b < 1) (hA : 0 ≤ A)
    (hfit : ‖fit - (WithLp.toLp 2 (fun j : Fin l => φ j.val) : EuclideanSpace ℝ (Fin l))‖ ≤ e)
    (hφ : ∀ j, |φ j| ≤ A*b^j) (hx : |x1 - x0| ≤ ei) :
    Real.sqrt (∑ j : Fin N, ((tapAt fit j - if (j:ℕ) = 0 then x1 else 0) -
      (φ j - if (j:ℕ) = 0 then x0 else 0))^2) ≤ e + ei + A*b^l/Real.sqrt (1-b^2) := by
  classical
  let f1 : ℕ → ℝ := fun j => if j < l then tapAt fit j - φ j else 0
  let f2 : ℕ → ℝ := fun j => if j = 0 then -(x1 - x0) else 0
  let f3 : ℕ → ℝ := fun j => if j < l then 0 else -φ j
  let v : ℕ → EuclideanSpace ℝ (Fin N) := fun _ => 0
  have hsplit : ∀ j : ℕ, ((tapAt fit j - if j = 0 then x1 else 0) - (φ j - if j = 0 then x0 else 0)) =
      f1 j + f2 j + f3 j := by
    intro j
    simp only [f1, f2, f3]
    by_cases hj : j < l
    · simp only [hj, ↓reduceIte, add_zero]; split_ifs <;> ring
    · have : tapAt fit j = 0 := by simp [tapAt, hj]
      simp only [hj, ↓reduceIte, this, zero_add]; split_ifs <;> ring
  have hnorm : Real.sqrt (∑ j : Fin N, ((tapAt fit j - if (j:ℕ) = 0 then x1 else 0) -
      (φ j - if (j:ℕ) = 0 then x0 else 0))^2) =
      ‖(WithLp.toLp 2 (fun j : Fin N => f1 j) : EuclideanSpace ℝ (Fin N)) +
        WithLp.toLp 2 (fun j : Fin N => f2 j) + WithLp.toLp 2 (fun j : Fin N => f3 j)‖ := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.add_apply, Real.norm_eq_abs, sq_abs]
    rw [hsplit j]
  rw [hnorm]
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [euclid_norm_eq_sqrt_range]
    have h1 : (∑ j ∈ Finset.range N, f1 j ^ 2) ≤ ∑ j ∈ Finset.range l, f1 j ^ 2 := by
      rw [← Finset.sum_range_add_sum_Ico _ (show min N l ≤ N from min_le_left _ _),
        ← Finset.sum_range_add_sum_Ico _ (show min N l ≤ l from min_le_right _ _)]
      have hz : ∑ j ∈ Finset.Ico (min N l) N, f1 j ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have : ¬ j < l := by
          intro h; have := hj.1; rcases le_total N l with h' | h'
          · rw [min_eq_left h'] at this; omega
          · rw [min_eq_right h'] at this; omega
        simp [f1, this]
      rw [hz, add_zero]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h2 : (∑ j ∈ Finset.range l, f1 j ^ 2) = ‖fit - (WithLp.toLp 2 (fun j : Fin l => φ j.val) :
        EuclideanSpace ℝ (Fin l))‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [f1, tapAt, i.isLt]
    calc Real.sqrt (∑ j ∈ Finset.range N, f1 j ^ 2) ≤ Real.sqrt (‖fit - (WithLp.toLp 2
          (fun j : Fin l => φ j.val) : EuclideanSpace ℝ (Fin l))‖^2) := by
          rw [← h2]; exact Real.sqrt_le_sqrt h1
      _ = _ := Real.sqrt_sq (norm_nonneg _)
      _ ≤ e := hfit
  · rw [euclid_norm_eq_sqrt_range]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp; exact (abs_nonneg _).trans hx
    · rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ N from hN)]
      have hz : ∑ j ∈ Finset.Ico 1 N, f2 j ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have : j ≠ 0 := by rw [Finset.mem_Ico] at hj; omega
          simp [f2, this]
      rw [hz, add_zero, Finset.sum_range_one]
      simp only [f2, ↓reduceIte, neg_sq]
      rw [Real.sqrt_sq_eq_abs]; exact hx
  · rw [euclid_norm_eq_sqrt_range]
    have hb2 : b^2 < 1 := by nlinarith
    have hgeo := summable_geometric_of_lt_one (sq_nonneg b) hb2
    have hterm : ∀ j, f3 j ^ 2 ≤ (A^2*(b^2)^l) * (b^2)^(j - l) * (if l ≤ j then 1 else 0) := by
      intro j
      by_cases hj : j < l
      · simp [f3, hj, Nat.not_le.mpr hj]
      · simp only [f3, hj, ↓reduceIte, neg_sq, Nat.not_lt.mp hj, ↓reduceIte, mul_one]
        have h := pow_le_pow_left₀ (abs_nonneg _) (hφ j) 2
        rw [sq_abs] at h
        calc φ j ^ 2 ≤ (A*b^j)^2 := h
          _ = A^2*(b^2)^l*(b^2)^(j-l) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
            congr 2; omega
    have hsum : (∑ j ∈ Finset.range N, f3 j ^ 2) ≤ (A*b^l)^2/(1-b^2) := by
      calc (∑ j ∈ Finset.range N, f3 j ^ 2)
          ≤ ∑ j ∈ Finset.range N, (A^2*(b^2)^l) * (b^2)^(j - l) * (if l ≤ j then 1 else 0) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ ≤ ∑ j ∈ Finset.range (l + N), (A^2*(b^2)^l) * (b^2)^(j - l) *
              (if l ≤ j then 1 else 0) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            intro j _ _; split_ifs <;> positivity
        _ = ∑ j ∈ Finset.range N, (A^2*(b^2)^l) * (b^2)^j := by
            rw [Finset.sum_range_add]
            have hz : ∑ x ∈ Finset.range l, (A^2*(b^2)^l) * (b^2)^(x - l) *
                (if l ≤ x then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun j hj => by
                rw [Finset.mem_range] at hj; simp [Nat.not_le.mpr hj]
            rw [hz, zero_add]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp
        _ ≤ ∑' j, (A^2*(b^2)^l) * (b^2)^j :=
            (hgeo.mul_left _).sum_le_tsum _ (fun _ _ => by positivity)
        _ = (A*b^l)^2/(1-b^2) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg b) hb2, mul_pow, ← pow_mul,
              ← pow_mul, mul_comm l 2]
            field_simp
    have hpos : 0 < 1 - b^2 := by linarith
    calc Real.sqrt (∑ j ∈ Finset.range N, f3 j ^ 2) ≤ Real.sqrt ((A*b^l)^2/(1-b^2)) :=
          Real.sqrt_le_sqrt hsum
      _ = A*b^l/Real.sqrt (1-b^2) := by
          rw [Real.sqrt_div' _ hpos.le, Real.sqrt_sq (by positivity)]

/-- Elementary comparisons of the rate functions, for `log n ≥ 1` and `h ∈ [0, 1]`. -/
theorem rate_comparisons (n : ℕ) (h : ℝ) (hL : 1 ≤ Real.log n) (hh : h ∈ Icc (0:ℝ) 1) :
    (n:ℝ)^(-(1/2):ℝ) ≤ Real.log n^(7/2:ℝ) * (n:ℝ)^(-(1/2):ℝ) ∧
    Real.log n^(7/2:ℝ) * (n:ℝ)^(-(1/2):ℝ) ≤ Real.log n^(11/2:ℝ) * (n:ℝ)^(-h/2) ∧
    Real.log n^(4:ℝ) * (n:ℝ)^(-(1/2):ℝ) ≤ Real.log n^(11/2:ℝ) * (n:ℝ)^(-h/2) ∧
    (n:ℝ)⁻¹ ≤ Real.log n^(11/2:ℝ) * (n:ℝ)^(-h/2) ∧
    (Real.log n^(7/2:ℝ) * (n:ℝ)^(-(1/2):ℝ))^h ≤ Real.log n^(7/2:ℝ) * (n:ℝ)^(-h/2) := by
  have hn1 : (1:ℝ) < n := by
    by_contra hc; push Not at hc
    have : Real.log n ≤ 0 := Real.log_nonpos (Nat.cast_nonneg n) hc
    linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have hL0 : 0 < Real.log n := by linarith
  set L := Real.log n
  have hLp (p q : ℝ) (hpq : p ≤ q) : L^p ≤ L^q := Real.rpow_le_rpow_of_exponent_le hL hpq
  have hnp (p q : ℝ) (hpq : p ≤ q) : (n:ℝ)^p ≤ (n:ℝ)^q :=
    Real.rpow_le_rpow_of_exponent_le hn1.le hpq
  have hL1 (p : ℝ) (hp : 0 ≤ p) : 1 ≤ L^p := Real.one_le_rpow hL hp
  have hpos1 : 0 < (n:ℝ)^(-(1/2):ℝ) := Real.rpow_pos_of_pos hn0 _
  have hpos2 : 0 < (n:ℝ)^(-h/2) := Real.rpow_pos_of_pos hn0 _
  have hn12 : (n:ℝ)^(-(1/2):ℝ) ≤ (n:ℝ)^(-h/2) := hnp _ _ (by linarith [hh.2])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_mul_of_one_le_left hpos1.le (hL1 _ (by norm_num))
  · exact mul_le_mul (hLp _ _ (by norm_num)) hn12 hpos1.le (by positivity)
  · exact mul_le_mul (hLp _ _ (by norm_num)) hn12 hpos1.le (by positivity)
  · have h1 : (n:ℝ)⁻¹ ≤ (n:ℝ)^(-h/2) := by
      rw [← Real.rpow_neg_one]; exact hnp _ _ (by linarith [hh.2])
    exact h1.trans (le_mul_of_one_le_left hpos2.le (hL1 _ (by norm_num)))
  · rw [Real.mul_rpow (by positivity) hpos1.le, ← Real.rpow_mul hL0.le, ← Real.rpow_mul hn0.le]
    have e1 : -(1/2:ℝ)*h = -h/2 := by ring
    rw [e1]
    apply mul_le_mul_of_nonneg_right _ hpos2.le
    exact hLp _ _ (by nlinarith [hh.1, hh.2])

/-- The logarithmic factor of Lemma B at the noise level `Cδ (log n)^(7/2) n^(-1/2)`. -/
theorem rate_log_bound (n : ℕ) (W Cδ : ℝ) (hW : 0 < W) (hC : 0 < Cδ) (hL : 1 ≤ Real.log n) :
    Real.log (W/(Cδ*(Real.log n^(7/2:ℝ) * (n:ℝ)^(-(1/2):ℝ)))) ≤
      (|Real.log W| + |Real.log Cδ| + 1) * Real.log n := by
  have hn1 : (1:ℝ) < n := by
    by_contra hc; push Not at hc
    have : Real.log n ≤ 0 := Real.log_nonpos (Nat.cast_nonneg n) hc
    linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have hL0 : 0 < Real.log n := by linarith
  have hu : 0 < Real.log n^(7/2:ℝ) * (n:ℝ)^(-(1/2):ℝ) := by positivity
  rw [Real.log_div hW.ne' (by positivity), Real.log_mul hC.ne' hu.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hL0, Real.log_rpow hn0]
  have hlogL : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hL
  have h1 := le_abs_self (Real.log W)
  have h2 := neg_abs_le (Real.log Cδ)
  have h3 : |Real.log W| ≤ |Real.log W| * Real.log n := le_mul_of_one_le_right (abs_nonneg _) hL
  have h4 : |Real.log Cδ| ≤ |Real.log Cδ| * Real.log n := le_mul_of_one_le_right (abs_nonneg _) hL
  nlinarith

universe u

/-- `stieltjes_estimate_from_taps` for populations indexed in an arbitrary universe. -/
theorem stieltjes_estimate_from_taps_univ {b : ℝ} (C : Paper1Revision35.SlitAnnulusCert b)
    (hb0 : 0 ≤ b) (hb1 : b < 1) {zlo zhi : ℝ} (hzlo : b < zlo) (hzhi : zhi < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ Icc zlo zhi, ∀ W δ : ℝ, 0 < δ → δ ≤ W/2 →
      ∃ (N : ℕ) (c : Fin N → ℝ), ∀ {ι : Type u} (s : Finset ι) (w r : ι → ℝ),
        (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc (0:ℝ) b) → (∑ i ∈ s, w i) ≤ W →
        ∀ khat : ℕ → ℝ,
          Real.sqrt (∑ j : Fin N, (khat j - ∑ i ∈ s, w i * r i ^ (j:ℕ))^2) ≤ δ →
          |∑ j : Fin N, c j * khat j - Paper1Revision33.finiteStieltjes s w r z| ≤
            K * W^(1 - Paper1Revision35.hSlit b z) * δ^(Paper1Revision35.hSlit b z) *
              (Real.log (W/δ))^2 := by
  obtain ⟨K, hK, hB⟩ := lemmaB_upper_modulus C hb0 hb1 hzlo hzhi
  refine ⟨K, hK, ?_⟩
  intro z hz W δ hδ hδW
  obtain ⟨N, c, ε, herr, hbd⟩ := hB z hz W δ hδ hδW
  refine ⟨N, fun j => c j, ?_⟩
  intro ι s w r hw hr hW khat hk
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (herr 0 ⟨le_rfl, hb0⟩)
  have hsplit : ∑ j : Fin N, c j * khat j - Paper1Revision33.finiteStieltjes s w r z =
      ∑ j : Fin N, c j * (khat j - ∑ i ∈ s, w i * r i ^ (j:ℕ)) +
        ∑ i ∈ s, w i * (∑ j : Fin N, c j * r i ^ (j:ℕ) - 1/(z - r i)) := by
    simp only [Paper1Revision33.finiteStieltjes, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := s)]
    have : ∀ i ∈ s, w i * (1/(z - r i)) = w i/(z - r i) := fun i _ => by ring
    rw [Finset.sum_congr rfl this]
    have h2 : ∀ x ∈ s, ∑ y : Fin N, w x * (c y * r x ^ (y:ℕ)) =
        ∑ y : Fin N, c y * (w x * r x ^ (y:ℕ)) :=
      fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.sum_congr rfl h2]
    ring
  have hcnorm : Real.sqrt (∑ j : Fin N, c j^2) = ‖c‖ := by
    rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs, sq_abs]
  have h1 : |∑ j : Fin N, c j * (khat j - ∑ i ∈ s, w i * r i ^ (j:ℕ))| ≤ ‖c‖ * δ := by
    refine (abs_sum_mul_le_sqrt _ _).trans ?_
    rw [hcnorm]; exact mul_le_mul_of_nonneg_left hk (norm_nonneg _)
  have h2 : |∑ i ∈ s, w i * (∑ j : Fin N, c j * r i ^ (j:ℕ) - 1/(z - r i))| ≤ W * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ s, |w i * (∑ j : Fin N, c j * r i ^ (j:ℕ) - 1/(z - r i))|
        ≤ ∑ i ∈ s, w i * ε := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_of_nonneg (hw i hi), abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (herr (r i) (hr i hi)) (hw i hi)
      _ = (∑ i ∈ s, w i) * ε := by rw [Finset.sum_mul]
      _ ≤ W * ε := mul_le_mul_of_nonneg_right hW hε0
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  linarith [hbd]

theorem harm_eq (W δ h : ℝ) (hW : 0 < W) (hδ : 0 < δ) : W^(1-h) * δ^h = W * (δ/W)^h := by
  rw [Real.div_rpow hδ.le hW.le, Real.rpow_sub hW, Real.rpow_one]; field_simp

theorem rpow_le_max_one (y h : ℝ) (hy : 0 < y) (hh : h ∈ Icc (0:ℝ) 1) : y^h ≤ max 1 y := by
  rcases le_total y 1 with h1 | h1
  · exact (Real.rpow_le_one hy.le h1 hh.1).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_le h1 hh.2).trans (by rw [Real.rpow_one]; exact le_max_right _ _)

/-- The Stage 2 error function `σ` is at most linear in the tap error and the plug-in error. -/
theorem sigma_linear (e G a f m Bω Hq : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hG0 : 0 ≤ G)
    (hf0 : 0 < f) (hm : 0 < m) (hBω : 0 ≤ Bω) (hHq : 0 ≤ Hq) :
    ((e+|a| * e/f^2)+(e*(Bω+G) + ((|a| * e/f^2/f + G)+|a| * e/f^2/f)))/m + Hq*e/m^2 ≤
      ((2 + |a|/f^2 + Bω + 2*(|a|/f^2/f))/m + Hq/m^2)*(e+G) := by
  have h1 : |a| * e/f^2 = (|a|/f^2)*e := by ring
  have h2 : (|a|/f^2)*e/f = (|a|/f^2/f)*e := by ring
  rw [h1, h2]
  have ha1 : 0 ≤ |a|/f^2 := by positivity
  have ha2 : 0 ≤ |a|/f^2/f := by positivity
  have hnum : (e+(|a|/f^2)*e)+(e*(Bω+G) + (((|a|/f^2/f)*e + G)+(|a|/f^2/f)*e)) ≤
      (2 + |a|/f^2 + Bω + 2*(|a|/f^2/f))*(e+G) := by
    have : e*G ≤ G := mul_le_of_le_one_left hG0 he1
    nlinarith [mul_nonneg ha1 hG0, mul_nonneg ha2 hG0, mul_nonneg hBω hG0]
  have hq : Hq*e/m^2 ≤ Hq/m^2*(e+G) := by
    rw [div_mul_eq_mul_div]; gcongr; linarith
  calc _ ≤ (2 + |a|/f^2 + Bω + 2*(|a|/f^2/f))*(e+G)/m + Hq/m^2*(e+G) :=
        add_le_add (div_le_div_of_nonneg_right hnum hm.le) hq
    _ = _ := by ring

theorem sigma1_linear (e x a f m Bw0 Hq : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hx0 : 0 ≤ x)
    (hf0 : 0 < f) (hm : 0 < m) (hB : 0 ≤ Bw0) (hHq : 0 ≤ Hq) :
    ((e+|a| * e/f^2)+(e*(x + Bw0) + 1*(x + |a| * e/f^2/f)))/m + Hq*e/m^2 ≤
      ((2 + |a|/f^2 + Bw0 + |a|/f^2/f)/m + Hq/m^2)*(e+x) := by
  have h1 : |a| * e/f^2 = (|a|/f^2)*e := by ring
  have h2 : (|a|/f^2)*e/f = (|a|/f^2/f)*e := by ring
  rw [h1, h2]
  have ha1 : 0 ≤ |a|/f^2 := by positivity
  have ha2 : 0 ≤ |a|/f^2/f := by positivity
  have hnum : (e+(|a|/f^2)*e)+(e*(x + Bw0) + 1*(x + (|a|/f^2/f)*e)) ≤
      (2 + |a|/f^2 + Bw0 + |a|/f^2/f)*(e+x) := by
    have : e*x ≤ x := mul_le_of_le_one_left hx0 he1
    nlinarith [mul_nonneg ha1 hx0, mul_nonneg ha2 hx0, mul_nonneg hB hx0]
  have hq : Hq*e/m^2 ≤ Hq/m^2*(e+x) := by
    rw [div_mul_eq_mul_div]; gcongr; linarith
  calc _ ≤ (2 + |a|/f^2 + Bw0 + |a|/f^2/f)*(e+x)/m + Hq/m^2*(e+x) :=
        add_le_add (div_le_div_of_nonneg_right hnum hm.le) hq
    _ = _ := by ring

open Filter Topology in
theorem tendsto_logpow (k p : ℝ) (hp : 0 < p) :
    Tendsto (fun n : ℕ => (Real.log n) ^ k * (n : ℝ) ^ (-p)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop k hp).tendsto_div_nhds_zero
  refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hpos : 0 ≤ (n : ℝ) := by positivity
  change Real.log n ^ k / (n:ℝ)^p = _
  rw [Real.rpow_neg hpos, div_eq_mul_inv]

/-- Plug-in error at a node near the root: the Lipschitz exponent loss costs at most a factor `e`. -/
theorem node_bound_near (KB W δ Λ h h₀ qL : ℝ) (hKB : 0 ≤ KB) (hW : 0 < W) (hδ : 0 < δ)
    (hδW : δ ≤ W) (hΛ : Λ = Real.log (W/δ)) (hh : h₀ - qL ≤ h) (hqΛ : qL*Λ ≤ 1) :
    KB * W^(1-h) * δ^h * Λ^2 ≤ Real.exp 1 * KB * W * (δ/W)^h₀ * Λ^2 := by
  have hx : 0 < δ/W := div_pos hδ hW
  have hx1 : δ/W ≤ 1 := (div_le_one hW).2 hδW
  have h1 : (δ/W)^h ≤ (δ/W)^(h₀ - qL) := Real.rpow_le_rpow_of_exponent_ge hx hx1 hh
  have h2 : (δ/W)^(h₀ - qL) = (δ/W)^h₀ * (W/δ)^qL := by
    rw [Real.rpow_sub hx, div_eq_mul_inv ((δ/W)^h₀), ← Real.inv_rpow hx.le, inv_div]
  have h3 : (W/δ)^qL ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos (div_pos hW hδ), ← hΛ]
    exact Real.exp_le_exp.mpr (by linarith [mul_comm Λ qL])
  have hpow : W^(1-h) * δ^h = W * (δ/W)^h := harm_eq W δ h hW hδ
  calc KB * W^(1-h) * δ^h * Λ^2 = KB * W * (δ/W)^h * Λ^2 := by rw [mul_assoc KB, hpow]; ring
    _ ≤ KB * W * ((δ/W)^h₀ * Real.exp 1) * Λ^2 := by
        gcongr
        calc (δ/W)^h ≤ (δ/W)^h₀ * (W/δ)^qL := h1.trans_eq h2
          _ ≤ _ := by gcongr
    _ = _ := by ring

theorem node_bound_far (KB W δ Λ h h₀ : ℝ) (hKB : 0 ≤ KB) (hW : 0 < W) (hδ : 0 < δ)
    (hδW : δ ≤ W) (hh : h₀ ≤ h) :
    KB * W^(1-h) * δ^h * Λ^2 ≤ Real.exp 1 * KB * W * (δ/W)^h₀ * Λ^2 := by
  have hx : 0 < δ/W := div_pos hδ hW
  have hx1 : δ/W ≤ 1 := (div_le_one hW).2 hδW
  have h1 : (δ/W)^h ≤ (δ/W)^h₀ := Real.rpow_le_rpow_of_exponent_ge hx hx1 hh
  have hpow : W^(1-h) * δ^h = W * (δ/W)^h := harm_eq W δ h hW hδ
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  calc KB * W^(1-h) * δ^h * Λ^2 = 1 * KB * W * (δ/W)^h * Λ^2 := by rw [mul_assoc KB, hpow]; ring
    _ ≤ _ := by gcongr

/-- The plug-in error bound in terms of the rate function `(log n)^(11/2) n^(-h/2)`. -/
theorem G_rate_bound (n : ℕ) (KB W Cδ Cℓ Λ h : ℝ) (hKB : 0 ≤ KB) (hW : 0 < W) (hC : 0 < Cδ)
    (hL : 1 ≤ Real.log n) (hh : h ∈ Icc (0:ℝ) 1) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ Cℓ * Real.log n) :
    Real.exp 1 * KB * W * (Cδ*(Real.log n^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ))/W)^h * Λ^2 ≤
      (Real.exp 1 * KB * W * max 1 (Cδ/W) * Cℓ^2) * (Real.log n^(11/2:ℝ)*(n:ℝ)^(-h/2)) := by
  have hn1 : (1:ℝ) < n := by
    by_contra hc; push Not at hc
    have : Real.log n ≤ 0 := Real.log_nonpos (Nat.cast_nonneg n) hc
    linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have hL0 : 0 < Real.log n := by linarith
  have hu : 0 < Real.log n^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ) := by positivity
  have hr := (rate_comparisons n h hL hh).2.2.2.2
  have e1 : (Cδ*(Real.log n^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ))/W)^h =
      (Cδ/W)^h * (Real.log n^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ))^h := by
    rw [mul_div_right_comm, Real.mul_rpow (by positivity) hu.le]
  have h2 : (Cδ/W)^h ≤ max 1 (Cδ/W) := rpow_le_max_one _ _ (by positivity) hh
  have h3 : Λ^2 ≤ (Cℓ * Real.log n)^2 := pow_le_pow_left₀ hΛ0 hΛ 2
  have h4 : Real.log n^(7/2:ℝ) * Real.log n^2 = Real.log n^(11/2:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0]; norm_num
  rw [e1]
  have hE : 0 ≤ Real.exp 1 * KB * W := by positivity
  calc Real.exp 1 * KB * W * ((Cδ/W)^h * (Real.log n^(7/2:ℝ)*(n:ℝ)^(-(1/2):ℝ))^h) * Λ^2
      ≤ Real.exp 1 * KB * W * (max 1 (Cδ/W) * (Real.log n^(7/2:ℝ)*(n:ℝ)^(-h/2))) *
          (Cℓ * Real.log n)^2 := by
        gcongr
    _ = (Real.exp 1 * KB * W * max 1 (Cδ/W) * Cℓ^2) *
          ((Real.log n^(7/2:ℝ) * Real.log n^2) * (n:ℝ)^(-h/2)) := by ring
    _ = _ := by rw [h4]

end Paper1Revision37
