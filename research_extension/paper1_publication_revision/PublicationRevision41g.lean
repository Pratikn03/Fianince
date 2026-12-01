import PublicationRevision41e

/-!
# Paper 1, Proposition 7.2(iii): the Gauss–Radau endpoint weight `1/K²` and the removal constant `κW/K²`

The `K`-point left Gauss–Radau rule for the uniform probability on `[-1, 1]` has weight `1/K²` at the endpoint
`−1` (`2/K²` for Lebesgue measure). This file proves it from scratch:

* `beta_integral`: `∫_{-1}^{1} (x − 1)^k (x + 1)^a dx · (k + a + 1)! = (−1)^k 2^{k+a+1} k! a!`;
* `alt_choose_sum`: `Σ_{m ≤ n} C(n, m) (−1)^{n−m}/(m + 1) = (−1)^n/(n + 1)`;
* `radau_leibniz`: `D^{K−1}[(X − 1)^{K−1}(X + 1)^K] = (X + 1) H_K` with an explicit `H_K`;
* `radauH_eval`, `radauH_integral`: `H_K(−1) = K!(−2)^{K−1}`, `∫ H_K = 2^K (K−1)! (−1)^{K−1}/K`;
* `radau_rule`: the Gauss–Radau rule (nodes from the Rodrigues polynomial, as in
  `CurrentMM.p1_gauss_radau_general_K_exists`) is exact through degree `2K − 2`, positive, with
  **endpoint weight exactly `1/K²`**;
* `prop_7_2_iii_horizon_K2`: Proposition 7.2(iii) with the paper's constant — the restriction removes at least
  `κ W/K²` — on the pair (left Gauss–Radau, right Gauss–Radau), both exact through degree `2K − 2`.
-/

open Finset Polynomial
open scoped NNReal

namespace Paper1Revision41

open CurrentMM

/-- The reflected polynomial has the same integral over `[-1, 1]`. -/
theorem polyDefInt_comp_neg (p : ℝ[X]) : polyDefInt (p.comp (-X)) = polyDefInt p := by
  have hd : (-(polyAnti p).comp (-X)).derivative = p.comp (-X) := by
    rw [derivative_neg, derivative_comp, polyAnti_derivative, derivative_neg, derivative_X]
    ring
  rw [polyDefInt_eq_of_derivative_eq _ _ hd]
  unfold polyDefInt
  simp only [eval_neg, eval_comp, eval_X]
  norm_num
  ring

/-- Base case of the Beta integral: `∫ (x + 1)^a = 2^{a+1}/(a + 1)`. -/
theorem polyDefInt_X_add_one_pow (a : ℕ) :
    polyDefInt ((X + C 1) ^ a) * (a + 1) = 2 ^ (a + 1) := by
  have hd : (C ((a : ℝ) + 1)⁻¹ * (X + C 1) ^ (a + 1)).derivative = (X + C 1) ^ a := by
    rw [derivative_C_mul, derivative_X_add_C_pow]
    simp only [Nat.add_sub_cancel]
    rw [← mul_assoc, ← C_mul]
    push_cast
    rw [inv_mul_cancel₀ (by positivity), C_1, one_mul]
  rw [polyDefInt_eq_of_derivative_eq _ _ hd]
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
  norm_num
  field_simp

/-- **Beta integral.** `∫_{-1}^1 (x − 1)^k (x + 1)^a dx · (k + a + 1)! = (−1)^k 2^{k+a+1} k! a!`. -/
theorem beta_integral : ∀ (k a : ℕ),
    polyDefInt ((X - C 1) ^ k * (X + C 1) ^ a) * ((k + a + 1).factorial : ℝ) =
      (-1) ^ k * 2 ^ (k + a + 1) * (k.factorial : ℝ) * (a.factorial : ℝ)
  | 0, a => by
    have h := polyDefInt_X_add_one_pow a
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add]
    rw [Nat.factorial_succ]
    push_cast
    rw [← h]
    ring
  | k + 1, a => by
    -- product rule: `(k+1) B(k, a+1) + (a+1) B(k+1, a) = 0`
    have hd : (((X - C 1) ^ (k + 1) * (X + C 1) ^ (a + 1) : ℝ[X])).derivative =
        C ((k : ℝ) + 1) * ((X - C 1) ^ k * (X + C 1) ^ (a + 1)) +
          C ((a : ℝ) + 1) * ((X - C 1) ^ (k + 1) * (X + C 1) ^ a) := by
      rw [derivative_mul, derivative_X_sub_C_pow, derivative_X_add_C_pow]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
    have hz := polyDefInt_eq_of_derivative_eq _ _ hd
    rw [polyDefInt_add, polyDefInt_C_mul, polyDefInt_C_mul] at hz
    simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_C, sub_self, neg_add_cancel,
      zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero] at hz
    have ih := beta_integral k (a + 1)
    have e : k + (a + 1) + 1 = k + 1 + a + 1 := by ring
    rw [e] at ih
    have hfa : ((a + 1).factorial : ℝ) = (a + 1) * a.factorial := by push_cast [Nat.factorial_succ]; ring
    have hfk : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by push_cast [Nat.factorial_succ]; ring
    rw [hfa] at ih
    rw [hfk]
    have ha1 : (0 : ℝ) < a + 1 := by positivity
    have hB : polyDefInt ((X - C 1) ^ (k + 1) * (X + C 1) ^ a) =
        -((k + 1) / (a + 1)) * polyDefInt ((X - C 1) ^ k * (X + C 1) ^ (a + 1)) := by
      field_simp
      linarith
    rw [hB]
    have : -((k + 1 : ℝ) / (a + 1)) * polyDefInt ((X - C 1) ^ k * (X + C 1) ^ (a + 1)) *
        ((k + 1 + a + 1).factorial : ℝ) =
        -((k + 1 : ℝ) / (a + 1)) * (polyDefInt ((X - C 1) ^ k * (X + C 1) ^ (a + 1)) *
          ((k + 1 + a + 1).factorial : ℝ)) := by ring
    rw [this, ih]
    field_simp
    ring

/-- **Alternating binomial sum.** `Σ_{m ≤ n} C(n, m) (−1)^{n−m}/(m + 1) = (−1)^n/(n + 1)`. -/
theorem alt_choose_sum (n : ℕ) :
    ∑ m ∈ range (n + 1), (n.choose m : ℝ) * (-1) ^ (n - m) / (m + 1) = (-1) ^ n / (n + 1) := by
  -- integrate `(x − 1)^n = ((x + 1) − 2)^n` termwise
  have hexp : ((X - C 1) ^ n : ℝ[X]) =
      ∑ m ∈ range (n + 1), C ((n.choose m : ℝ) * (-2) ^ (n - m)) * (X + C 1) ^ m := by
    have h := add_pow (X + C (1 : ℝ)) (C (-2)) n
    rw [show X + C (1 : ℝ) + C (-2) = X - C 1 by
      rw [add_assoc, ← C_add, sub_eq_add_neg, ← C_neg]; norm_num] at h
    rw [h]
    refine sum_congr rfl fun m _ => ?_
    simp only [C_mul, C_pow, map_natCast]
    ring
  have hB := beta_integral n 0
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero] at hB
  rw [hexp, polyDefInt_sum] at hB
  have hterm : ∀ m ∈ range (n + 1), polyDefInt (C ((n.choose m : ℝ) * (-2) ^ (n - m)) * (X + C 1) ^ m) =
      (n.choose m : ℝ) * (-2) ^ (n - m) * (2 ^ (m + 1) / (m + 1)) := by
    intro m _
    rw [polyDefInt_C_mul]
    have := polyDefInt_X_add_one_pow m
    congr 1
    rw [eq_div_iff (by positivity)]
    exact this
  rw [sum_congr rfl hterm] at hB
  have h2 : ∀ m ∈ range (n + 1), (n.choose m : ℝ) * (-2) ^ (n - m) * (2 ^ (m + 1) / (m + 1)) =
      2 ^ (n + 1) * ((n.choose m : ℝ) * (-1) ^ (n - m) / (m + 1)) := by
    intro m hm
    have hm' : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show (-2 : ℝ) ^ (n - m) = (-1) ^ (n - m) * 2 ^ (n - m) by rw [← mul_pow]; norm_num]
    rw [show (2 : ℝ) ^ (n + 1) = 2 ^ (n - m) * 2 ^ (m + 1) by rw [← pow_add]; congr 1; omega]
    ring
  rw [sum_congr rfl h2, ← mul_sum] at hB
  have hnf : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by push_cast [Nat.factorial_succ]; ring
  rw [hnf] at hB
  have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h2pos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  rw [eq_div_iff (by positivity)]
  have := hB
  field_simp at this ⊢
  nlinarith [this]

/-- Coefficients of `H_K`. -/
noncomputable def radauCoef (K k : ℕ) : ℝ :=
  ((K - 1).choose k : ℝ) * ((K - 1).descFactorial (K - 1 - k) : ℝ) * (K.descFactorial k : ℝ)

/-- `H_K = Σ_{k<K} c_k (X − 1)^k (X + 1)^{K−1−k}`, the quotient of the Radau polynomial by `X + 1`. -/
noncomputable def radauH (K : ℕ) : ℝ[X] :=
  ∑ k ∈ range K, C (radauCoef K k) * ((X - C 1) ^ k * (X + C 1) ^ (K - 1 - k))

/-- **Leibniz.** `D^{K−1}[(X − 1)^{K−1}(X + 1)^K] = (X + 1) H_K`. -/
theorem radau_leibniz (K : ℕ) (hK : 1 ≤ K) :
    derivative^[K - 1] (((X - C 1) ^ (K - 1) * (X + C 1) ^ K : ℝ[X])) = (X + C 1) * radauH K := by
  rw [iterate_derivative_mul, radauH, mul_sum, show (K - 1).succ = K by omega]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k < K := mem_range.1 hk
  rw [iterate_derivative_X_sub_pow, iterate_derivative_X_add_pow,
    show K - 1 - (K - 1 - k) = k by omega, show K - k = (K - 1 - k) + 1 by omega, pow_succ]
  simp only [nsmul_eq_mul, radauCoef, C_mul, ← C_eq_natCast]
  ring

theorem radauH_eval (K : ℕ) (hK : 1 ≤ K) : (radauH K).eval (-1) = (K.factorial : ℝ) * (-2) ^ (K - 1) := by
  rw [radauH, eval_finsetSum, sum_eq_single (K - 1)]
  · simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, Nat.sub_self, pow_zero, mul_one,
      radauCoef, Nat.choose_self, Nat.descFactorial_zero, Nat.cast_one, one_mul]
    have h := Nat.factorial_mul_descFactorial (show K - 1 ≤ K by omega)
    rw [show K - (K - 1) = 1 by omega, Nat.factorial_one, one_mul] at h
    rw [h]
    norm_num
  · intro k hk hne
    have hk' : k < K := mem_range.1 hk
    have hpos : K - 1 - k ≠ 0 := by omega
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, neg_add_cancel, zero_pow hpos, mul_zero]
  · intro h; exact absurd (mem_range.2 (by omega)) h

theorem radauH_integral (K : ℕ) (hK : 1 ≤ K) :
    polyDefInt (radauH K) = 2 ^ K * ((K - 1).factorial : ℝ) * ((-1) ^ (K - 1) / K) := by
  rw [radauH, polyDefInt_sum]
  have hterm : ∀ k ∈ range K, polyDefInt (C (radauCoef K k) * ((X - C 1) ^ k * (X + C 1) ^ (K - 1 - k))) =
      2 ^ K * ((K - 1).factorial : ℝ) * (((K - 1).choose k : ℝ) * (-1) ^ k / ((K - k : ℕ) : ℝ)) := by
    intro k hk
    have hk' : k < K := mem_range.1 hk
    rw [polyDefInt_C_mul]
    have hb := beta_integral k (K - 1 - k)
    rw [show k + (K - 1 - k) + 1 = K by omega] at hb
    have f1 := Nat.factorial_mul_descFactorial (show K - 1 - k ≤ K - 1 by omega)
    rw [show K - 1 - (K - 1 - k) = k by omega] at f1
    have f2 := Nat.factorial_mul_descFactorial (show k ≤ K by omega)
    have f3 : (K - k).factorial = (K - k) * (K - 1 - k).factorial := by
      rw [show K - k = (K - 1 - k) + 1 by omega, Nat.factorial_succ]
    have f1r : (k.factorial : ℝ) * ((K - 1).descFactorial (K - 1 - k) : ℝ) = (K - 1).factorial := by
      exact_mod_cast f1
    have f2r : ((K - k).factorial : ℝ) * (K.descFactorial k : ℝ) = K.factorial := by exact_mod_cast f2
    have f3r : ((K - k).factorial : ℝ) = ((K - k : ℕ) : ℝ) * (K - 1 - k).factorial := by exact_mod_cast f3
    have hKf : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
    have hkk : (0 : ℝ) < ((K - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < K - k by omega)
    have hk0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hj0 : (0 : ℝ) < (K - 1 - k).factorial := by exact_mod_cast Nat.factorial_pos _
    have hint : polyDefInt ((X - C 1) ^ k * (X + C 1) ^ (K - 1 - k)) =
        (-1) ^ k * 2 ^ K * (k.factorial : ℝ) * ((K - 1 - k).factorial : ℝ) / K.factorial := by
      rw [eq_div_iff hKf.ne']; exact hb
    have hdF : (0 : ℝ) < (K.descFactorial k : ℝ) := by exact_mod_cast Nat.descFactorial_pos.2 hk'.le
    rw [hint, radauCoef, ← f1r, ← f2r, f3r]
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum]
  congr 1
  -- reflect the index and apply the alternating binomial sum
  have hrefl := sum_range_reflect (fun k => ((K - 1).choose k : ℝ) * (-1) ^ k / ((K - k : ℕ) : ℝ)) K
  rw [← hrefl]
  have hn := alt_choose_sum (K - 1)
  rw [show K - 1 + 1 = K by omega] at hn
  rw [show ((K : ℝ)) = ((K - 1 : ℕ) : ℝ) + 1 by push_cast [Nat.cast_sub hK]; ring, ← hn]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m < K := mem_range.1 hm
  rw [show K - (K - 1 - m) = m + 1 by omega, Nat.choose_symm (show m ≤ K - 1 by omega)]
  push_cast
  ring

/-- **The Gauss–Radau rule and its endpoint weight.** The `K`-point left Gauss–Radau rule for the uniform
probability on `[-1, 1]` (nodes: `−1` and the interior zeros of the Rodrigues-type polynomial
`D^{K−1}[(1 − X)^{K−1}(1 + X)^K]`; weights `∫ℓ_i/2`) integrates every polynomial of degree `≤ 2K − 2` exactly, has
positive weights of unit mass, and its endpoint weight is exactly `1/K²`. -/
theorem radau_rule (K : ℕ) (hK : 2 ≤ K) :
    ∃ sR : Fin K → ℝ, StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧ (∀ i, |sR i| ≤ 1) ∧ (∀ i, sR i < 1) ∧
      (∀ p : ℝ[X], p.natDegree ≤ 2 * K - 2 →
        ∑ i, polyDefInt (lagrangeBasis sR i) / 2 * p.eval (sR i) = polyDefInt p / 2) ∧
      (∑ i, polyDefInt (lagrangeBasis sR i) / 2 = 1) ∧ (∀ i, 0 < polyDefInt (lagrangeBasis sR i) / 2) ∧
      polyDefInt (lagrangeBasis sR ⟨0, by omega⟩) / 2 = 1 / (K : ℝ) ^ 2 := by
  -- 2. Gauss–Radau from Rodrigues `R_R = (1 - X)^{K - 1} * (1 + X)^K`
  let RR : ℝ[X] := (1 - X) ^ (K - 1) * (1 + X) ^ K
  have h1mX : (1 - X : ℝ[X]) = -(X - C 1) := by rw [C_1]; ring
  have h1pX : (1 + X : ℝ[X]) = X - C (-1) := by rw [C_neg, C_1]; ring
  have hRR_deg : RR.natDegree = 2 * K - 1 := by
    have hRR_rew : RR = C ((-1 : ℝ) ^ (K - 1)) * ((X - C 1) ^ (K - 1) * (X - C (-1)) ^ K) := by
      dsimp [RR]; rw [h1mX, h1pX, neg_pow]; simp only [C_pow, C_neg, C_1]; ring
    have hm1_ne : (-1 : ℝ) ^ (K - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hRR_rew, natDegree_C_mul hm1_ne,
      ((monic_X_sub_C 1).pow (K - 1)).natDegree_mul ((monic_X_sub_C (-1)).pow K),
      (monic_X_sub_C 1).natDegree_pow (K - 1),
      (monic_X_sub_C (-1)).natDegree_pow K,
      natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  have hRR_ne : RR ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hRR_deg; omega
  have hRR_van : ∀ j < K - 1, (Polynomial.derivative^[j] RR).eval (-1) = 0 ∧
      (Polynomial.derivative^[j] RR).eval 1 = 0 := by
    intro j hj
    have hdvd1 : (X - C 1) ^ ((K - 1) - j) ∣ Polynomial.derivative^[j] RR := by
      have hd0 : (X - C 1) ^ (K - 1) ∣ RR := by
        dsimp [RR]; rw [h1mX, neg_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      exact p1_pow_sub_C_dvd_iterate_deriv 1 j (K - 1) RR (by omega) hd0
    have hdvdm1 : (X - C (-1)) ^ (K - j) ∣ Polynomial.derivative^[j] RR := by
      have hd0 : (X - C (-1)) ^ K ∣ RR := by dsimp [RR]; rw [h1pX]; exact dvd_mul_left _ _
      exact p1_pow_sub_C_dvd_iterate_deriv (-1) j K RR (by omega) hd0
    exact ⟨p1_eval_eq_zero_of_dvd_sub_C (dvd_trans (pow_dvd_pow _ (by omega : 1 ≤ K - j)) hdvdm1),
           p1_eval_eq_zero_of_dvd_sub_C (dvd_trans (pow_dvd_pow _ (by omega : 1 ≤ (K - 1) - j)) hdvd1)⟩
  obtain ⟨sR_int, hsR_int_mono, hsR_int_in, hsR_int_root⟩ :=
    p1_iterated_rolle_interior RR (K - 1) hRR_van
  let PR : ℝ[X] := Polynomial.derivative^[K - 1] RR
  obtain ⟨hPR_deg_sub, hPR_ne⟩ := p1_iterate_deriv_natDegree (K - 1) RR (by omega) hRR_ne
  have hPR_degK : PR.natDegree = K := by rw [hPR_deg_sub, hRR_deg]; omega
  have hPR_m1 : PR.eval (-1) = 0 := by
    have hd0 : (X - C (-1)) ^ K ∣ RR := by dsimp [RR]; rw [h1pX]; exact dvd_mul_left _ _
    have hd1 := p1_pow_sub_C_dvd_iterate_deriv (-1) (K - 1) K RR (by omega) hd0
    exact p1_eval_eq_zero_of_dvd_sub_C (dvd_trans (pow_dvd_pow _ (by omega : 1 ≤ K - (K - 1))) hd1)
  -- Prepend `-1` to `sR_int` to get `sR : Fin K → ℝ`!
  let sR : Fin K → ℝ := fun k => if hk : k.1 = 0 then -1 else sR_int ⟨k.1 - 1, by omega⟩
  have hsR_0 : sR ⟨0, by omega⟩ = -1 := rfl
  have hsR_mono : StrictMono sR := by
    intro a b hab
    have hab_val : a.1 < b.1 := hab
    dsimp [sR]
    split_ifs with ha0 hb0
    · omega
    · exact (hsR_int_in ⟨b.1 - 1, by omega⟩).1
    · omega
    · exact hsR_int_mono (show (⟨a.1 - 1, _⟩ : Fin (K - 1)) < ⟨b.1 - 1, _⟩ by
        rw [Fin.lt_def]; dsimp; omega)
  have hsR_root : ∀ k : Fin K, PR.eval (sR k) = 0 := by
    intro k
    dsimp [sR]
    split_ifs with hk0
    · exact hPR_m1
    · exact hsR_int_root _
  have hPR_factor : PR = C PR.leadingCoeff * ∏ i, (X - C (sR i)) := by
    have hmon_prod : (∏ i, (X - C (sR i))).Monic :=
      monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    have hprod_deg : (∏ i, (X - C (sR i))).natDegree = K := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]; simp
    let diff := PR - C PR.leadingCoeff * ∏ i, (X - C (sR i))
    by_cases hd0 : diff = 0
    · linear_combination hd0
    · exfalso
      have hdiff_deg : diff.natDegree < K := by
        have hle : diff.natDegree ≤ K := by
          dsimp [diff]
          refine le_trans (natDegree_sub_le _ _) (max_le (le_of_eq hPR_degK) ?_)
          exact le_trans (natDegree_C_mul_le _ _) (le_of_eq hprod_deg)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hPR_lc : PR.coeff K = PR.leadingCoeff := by rw [← hPR_degK, coeff_natDegree]
          have hprod_lc : (∏ i, (X - C (sR i))).coeff K = 1 := by
            have h1 := hmon_prod.leadingCoeff
            rw [leadingCoeff, hprod_deg] at h1
            exact h1
          have hcK : diff.coeff K = 0 := by
            dsimp [diff]
            rw [coeff_sub, coeff_C_mul, hPR_lc, hprod_lc, mul_one, sub_self]
          exact leadingCoeff_ne_zero.mpr hd0 (by rw [← coeff_natDegree, heq, hcK])
      let Spts : Finset ℝ := univ.image sR
      have hcard : Spts.card = K := by
        rw [card_image_of_injective univ hsR_mono.injective, card_univ, Fintype.card_fin]
      have hsub : Spts.val ⊆ diff.roots := by
        rw [Multiset.subset_iff]
        intro x hx
        rcases mem_image.mp (Finset.mem_def.mpr hx) with ⟨i, _, rfl⟩
        apply (mem_roots hd0).mpr
        dsimp [diff]
        rw [IsRoot, eval_sub, eval_mul, eval_C, eval_prod, hsR_root i,
          prod_eq_zero (mem_univ i) (by simp), mul_zero, sub_zero]
      have hle : Spts.card ≤ diff.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset Spts.nodup).mpr hsub)
      have hroots := Polynomial.card_roots' diff
      omega
  have hPR_lc_ne : PR.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hPR_ne
  have hR_orth : ∀ q : ℝ[X], q.natDegree ≤ K - 2 → polyDefInt (q * ∏ i, (X - C (sR i))) = 0 := by
    intro q hq
    have hmul : C PR.leadingCoeff * (q * ∏ i : Fin K, (X - C (sR i))) = q * PR := by
      conv_rhs => rw [hPR_factor]
      ring
    have hparts := polyDefInt_iterated_parts (K - 1) q RR
      (fun j hj => ⟨(hRR_van j hj).2, (hRR_van j hj).1⟩)
    have hdq0 : Polynomial.derivative^[K - 1] q = 0 := by
      have hdeg_drop : ∀ (l : ℕ) (p : ℝ[X]), p = 0 ∨ p.natDegree < l → Polynomial.derivative^[l] p = 0 := by
        intro l
        induction l with
        | zero =>
          intro p hp
          rcases hp with rfl | hlt
          · simp
          · omega
        | succ l ihl =>
          intro p hp
          rw [Function.iterate_succ_apply Polynomial.derivative l p]
          rcases hp with rfl | hlt
          · simp
          · by_cases hdeg0 : p.natDegree = 0
            · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hdeg0
              rw [derivative_C]; exact ihl 0 (Or.inl rfl)
            · have h1 := natDegree_derivative_lt (by omega : p.natDegree ≠ 0)
              exact ihl _ (Or.inr (by omega))
      exact hdeg_drop (K - 1) q (Or.inr (by omega))
    rw [hdq0, zero_mul] at hparts
    have hz0 : polyDefInt 0 = 0 := by
      simpa using polyDefInt_eq_of_derivative_eq 0 0 derivative_zero
    rw [hz0, mul_zero] at hparts
    have hscaled : PR.leadingCoeff * polyDefInt (q * ∏ i, (X - C (sR i))) = 0 := by
      rw [← polyDefInt_C_mul, hmul]; exact hparts
    exact (mul_eq_zero.mp hscaled).resolve_left hPR_lc_ne
  have hsR_abs : ∀ i, |sR i| ≤ 1 := by
    intro i
    dsimp [sR]
    split_ifs with hi0
    · norm_num
    · exact abs_le.mpr ⟨(hsR_int_in _).1.le, (hsR_int_in _).2.le⟩
  have hsR_lt : ∀ i, sR i < 1 := by
    intro i
    dsimp [sR]
    split_ifs with hi0
    · norm_num
    · exact (hsR_int_in _).2
  obtain ⟨hexR, hsumR, hposR⟩ := p1_quasi_orthog_quadrature_exact hK (K - 2) sR hsR_mono.injective hR_orth
  refine ⟨sR, hsR_mono, hsR_0, hsR_abs, hsR_lt, fun p hp => hexR p (by omega), hsumR, hposR (by omega), ?_⟩
  -- the endpoint weight
  set i0 : Fin K := ⟨0, by omega⟩
  set G : ℝ[X] := ∏ j ∈ univ.erase i0, (X - C (sR j)) with hG
  set H := radauH K
  set sg : ℝ := (-1) ^ (K - 1)
  have hsg : sg ≠ 0 := pow_ne_zero _ (by norm_num)
  have hRRform : RR = C sg * ((X - C 1) ^ (K - 1) * (X + C 1) ^ K) := by
    dsimp [RR]
    rw [h1mX, show (1 + X : ℝ[X]) = X + C 1 by rw [C_1]; ring, neg_pow]
    simp only [sg, C_pow, C_neg, C_1]
    ring
  have hPRH : PR = C sg * ((X + C 1) * H) := by
    dsimp [PR]
    rw [hRRform, iterate_derivative_C_mul, radau_leibniz K (by omega)]
  have hprod : ∏ i, (X - C (sR i)) = (X + C 1) * G := by
    rw [← mul_prod_erase univ (fun i => X - C (sR i)) (mem_univ i0)]
    simp only [i0, hsR_0, C_neg, sub_neg_eq_add]
    rfl
  have hX1 : (X + C 1 : ℝ[X]) ≠ 0 := X_add_C_ne_zero 1
  have hGH : C PR.leadingCoeff * G = C sg * H := by
    have h : C sg * ((X + C 1) * H) = C PR.leadingCoeff * ((X + C 1) * G) := by
      rw [← hPRH, ← hprod]; exact hPR_factor
    have h2 : (X + C 1) * (C PR.leadingCoeff * G) = (X + C 1) * (C sg * H) := by
      linear_combination -h
    exact mul_left_cancel₀ hX1 h2
  have hev := congrArg (eval (-1)) hGH
  simp only [eval_mul, eval_C] at hev
  have hint := congrArg polyDefInt hGH
  rw [polyDefInt_C_mul, polyDefInt_C_mul] at hint
  have hHev := radauH_eval K (by omega)
  have hHint := radauH_integral K (by omega)
  have hlag : lagrangeBasis sR i0 = C ((G.eval (-1))⁻¹) * G := by
    unfold lagrangeBasis
    rw [prod_mul_distrib, ← map_prod C, prod_inv_distrib, hG, eval_prod]
    simp only [eval_sub, eval_X, eval_C, i0, hsR_0]
  have hHe0 : H.eval (-1) ≠ 0 := by
    rw [hHev]; exact mul_ne_zero (by exact_mod_cast (Nat.factorial_pos K).ne') (pow_ne_zero _ (by norm_num))
  have hGe0 : G.eval (-1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hev
    exact hHe0 ((mul_eq_zero.1 hev.symm).resolve_left hsg)
  rw [hlag, polyDefInt_C_mul]
  have hlc := hPR_lc_ne
  have hratio : polyDefInt G / G.eval (-1) = polyDefInt H / H.eval (-1) := by
    rw [div_eq_div_iff hGe0 hHe0]
    have e1 : polyDefInt G = sg * polyDefInt H / PR.leadingCoeff := by
      rw [eq_div_iff hlc]; linarith
    have e2 : G.eval (-1) = sg * H.eval (-1) / PR.leadingCoeff := by
      rw [eq_div_iff hlc]; linarith
    rw [e1, e2]
    field_simp
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hfac : (K.factorial : ℝ) = K * (K - 1).factorial := by
    have := Nat.mul_factorial_pred (show K ≠ 0 by omega)
    exact_mod_cast this.symm
  have hneg2 : ((-2 : ℝ)) ^ (K - 1) = (-1) ^ (K - 1) * 2 ^ (K - 1) := by rw [← mul_pow]; norm_num
  have h2K : (2 : ℝ) ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
  have hf0 : (0 : ℝ) < (K - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hs0 : ((-1 : ℝ)) ^ (K - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  calc (G.eval (-1))⁻¹ * polyDefInt G / 2 = (polyDefInt G / G.eval (-1)) / 2 := by ring
    _ = (polyDefInt H / H.eval (-1)) / 2 := by rw [hratio]
    _ = 1 / (K : ℝ) ^ 2 := by
      rw [hHint, hHev, hfac, hneg2, h2K]
      field_simp

end Paper1Revision41
