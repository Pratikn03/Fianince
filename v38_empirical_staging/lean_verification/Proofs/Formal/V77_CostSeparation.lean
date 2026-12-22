import Mathlib
import Proofs.Formal.V77_PriceLaws
import Proofs.Formal.V77_TargetNumbers

/-!
# Main Theorem `n:cost` (The cost of composition), all clauses for one and the same pair

`cost_of_composition` is the printed theorem. For every `K ≥ 2` the pair is the affine image on `[r_c - Δ, r_c + Δ]` of
the `K`-point Gauss–Legendre and Gauss–Radau rules (Part 1). Parts of the statement:

* `W1` is the Wasserstein-1 distance of finite-support measures (least transport cost over couplings), defined here;
  `W1_pop_ge` is the lower bound `c_K W Δ`, with `c_K = |gap of the moments of order 2K-1|/(2K-1)`.
* `‖k(M₁) - k(M₂)‖₂ ≤ C W Δ^(2K-1)`.
* `N ≥ γ σ² Δ^{-(4K-2)}` for `N` reset records: `N` independent unit-impulse responses, each read at `L` lags with
  independent `N(0, σ²)` errors (the paper's idealized reset records). `L` is arbitrary and `γ` does not depend on it.
* `T ≥ γ Δ^{-(4K-2)}` for `T` consecutive prices of the stationary process with i.i.d. Gaussian news and an infinite
  past. The passive bound has no `σ²`, because the news variance scales signal and noise alike.

Differences from print. Tests are nonrandomized events. `C` and `γ` depend on `(K, r_c, W, a, κ)` only, as printed; the
printed bound `r̄` is not needed, because the printed Schur condition already keeps the budgets of both economies below
`(1 + a + κW/(1 - r_c))/2 < 1` (`budget_pop_lt`, which uses that both rules have mean zero). `0 ≤ a` and `0 < κ` are the
standing assumptions of the main text. The remark in the text before the theorem that the largest-group weights of
the two rules differ by order `W/K²` is not part of the theorem and is not proved here.
-/

namespace V77GaussRadau

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

/-! ## Part 1. The `K`-point Gauss–Legendre and left Gauss–Radau rules, for every `K ≥ 2`

Copied from `research_extension/current_manuscript_lean_20261008/CurrentProofs/
Paper1QuadratureAndStatisticalClosure.lean` (lines 175–1065; the two bundles build separately). Changes: the namespace,
the lemma `polyDefInt_eq_integral`, and two added conclusions of `p1_gauss_radau_general_K_exists`, which say that the
rules integrate against the uniform probability on `[-1, 1]` exactly up to degree `2K - 1` (Gauss) and `2K - 2`
(Radau, with a node at `-1`). These conditions characterize the two rules. -/

open Finset BigOperators Polynomial Filter Topology


/-! ## 2. General-`K` Gauss–Legendre & Gauss–Radau Quadrature via Rodrigues + Rolle -/

/-- Formal polynomial antiderivative on `ℝ[X]`. -/
noncomputable def polyAnti (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ range (p.natDegree + 1), C (p.coeff k / (k + 1 : ℝ)) * X ^ (k + 1)

theorem p1_poly_hasDerivAt (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t : ℝ => p.eval t) (p.derivative.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add, derivative_add] using hp.fun_add hq
  | monomial n a =>
    rcases n with _ | k
    · simpa using hasDerivAt_const x a
    · have h1 : HasDerivAt (fun t : ℝ => a * t ^ (k + 1)) (a * ((k + 1 : ℕ) : ℝ) * x ^ k) x := by
        simpa [mul_assoc] using ((hasDerivAt_id' x).pow (k + 1)).const_mul a
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [eval_monomial]) |>.congr_deriv ?_
      rw [derivative_monomial, eval_monomial]
      push_cast; ring

theorem polyAnti_derivative (p : ℝ[X]) : (polyAnti p).derivative = p := by
  unfold polyAnti
  rw [derivative_sum]
  have hterm : ∀ k : ℕ, (C (p.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)).derivative = C (p.coeff k) * X ^ k := by
    intro k
    rw [derivative_C_mul_X_pow, Nat.add_sub_cancel]
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [div_mul_cancel₀ _ hne]
  simp_rw [hterm]
  apply Polynomial.ext
  intro n
  rw [finsetSum_coeff]
  by_cases hn : n ≤ p.natDegree
  · rw [sum_eq_single n]
    · simp
    · intro k _ hkn; simp [coeff_C_mul, coeff_X_pow, Ne.symm hkn]
    · intro hmem; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hn)) hmem
  · rw [sum_eq_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
    intro k hk
    have hkle : k ≤ p.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hne : n ≠ k := by omega
    simp [coeff_C_mul, coeff_X_pow, hne]

/-- Algebraic definite integral `∫_{-1}^1 p(x) dx = F(1) - F(-1)`. -/
noncomputable def polyDefInt (p : ℝ[X]) : ℝ :=
  (polyAnti p).eval 1 - (polyAnti p).eval (-1)

theorem polyDefInt_eq_of_derivative_eq (F : ℝ[X]) (p : ℝ[X]) (hF : F.derivative = p) :
    polyDefInt p = F.eval 1 - F.eval (-1) := by
  unfold polyDefInt
  have hd0 : (polyAnti p - F).derivative = 0 := by
    rw [derivative_sub, polyAnti_derivative, hF, sub_self]
  have hdeg0 : (polyAnti p - F).natDegree = 0 :=
    (Polynomial.derivative_eq_zero.mp hd0)
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
  have heq : polyAnti p = F + C c := by
    have : C c = polyAnti p - F := hc
    linear_combination -this
  rw [heq]
  simp [eval_add, eval_C]

theorem polyDefInt_add (p q : ℝ[X]) : polyDefInt (p + q) = polyDefInt p + polyDefInt q := by
  have h := polyDefInt_eq_of_derivative_eq (polyAnti p + polyAnti q) (p + q)
    (by rw [derivative_add, polyAnti_derivative, polyAnti_derivative])
  rw [h]
  unfold polyDefInt
  simp [eval_add]
  ring

theorem polyDefInt_sub (p q : ℝ[X]) : polyDefInt (p - q) = polyDefInt p - polyDefInt q := by
  have h := polyDefInt_eq_of_derivative_eq (polyAnti p - polyAnti q) (p - q)
    (by rw [derivative_sub, polyAnti_derivative, polyAnti_derivative])
  rw [h]
  unfold polyDefInt
  simp [eval_sub]
  ring

theorem polyDefInt_C_mul (c : ℝ) (p : ℝ[X]) : polyDefInt (C c * p) = c * polyDefInt p := by
  have h := polyDefInt_eq_of_derivative_eq (C c * polyAnti p) (C c * p)
    (by rw [derivative_C_mul, polyAnti_derivative])
  rw [h]
  unfold polyDefInt
  simp [eval_mul, eval_C]
  ring

theorem polyDefInt_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    polyDefInt (∑ i ∈ s, f i) = ∑ i ∈ s, polyDefInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := polyDefInt_eq_of_derivative_eq 0 0 derivative_zero
    simpa using h0
  | @insert a s ha ih =>
    rw [sum_insert ha, polyDefInt_add, ih, sum_insert ha]

theorem polyDefInt_one : polyDefInt 1 = 2 := by
  have h := polyDefInt_eq_of_derivative_eq X 1 derivative_X
  rw [h]; simp; norm_num

/-- Algebraic integration by parts on `[-1, 1]`. -/
theorem polyDefInt_parts (u v : ℝ[X]) :
    polyDefInt (u * v.derivative) =
      (u * v).eval 1 - (u * v).eval (-1) - polyDefInt (u.derivative * v) := by
  have h := polyDefInt_eq_of_derivative_eq (u * v) (u.derivative * v + u * v.derivative)
    derivative_mul
  have hadd := polyDefInt_add (u.derivative * v) (u * v.derivative)
  linarith

/-- Iterated integration by parts when `v, v', …, v^{(k-1)}` vanish at `±1`. -/
theorem polyDefInt_iterated_parts : ∀ (k : ℕ) (u P : ℝ[X]),
    (∀ j < k, (Polynomial.derivative^[j] P).eval 1 = 0 ∧ (Polynomial.derivative^[j] P).eval (-1) = 0) →
    polyDefInt (u * (Polynomial.derivative^[k] P)) =
      (-1 : ℝ) ^ k * polyDefInt ((Polynomial.derivative^[k] u) * P)
  | 0, u, P, _ => by simp
  | k + 1, u, P, hvan => by
    have hstep : Polynomial.derivative^[k + 1] P = (Polynomial.derivative^[k] P).derivative :=
      Function.iterate_succ_apply' Polynomial.derivative k P
    rw [hstep, polyDefInt_parts]
    obtain ⟨he1, hem1⟩ := hvan k (Nat.lt_succ_self k)
    simp only [eval_mul, he1, hem1, mul_zero, sub_zero, zero_sub]
    have ih := polyDefInt_iterated_parts k u.derivative P (fun j hj => hvan j (Nat.lt_succ_of_lt hj))
    rw [ih, Function.iterate_succ_apply Polynomial.derivative k u]
    ring

/-- Strict positivity of `polyDefInt p` when `p(x) > 0` on `(-1, 1)`. -/
theorem polyDefInt_pos_of_pos_Ioo (p : ℝ[X]) (hpos : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < p.eval x) :
    0 < polyDefInt p := by
  unfold polyDefInt
  have hsm : StrictMonoOn (fun x => (polyAnti p).eval x) (Set.Icc (-1 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 1)
    · exact (polyAnti p).continuous.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [(p1_poly_hasDerivAt (polyAnti p) x).deriv, polyAnti_derivative]
      exact hpos x hx
  have hlt := hsm ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (-1 : ℝ) < 1)
  linarith

/-- Strict positivity of `polyDefInt (p ^ 2)` for every nonzero polynomial `p ≠ 0`. -/
theorem polyDefInt_sq_pos (p : ℝ[X]) (hp : p ≠ 0) : 0 < polyDefInt (p ^ 2) := by
  unfold polyDefInt
  let F : ℝ → ℝ := fun x => (polyAnti (p ^ 2)).eval x
  have hF_deriv : ∀ x : ℝ, HasDerivAt F ((p.eval x) ^ 2) x := by
    intro x
    have h := p1_poly_hasDerivAt (polyAnti (p ^ 2)) x
    rw [polyAnti_derivative] at h
    simpa [F, eval_pow] using h
  have hmono : Monotone F := by
    apply monotone_of_deriv_nonneg (fun x => (hF_deriv x).differentiableAt)
    intro x
    rw [(hF_deriv x).deriv]
    exact sq_nonneg _
  have hex_x0 : ∃ x0 ∈ Set.Ioo (-1 : ℝ) 1, p.eval x0 ≠ 0 := by
    by_contra hall
    push Not at hall
    let N := p.natDegree + 1
    let pts : Fin N → ℝ := fun k => -1 + ((k.1 : ℝ) + 1) / ((N : ℝ) + 1)
    have hinj : Function.Injective pts := by
      intro i j hij
      dsimp [pts] at hij
      have hden : (N : ℝ) + 1 ≠ 0 := by positivity
      have h1 : ((i.1 : ℝ) + 1) / ((N : ℝ) + 1) = ((j.1 : ℝ) + 1) / ((N : ℝ) + 1) := by linarith
      have h2 : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := (div_left_inj' hden).mp h1
      have h3 : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective h3)
    have hmem : ∀ k : Fin N, pts k ∈ Set.Ioo (-1 : ℝ) 1 := by
      intro k
      dsimp [pts]
      have hklt : (k.1 : ℝ) + 1 < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.2
      have hden : 0 < (N : ℝ) + 1 := by positivity
      have hdiv_pos : 0 < ((k.1 : ℝ) + 1) / ((N : ℝ) + 1) := div_pos (by positivity) hden
      have hdiv_lt : ((k.1 : ℝ) + 1) / ((N : ℝ) + 1) < 2 := by
        have : ((k.1 : ℝ) + 1) / ((N : ℝ) + 1) < 1 := (div_lt_one hden).mpr hklt
        linarith
      exact ⟨by linarith, by linarith⟩
    let Spts : Finset ℝ := univ.image pts
    have hcard : Spts.card = N := by
      rw [card_image_of_injective univ hinj, card_univ, Fintype.card_fin]
    have hsub : Spts.val ⊆ p.roots := by
      rw [Multiset.subset_iff]
      intro x hx
      rcases mem_image.mp (Finset.mem_def.mpr hx) with ⟨k, _, rfl⟩
      exact (mem_roots hp).mpr (hall (pts k) (hmem k))
    have hle : Spts.card ≤ p.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset Spts.nodup).mpr hsub)
    have hroots := Polynomial.card_roots' p
    omega
  obtain ⟨x0, ⟨hx0_lo, hx0_hi⟩, hx0_ne⟩ := hex_x0
  have hpos0 : 0 < (p.eval x0) ^ 2 := sq_pos_of_ne_zero hx0_ne
  have hcont : ContinuousAt (fun x => (p.eval x) ^ 2) x0 :=
    (p.continuous.pow 2).continuousAt
  have hev : ∀ᶠ x in 𝓝 x0, 0 < (p.eval x) ^ 2 := hcont.eventually (lt_mem_nhds hpos0)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ0, hδ0, hball⟩
  let δ := min (δ0 / 2) (min ((x0 - (-1)) / 2) ((1 - x0) / 2))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    refine lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ_lt0 : δ < δ0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hlo : -1 ≤ x0 - δ := by
    have : δ ≤ (x0 - (-1)) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hhi : x0 + δ ≤ 1 := by
    have : δ ≤ (1 - x0) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hsmono : StrictMonoOn F (Set.Icc (x0 - δ) (x0 + δ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (x0 - δ) (x0 + δ))
    · exact (polyAnti (p ^ 2)).continuous.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hF_deriv x).deriv]
      apply hball
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 : F (-1) ≤ F (x0 - δ) := hmono hlo
  have h2 : F (x0 - δ) < F (x0 + δ) :=
    hsmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have h3 : F (x0 + δ) ≤ F 1 := hmono hhi
  linarith

/-- Multiplicity drop under differentiation: `(X - C r)^(m + 1) ∣ P → (X - C r)^m ∣ P.derivative`. -/
lemma p1_pow_sub_C_dvd_derivative (r : ℝ) : ∀ (m : ℕ) (P : ℝ[X]),
    (X - C r) ^ (m + 1) ∣ P → (X - C r) ^ m ∣ P.derivative
  | 0, _, _ => one_dvd _
  | m + 1, P, ⟨Q, hQ⟩ => by
    rw [hQ, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
    have hpow : (X - C r) ^ (m + 1 + 1) = (X - C r) ^ (m + 1) * (X - C r) := pow_succ _ (m + 1)
    rw [hpow]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _)

lemma p1_pow_sub_C_dvd_iterate_deriv (r : ℝ) : ∀ (j m : ℕ) (P : ℝ[X]),
    j ≤ m → (X - C r) ^ m ∣ P → (X - C r) ^ (m - j) ∣ (Polynomial.derivative^[j] P)
  | 0, m, P, _, hdvd => by simpa using hdvd
  | j + 1, m, P, hjm, hdvd => by
    have ih := p1_pow_sub_C_dvd_iterate_deriv r j m P (by omega) hdvd
    have heq : m - j = (m - (j + 1)) + 1 := by omega
    rw [heq] at ih
    rw [Function.iterate_succ_apply' Polynomial.derivative j P]
    exact p1_pow_sub_C_dvd_derivative r (m - (j + 1)) _ ih

lemma p1_eval_eq_zero_of_dvd_sub_C {r : ℝ} {P : ℝ[X]} (hdvd : (X - C r) ^ 1 ∣ P) :
    P.eval r = 0 := by
  rcases hdvd with ⟨Q, hQ⟩
  rw [pow_one] at hQ
  rw [hQ, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]

/-- Rolle's theorem step for polynomials: `m + 1` strictly ordered roots produce `m` strictly
ordered roots of `P.derivative` in the open interval `(z 0, z m)`. -/
lemma p1_rolle_poly_step {m : ℕ} (P : ℝ[X]) (z : Fin (m + 1) → ℝ)
    (hz_mono : StrictMono z) (hz_root : ∀ i, P.eval (z i) = 0) :
    ∃ w : Fin m → ℝ, StrictMono w ∧
      (∀ i : Fin m, z i.castSucc < w i ∧ w i < z i.succ) ∧
      (∀ i : Fin m, P.derivative.eval (w i) = 0) := by
  have hex : ∀ i : Fin m, ∃ c ∈ Set.Ioo (z i.castSucc) (z i.succ), P.derivative.eval c = 0 := by
    intro i
    have hlt : z i.castSucc < z i.succ := hz_mono Fin.castSucc_lt_succ
    obtain ⟨c, hc_mem, hc_d⟩ := exists_deriv_eq_zero hlt P.continuousOn
      ((hz_root i.castSucc).trans (hz_root i.succ).symm)
    rw [(p1_poly_hasDerivAt P c).deriv] at hc_d
    exact ⟨c, hc_mem, hc_d⟩
  choose w hw_mem hw_root using hex
  refine ⟨w, ?_, hw_mem, hw_root⟩
  intro i j hij
  have h1 : w i < z i.succ := (hw_mem i).2
  have h2 : z i.succ ≤ z j.castSucc := by
    have hij' : (i.succ : Fin (m + 1)) ≤ j.castSucc := by
      rw [Fin.le_iff_val_le_val]; exact hij
    exact hz_mono.monotone hij'
  have h3 : z j.castSucc < w j := (hw_mem j).1
  exact lt_trans (lt_of_lt_of_le h1 h2) h3

/-- Iterated Rolle lemma with persistent boundary roots `-1` and `+1`. -/
lemma p1_iterated_rolle_interior (P : ℝ[X]) : ∀ (j : ℕ),
    (∀ l < j, (Polynomial.derivative^[l] P).eval (-1) = 0 ∧ (Polynomial.derivative^[l] P).eval 1 = 0) →
    ∃ w : Fin j → ℝ, StrictMono w ∧ (∀ i, -1 < w i ∧ w i < 1) ∧
      (∀ i, (Polynomial.derivative^[j] P).eval (w i) = 0)
  | 0, _ => ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | j + 1, hvan => by
    obtain ⟨w, hw_mono, hw_in, hw_root⟩ :=
      p1_iterated_rolle_interior P j (fun l hl => hvan l (Nat.lt_succ_of_lt hl))
    obtain ⟨hm1, hp1⟩ := hvan j (Nat.lt_succ_self j)
    -- Build `z : Fin (j + 2) → ℝ` as `[-1, w_0, ..., w_{j-1}, 1]`
    let z : Fin (j + 2) → ℝ := fun k =>
      if hk0 : k.1 = 0 then -1
      else if hk1 : k.1 = j + 1 then 1
      else w ⟨k.1 - 1, by omega⟩
    have hz_mono : StrictMono z := by
      intro a b hab
      have hab_val : a.1 < b.1 := hab
      dsimp [z]
      split_ifs with ha0 hb0 hb1 ha1 hb0' hb1'
      · omega
      · linarith
      · exact (hw_in ⟨b.1 - 1, by omega⟩).1
      · omega
      · omega
      · omega
      · omega
      · exact (hw_in ⟨a.1 - 1, by omega⟩).2
      · exact hw_mono (show (⟨a.1 - 1, _⟩ : Fin j) < ⟨b.1 - 1, _⟩ by
          rw [Fin.lt_def]; dsimp; omega)
    have hz_root : ∀ k : Fin (j + 2), (Polynomial.derivative^[j] P).eval (z k) = 0 := by
      intro k
      dsimp [z]
      split_ifs with hk0 hk1
      · exact hm1
      · exact hp1
      · exact hw_root _
    obtain ⟨w', hw'_mono, hw'_in, hw'_root⟩ := p1_rolle_poly_step (Polynomial.derivative^[j] P) z hz_mono hz_root
    refine ⟨w', hw'_mono, ?_, ?_⟩
    · intro i
      have hlo : -1 ≤ z i.castSucc := by
        have h0 : z ⟨0, by omega⟩ = -1 := rfl
        rw [← h0]
        exact hz_mono.monotone (Fin.zero_le _)
      have hhi : z i.succ ≤ 1 := by
        have hlast : z (Fin.last (j + 1)) = 1 := by
          dsimp [z, Fin.last]
          have hne : j + 1 ≠ 0 := by omega
          simp [hne]
        rw [← hlast]
        exact hz_mono.monotone (Fin.le_last _)
      exact ⟨lt_of_le_of_lt hlo (hw'_in i).1, lt_of_lt_of_le (hw'_in i).2 hhi⟩
    · intro i
      rw [Function.iterate_succ_apply' Polynomial.derivative j P]
      exact hw'_root i

/-- Lagrange basis polynomial `ℓ_i(x) = ∏_{j ≠ i} (X - s_j) / (s_i - s_j)`. -/
noncomputable def lagrangeBasis {K : ℕ} (s : Fin K → ℝ) (i : Fin K) : ℝ[X] :=
  ∏ j ∈ univ.erase i, C ((s i - s j)⁻¹) * (X - C (s j))

lemma lagrangeBasis_eval_same {K : ℕ} (s : Fin K → ℝ) (hs : Function.Injective s) (i : Fin K) :
    (lagrangeBasis s i).eval (s i) = 1 := by
  unfold lagrangeBasis
  rw [eval_prod]
  refine prod_eq_one (fun j hj => ?_)
  have hne : s i - s j ≠ 0 := sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (hs h.symm))
  simp [eval_mul, eval_C, eval_sub, eval_X, inv_mul_cancel₀ hne]

lemma lagrangeBasis_eval_other {K : ℕ} (s : Fin K → ℝ) (i k : Fin K) (hik : k ≠ i) :
    (lagrangeBasis s i).eval (s k) = 0 := by
  unfold lagrangeBasis
  rw [eval_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨hik, mem_univ k⟩) (by simp)

lemma lagrangeBasis_natDegree_le {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ) (i : Fin K) :
    (lagrangeBasis s i).natDegree ≤ K - 1 := by
  unfold lagrangeBasis
  calc (∏ j ∈ univ.erase i, C ((s i - s j)⁻¹) * (X - C (s j))).natDegree
      ≤ ∑ j ∈ univ.erase i, (C ((s i - s j)⁻¹) * (X - C (s j))).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ univ.erase i, 1 := by
        refine sum_le_sum (fun j _ => ?_)
        exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_sub_C])
    _ = K - 1 := by simp [card_erase_of_mem (mem_univ i)]

/-- Exact polynomial interpolation identity: for `deg r < K`, `r = ∑_i C(r(s_i)) * ℓ_i`. -/
lemma lagrange_interp_eq {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ) (hs : Function.Injective s)
    (r : ℝ[X]) (hr : r.natDegree < K) :
    r = ∑ i : Fin K, C (r.eval (s i)) * lagrangeBasis s i := by
  set L := ∑ i : Fin K, C (r.eval (s i)) * lagrangeBasis s i
  by_contra hne
  have hsub_ne : r - L ≠ 0 := sub_ne_zero.mpr hne
  have hL_deg : L.natDegree ≤ K - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
    exact le_trans (natDegree_C_mul_le _ _) (lagrangeBasis_natDegree_le hK s i)
  have hdiff_deg : (r - L).natDegree < K :=
    lt_of_le_of_lt (natDegree_sub_le r L) (max_lt hr (by omega))
  have heval0 : ∀ i : Fin K, (r - L).eval (s i) = 0 := by
    intro i
    simp only [L, eval_sub, eval_finsetSum, eval_mul, eval_C]
    rw [sum_eq_single i]
    · rw [lagrangeBasis_eval_same s hs i, mul_one, sub_self]
    · intro k _ hki
      rw [lagrangeBasis_eval_other s k i (Ne.symm hki), mul_zero]
    · intro h; exact absurd (mem_univ i) h
  let Spts : Finset ℝ := univ.image s
  have hcard : Spts.card = K := by
    rw [card_image_of_injective univ hs, card_univ, Fintype.card_fin]
  have hsub : Spts.val ⊆ (r - L).roots := by
    rw [Multiset.subset_iff]
    intro x hx
    rcases mem_image.mp (Finset.mem_def.mpr hx) with ⟨i, _, rfl⟩
    exact (mem_roots hsub_ne).mpr (heval0 i)
  have hle : Spts.card ≤ (r - L).roots.card := Multiset.card_le_card ((Multiset.le_iff_subset Spts.nodup).mpr hsub)
  have hroots := Polynomial.card_roots' (r - L)
  omega

/-- **Orthogonal / quasi-orthogonal quadrature exactness theorem (Proposition 7.1(ii) & Theorem 5.1).** -/
theorem p1_quasi_orthog_quadrature_exact {K : ℕ} (hK : 2 ≤ K) (m : ℕ)
    (s : Fin K → ℝ) (hs : Function.Injective s)
    (horth : ∀ q : ℝ[X], q.natDegree ≤ m → polyDefInt (q * ∏ i, (X - C (s i))) = 0) :
    let w : Fin K → ℝ := fun i => polyDefInt (lagrangeBasis s i) / 2
    (∀ p : ℝ[X], p.natDegree ≤ K + m → ∑ i, w i * p.eval (s i) = polyDefInt p / 2) ∧
    (∑ i, w i = 1) ∧
    (K - 2 ≤ m → ∀ i, 0 < w i) := by
  intro w
  let ω : ℝ[X] := ∏ i, (X - C (s i))
  have hω_monic : ω.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (s i))
  have hω_deg : ω.natDegree = K := by
    unfold ω; rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (s i))]; simp
  have hω_eval : ∀ i, ω.eval (s i) = 0 := fun i => by
    unfold ω; rw [eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)
  have hexact_low : ∀ r : ℝ[X], r.natDegree < K → ∑ i, w i * r.eval (s i) = polyDefInt r / 2 := by
    intro r hr
    have hinterp := lagrange_interp_eq (by omega) s hs r hr
    conv_rhs => rw [hinterp]
    rw [polyDefInt_sum]
    simp_rw [polyDefInt_C_mul]
    rw [sum_div]
    refine sum_congr rfl (fun i _ => ?_)
    dsimp [w]; ring
  have hexact : ∀ p : ℝ[X], p.natDegree ≤ K + m → ∑ i, w i * p.eval (s i) = polyDefInt p / 2 := by
    intro p hp
    let q := p /ₘ ω
    let r := p %ₘ ω
    have hdecomp : r + ω * q = p := modByMonic_add_div p ω
    have hr_deg : r.natDegree < K := by
      by_cases hr0 : r = 0
      · rw [hr0, natDegree_zero]; omega
      · have hlt := degree_modByMonic_lt p hω_monic
        rw [degree_eq_natDegree hr0, degree_eq_natDegree hω_monic.ne_zero, hω_deg] at hlt
        exact_mod_cast hlt
    have heval_eq : ∀ i, p.eval (s i) = r.eval (s i) := by
      intro i
      rw [← hdecomp, eval_add, eval_mul, hω_eval i, zero_mul, add_zero]
    simp_rw [heval_eq]
    rw [hexact_low r hr_deg]
    by_cases hq0 : q = 0
    · have hp_eq : p = r := by rw [← hdecomp, hq0, mul_zero, add_zero]
      rw [hp_eq]
    · have hq_deg : q.natDegree ≤ m := by
        have hmul_deg : (ω * q).natDegree = K + q.natDegree := by
          rw [natDegree_mul hω_monic.ne_zero hq0, hω_deg]
        have hwq_eq : ω * q = p - r := by linear_combination hdecomp
        have hle : (ω * q).natDegree ≤ max p.natDegree r.natDegree := by
          rw [hwq_eq]; exact natDegree_sub_le p r
        omega
      have hint_zero : polyDefInt (q * ω) = 0 := horth q hq_deg
      have hp_int : polyDefInt p = polyDefInt r := by
        rw [← hdecomp, polyDefInt_add, mul_comm ω q, hint_zero, add_zero]
      rw [hp_int]
  have hsum1 : ∑ i, w i = 1 := by
    have h1 := hexact 1 (by rw [natDegree_one]; omega)
    simp only [eval_one, mul_one, polyDefInt_one] at h1
    linarith
  refine ⟨hexact, hsum1, fun hm i => ?_⟩
  let ell := lagrangeBasis s i
  have hell_ne : ell ≠ 0 := by
    intro h0
    have h1 : ell.eval (s i) = 1 := lagrangeBasis_eval_same s hs i
    rw [h0, eval_zero] at h1
    norm_num at h1
  have hsq_deg : (ell ^ 2).natDegree ≤ K + m := by
    have hd1 : ell.natDegree ≤ K - 1 := lagrangeBasis_natDegree_le (by omega) s i
    have hd2 : (ell ^ 2).natDegree ≤ 2 * (K - 1) := by
      rw [sq]; exact le_trans natDegree_mul_le (by omega)
    omega
  have hquad := hexact (ell ^ 2) hsq_deg
  have hsingle : ∑ j, w j * (ell ^ 2).eval (s j) = w i := by
    rw [sum_eq_single i]
    · rw [eval_pow, lagrangeBasis_eval_same s hs i]; ring
    · intro j _ hji
      rw [eval_pow, lagrangeBasis_eval_other s i j hji]; ring
    · intro h; exact absurd (mem_univ i) h
  rw [hsingle] at hquad
  rw [hquad]
  exact div_pos (polyDefInt_sq_pos ell hell_ne) (by norm_num)

/-- Iterated derivative degree and nonvanishing for monic/leading-nonzero polynomials. -/
lemma p1_iterate_deriv_natDegree : ∀ (k : ℕ) (P : ℝ[X]),
    k ≤ P.natDegree → P ≠ 0 →
    (Polynomial.derivative^[k] P).natDegree = P.natDegree - k ∧ (Polynomial.derivative^[k] P) ≠ 0
  | 0, P, _, hP => ⟨by simp, hP⟩
  | k + 1, P, hk, hP => by
    obtain ⟨hdeg, hne⟩ := p1_iterate_deriv_natDegree k P (by omega) hP
    rw [Function.iterate_succ_apply' Polynomial.derivative k P]
    have hpos : 1 ≤ (Polynomial.derivative^[k] P).natDegree := by omega
    have hlead_ne : (Polynomial.derivative^[k] P).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
    set d := (Polynomial.derivative^[k] P).natDegree
    have hcoeff : (Polynomial.derivative^[k] P).derivative.coeff (d - 1) =
        (Polynomial.derivative^[k] P).coeff d * (d : ℝ) := by
      have hd : d - 1 + 1 = d := by omega
      rw [coeff_derivative, hd]
      have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hd
      rw [hcast]
    have hc_ne : (Polynomial.derivative^[k] P).derivative.coeff (d - 1) ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero hlead_ne (by positivity)
    have hle : (Polynomial.derivative^[k] P).derivative.natDegree ≤ d - 1 :=
      natDegree_derivative_le _
    have hge : d - 1 ≤ (Polynomial.derivative^[k] P).derivative.natDegree :=
      le_natDegree_of_ne_zero hc_ne
    have hdeg' : (Polynomial.derivative^[k] P).derivative.natDegree = P.natDegree - (k + 1) := by omega
    refine ⟨hdeg', ?_⟩
    intro h0; rw [h0, coeff_zero] at hc_ne; exact hc_ne rfl

/-- `polyDefInt p = ∫_{-1}^{1} p` (added here). -/
theorem polyDefInt_eq_integral (p : ℝ[X]) : polyDefInt p = ∫ x in (-1 : ℝ)..1, p.eval x := by
  have h : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun t => (polyAnti p).eval t) (p.eval x) x := fun x _ => by
    have := p1_poly_hasDerivAt (polyAnti p) x
    rwa [polyAnti_derivative] at this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (p.continuous.intervalIntegrable _ _)]; rfl

/-- **Theorem 5.1 & Proposition 7.1 (Existence of the `K`-point Gauss–Legendre & Gauss–Radau pair
for EVERY `K ≥ 2`, proved outright without external quadrature assumptions).** -/
theorem p1_gauss_radau_general_K_exists (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG wG sR wR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (∀ i, -1 < sG i ∧ sG i < 1) ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧
      (∀ i, 0 < wG i) ∧ (∀ i, 0 < wR i) ∧
      (∑ i, wG i = 1) ∧ (∑ i, wR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, wG i * sG i ^ j = ∑ i, wR i * sR i ^ j) ∧
      (∑ i, wG i * sG i ^ (2 * K - 1) ≠ ∑ i, wR i * sR i ^ (2 * K - 1)) ∧
      (∀ p : ℝ[X], p.natDegree ≤ 2 * K - 1 → ∑ i, wG i * p.eval (sG i) = (∫ x in (-1 : ℝ)..1, p.eval x) / 2) ∧
      (∀ p : ℝ[X], p.natDegree ≤ 2 * K - 2 → ∑ i, wR i * p.eval (sR i) = (∫ x in (-1 : ℝ)..1, p.eval x) / 2) := by
  -- 1. Gauss–Legendre from Rodrigues `R_G = (X - 1)^K * (X + 1)^K`
  let RG : ℝ[X] := (X - C 1) ^ K * (X + C 1) ^ K
  have hRG_monic : RG.Monic :=
    (monic_X_sub_C 1 |>.pow K).mul ((monic_X_add_C 1).pow K)
  have hRG_deg : RG.natDegree = 2 * K := by
    unfold RG
    rw [(monic_X_sub_C 1 |>.pow K).natDegree_mul ((monic_X_add_C 1).pow K),
      (monic_X_sub_C 1).natDegree_pow K, (monic_X_add_C 1).natDegree_pow K,
      natDegree_X_sub_C, natDegree_X_add_C]
    ring
  have hRG_van : ∀ j < K, (Polynomial.derivative^[j] RG).eval (-1) = 0 ∧
      (Polynomial.derivative^[j] RG).eval 1 = 0 := by
    intro j hj
    have hdvd1 : (X - C 1) ^ (K - j) ∣ Polynomial.derivative^[j] RG :=
      p1_pow_sub_C_dvd_iterate_deriv 1 j K RG (by omega) (dvd_mul_right _ _)
    have hdvdm1 : (X - C (-1)) ^ (K - j) ∣ Polynomial.derivative^[j] RG := by
      have hrew : (X + C 1 : ℝ[X]) = X - C (-1) := by rw [C_neg, sub_neg_eq_add]
      exact p1_pow_sub_C_dvd_iterate_deriv (-1) j K RG (by omega) (by rw [← hrew]; exact dvd_mul_left _ _)
    have h1 : (X - C 1) ^ 1 ∣ Polynomial.derivative^[j] RG :=
      dvd_trans (pow_dvd_pow _ (by omega : 1 ≤ K - j)) hdvd1
    have hm1 : (X - C (-1)) ^ 1 ∣ Polynomial.derivative^[j] RG :=
      dvd_trans (pow_dvd_pow _ (by omega : 1 ≤ K - j)) hdvdm1
    exact ⟨p1_eval_eq_zero_of_dvd_sub_C hm1, p1_eval_eq_zero_of_dvd_sub_C h1⟩
  obtain ⟨sG, hsG_mono, hsG_in, hsG_root⟩ := p1_iterated_rolle_interior RG K hRG_van
  let PG : ℝ[X] := Polynomial.derivative^[K] RG
  obtain ⟨hPG_deg, hPG_ne⟩ := p1_iterate_deriv_natDegree K RG (by omega) hRG_monic.ne_zero
  have hPG_degK : PG.natDegree = K := by rw [hPG_deg, hRG_deg]; omega
  -- `PG = CPG * ∏ i, (X - C (sG i))` since `PG` has degree `K` and vanishes at the `K` distinct `sG i`!
  have hPG_factor : PG = C PG.leadingCoeff * ∏ i, (X - C (sG i)) := by
    have hmon_prod : (∏ i, (X - C (sG i))).Monic :=
      monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    have hprod_deg : (∏ i, (X - C (sG i))).natDegree = K := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]; simp
    let diff := PG - C PG.leadingCoeff * ∏ i, (X - C (sG i))
    by_cases hd0 : diff = 0
    · linear_combination hd0
    · exfalso
      have hdiff_deg : diff.natDegree < K := by
        have hle : diff.natDegree ≤ K := by
          dsimp [diff]
          refine le_trans (natDegree_sub_le _ _) (max_le (le_of_eq hPG_degK) ?_)
          exact le_trans (natDegree_C_mul_le _ _) (le_of_eq hprod_deg)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hPG_lc : PG.coeff K = PG.leadingCoeff := by rw [← hPG_degK, coeff_natDegree]
          have hprod_lc : (∏ i, (X - C (sG i))).coeff K = 1 := by
            have h1 := hmon_prod.leadingCoeff
            rw [leadingCoeff, hprod_deg] at h1
            exact h1
          have hcK : diff.coeff K = 0 := by
            dsimp [diff]
            rw [coeff_sub, coeff_C_mul, hPG_lc, hprod_lc, mul_one, sub_self]
          exact leadingCoeff_ne_zero.mpr hd0 (by rw [← coeff_natDegree, heq, hcK])
      let Spts : Finset ℝ := univ.image sG
      have hcard : Spts.card = K := by
        rw [card_image_of_injective univ hsG_mono.injective, card_univ, Fintype.card_fin]
      have hsub : Spts.val ⊆ diff.roots := by
        rw [Multiset.subset_iff]
        intro x hx
        rcases mem_image.mp (Finset.mem_def.mpr hx) with ⟨i, _, rfl⟩
        apply (mem_roots hd0).mpr
        dsimp [diff]
        rw [IsRoot, eval_sub, eval_mul, eval_C, eval_prod, hsG_root i,
          prod_eq_zero (mem_univ i) (by simp), mul_zero, sub_zero]
      have hle : Spts.card ≤ diff.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset Spts.nodup).mpr hsub)
      have hroots := Polynomial.card_roots' diff
      omega
  have hPG_lc_ne : PG.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hPG_ne
  have hG_orth : ∀ q : ℝ[X], q.natDegree ≤ K - 1 → polyDefInt (q * ∏ i, (X - C (sG i))) = 0 := by
    intro q hq
    have hmul : C PG.leadingCoeff * (q * ∏ i : Fin K, (X - C (sG i))) = q * PG := by
      conv_rhs => rw [hPG_factor]
      ring
    have hparts := polyDefInt_iterated_parts K q RG (fun j hj => ⟨(hRG_van j hj).2, (hRG_van j hj).1⟩)
    have hdq0 : Polynomial.derivative^[K] q = 0 := by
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
            · have hp0 : p ≠ 0 := fun h => by rw [h, natDegree_zero] at hdeg0; exact hdeg0 rfl
              have h1 := natDegree_derivative_lt (by omega : p.natDegree ≠ 0)
              exact ihl _ (Or.inr (by omega))
      exact hdeg_drop K q (Or.inr (by omega))
    rw [hdq0, zero_mul] at hparts
    have hz0 : polyDefInt 0 = 0 := by
      simpa using polyDefInt_eq_of_derivative_eq 0 0 derivative_zero
    rw [hz0, mul_zero] at hparts
    have hscaled : PG.leadingCoeff * polyDefInt (q * ∏ i, (X - C (sG i))) = 0 := by
      rw [← polyDefInt_C_mul, hmul]; exact hparts
    exact (mul_eq_zero.mp hscaled).resolve_left hPG_lc_ne

  -- 2. Gauss–Radau from Rodrigues `R_R = (1 - X)^{K - 1} * (1 + X)^K`
  let RR : ℝ[X] := (1 - X) ^ (K - 1) * (1 + X) ^ K
  have h1mX : (1 - X : ℝ[X]) = -(X - C 1) := by rw [C_1]; ring
  have h1pX : (1 + X : ℝ[X]) = X - C (-1) := by rw [C_neg, C_1]; ring
  have hRR_deg : RR.natDegree = 2 * K - 1 := by
    have hRR_rew : RR = C ((-1 : ℝ) ^ (K - 1)) * ((X - C 1) ^ (K - 1) * (X - C (-1)) ^ K) := by
      dsimp [RR]; rw [h1mX, h1pX, neg_pow]; simp [← C_pow]; ring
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

  -- 3. Combine Gauss (`m = K - 1`) and Gauss–Radau (`m = K - 2`) via `p1_quasi_orthog_quadrature_exact`!
  let wG : Fin K → ℝ := fun i => polyDefInt (lagrangeBasis sG i) / 2
  let wR : Fin K → ℝ := fun i => polyDefInt (lagrangeBasis sR i) / 2
  obtain ⟨hexG, hsumG, hposG⟩ := p1_quasi_orthog_quadrature_exact hK (K - 1) sG hsG_mono.injective hG_orth
  obtain ⟨hexR, hsumR, hposR⟩ := p1_quasi_orthog_quadrature_exact hK (K - 2) sR hsR_mono.injective hR_orth
  have hsG_abs : ∀ i, |sG i| ≤ 1 := fun i => abs_le.mpr ⟨(hsG_in i).1.le, (hsG_in i).2.le⟩
  have hsR_abs : ∀ i, |sR i| ≤ 1 := by
    intro i
    dsimp [sR]
    split_ifs with hi0
    · norm_num
    · exact abs_le.mpr ⟨(hsR_int_in _).1.le, (hsR_int_in _).2.le⟩
  have hmom_match : ∀ j < 2 * K - 1, ∑ i, wG i * sG i ^ j = ∑ i, wR i * sR i ^ j := by
    intro j hj
    have hdeg_j : (X ^ j : ℝ[X]).natDegree ≤ K + (K - 2) := by rw [natDegree_X_pow]; omega
    have hdeg_jG : (X ^ j : ℝ[X]).natDegree ≤ K + (K - 1) := by rw [natDegree_X_pow]; omega
    have eG := hexG (X ^ j) hdeg_jG
    have eR := hexR (X ^ j) hdeg_j
    simp only [eval_pow, eval_X] at eG eR
    rw [eG, eR]
  -- 4. Prove `(2K - 1)`-st moment gap is strictly nonzero!
  have hmom_gap : ∑ i, wG i * sG i ^ (2 * K - 1) ≠ ∑ i, wR i * sR i ^ (2 * K - 1) := by
    -- Gauss integrates `X^(2K - 1)` to `polyDefInt (X^(2K - 1)) / 2`!
    have eG := hexG (X ^ (2 * K - 1)) (by rw [natDegree_X_pow]; omega)
    simp only [eval_pow, eval_X] at eG
    -- Decompose `X^(2K - 1) = rR + ωR * qR` where `ωR = ∏ i, (X - C (sR i))` is monic of degree `K`!
    let ωR : ℝ[X] := ∏ i, (X - C (sR i))
    have hωR_mon : ωR.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    have hωR_deg : ωR.natDegree = K := by
      unfold ωR; rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]; simp
    let qR := (X ^ (2 * K - 1) : ℝ[X]) /ₘ ωR
    let rR := (X ^ (2 * K - 1) : ℝ[X]) %ₘ ωR
    have hdecomp : rR + ωR * qR = X ^ (2 * K - 1) := modByMonic_add_div _ ωR
    have hrR_deg : rR.natDegree < K := by
      by_cases hr0 : rR = 0
      · rw [hr0, natDegree_zero]; omega
      · have hlt := degree_modByMonic_lt (X ^ (2 * K - 1)) hωR_mon
        rw [degree_eq_natDegree hr0, degree_eq_natDegree hωR_mon.ne_zero, hωR_deg] at hlt
        exact_mod_cast hlt
    -- At `sR i`, `(X^(2K - 1)).eval (sR i) = rR.eval (sR i)`, so `∑ wR_i sR_i^(2K-1) = polyDefInt rR / 2`!
    have hevalR : ∀ i, (sR i) ^ (2 * K - 1) = rR.eval (sR i) := by
      intro i
      have h1 := congrArg (eval (sR i)) hdecomp
      have hω0 : ωR.eval (sR i) = 0 := by
        unfold ωR; rw [eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)
      simp only [eval_add, eval_mul, eval_pow, eval_X, hω0, zero_mul, add_zero] at h1
      exact h1.symm
    have eR : ∑ i, wR i * sR i ^ (2 * K - 1) = polyDefInt rR / 2 := by
      simp_rw [hevalR]
      exact hexR rR (by omega)
    rw [eG, eR]
    intro heq
    have hint_eq : polyDefInt (X ^ (2 * K - 1)) = polyDefInt rR := by linarith
    have hprod_zero : polyDefInt (qR * ωR) = 0 := by
      have : polyDefInt (rR + ωR * qR) = polyDefInt (X ^ (2 * K - 1)) := congrArg polyDefInt hdecomp
      rw [polyDefInt_add, mul_comm ωR qR] at this
      linarith
    -- Now show `qR` is monic of degree `K - 1`, so `qR = X^(K - 1) + low` where `deg low ≤ K - 2`!
    have hqR_mon : qR.Monic := by
      have hwq_eq : ωR * qR = X ^ (2 * K - 1) - rR := by linear_combination hdecomp
      have hlt_deg : rR.natDegree < (X ^ (2 * K - 1) : ℝ[X]).natDegree := by
        rw [natDegree_X_pow]; exact lt_of_lt_of_le hrR_deg (by omega)
      have hsub_deg : (X ^ (2 * K - 1) - rR : ℝ[X]).natDegree = 2 * K - 1 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt hlt_deg, natDegree_X_pow]
      have hlc : (ωR * qR).leadingCoeff = 1 := by
        rw [hwq_eq, leadingCoeff, hsub_deg, coeff_sub, coeff_X_pow, ite_eq_left rfl,
            coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
      rw [leadingCoeff_mul, hωR_mon.leadingCoeff, one_mul] at hlc
      exact hlc
    have hqR_deg : qR.natDegree = K - 1 := by
      have h1 : (ωR * qR).natDegree = 2 * K - 1 := by
        have hwq : ωR * qR = X ^ (2 * K - 1) - rR := by linear_combination hdecomp
        rw [hwq, natDegree_sub_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow (2 * K - 1)
        · rw [natDegree_X_pow]; exact lt_of_lt_of_le hrR_deg (by omega)
      rw [natDegree_mul hωR_mon.ne_zero hqR_mon.ne_zero, hωR_deg] at h1
      omega
    let low : ℝ[X] := qR - X ^ (K - 1)
    have hlow_zero_or_deg : low = 0 ∨ low.natDegree ≤ K - 2 := by
      by_cases hl0 : low = 0
      · exact Or.inl hl0
      · right
        have hle : low.natDegree ≤ K - 1 := by
          dsimp [low]
          exact le_trans (natDegree_sub_le _ _) (max_le (le_of_eq hqR_deg) (le_of_eq (natDegree_X_pow _)))
        rcases lt_or_eq_of_le hle with hlt | heq_d
        · omega
        · exfalso
          have hc : low.coeff (K - 1) = 0 := by
            dsimp [low]
            rw [coeff_sub, ← hqR_deg, coeff_natDegree, hqR_mon.leadingCoeff, hqR_deg,
              coeff_X_pow, ite_eq_left rfl, sub_self]
          exact leadingCoeff_ne_zero.mpr hl0 (by rw [← coeff_natDegree, heq_d, hc])
    have hlow_orth : polyDefInt (low * ωR) = 0 := by
      rcases hlow_zero_or_deg with hl0 | hldeg
      · rw [hl0, zero_mul]; simpa using polyDefInt_eq_of_derivative_eq 0 0 derivative_zero
      · exact hR_orth low hldeg
    have hlead_int0 : polyDefInt (X ^ (K - 1) * ωR) = 0 := by
      have hq_split : qR * ωR = low * ωR + X ^ (K - 1) * ωR := by dsimp [low]; ring
      rw [hq_split, polyDefInt_add, hlow_orth, zero_add] at hprod_zero
      exact hprod_zero
    -- Multiply by `PR.leadingCoeff ≠ 0` and integrate by parts `K - 1` times!
    have hPR_int0 : polyDefInt (X ^ (K - 1) * PR) = 0 := by
      have h1 : C PR.leadingCoeff * (X ^ (K - 1) * ωR) = X ^ (K - 1) * PR := by
        conv_rhs => rw [hPR_factor]
        change C PR.leadingCoeff * (X ^ (K - 1) * ωR) =
          X ^ (K - 1) * (C PR.leadingCoeff * ωR)
        ring
      rw [← h1, polyDefInt_C_mul, hlead_int0, mul_zero]
    have hparts := polyDefInt_iterated_parts (K - 1) (X ^ (K - 1)) RR
      (fun j hj => ⟨(hRR_van j hj).2, (hRR_van j hj).1⟩)
    -- `derivative^[K - 1] (X^(K - 1)) = C ((K - 1)!)`!
    have hderiv_pow : ∀ m : ℕ, Polynomial.derivative^[m] (X ^ m : ℝ[X]) = C (Nat.factorial m : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply Polynomial.derivative m (X ^ (m + 1))]
        have hd : (X ^ (m + 1) : ℝ[X]).derivative = C ((m + 1 : ℕ) : ℝ) * X ^ m := by
          simpa using derivative_X_pow (R := ℝ) (m + 1)
        have hiter_C : ∀ (k : ℕ) (c : ℝ) (p : ℝ[X]),
            Polynomial.derivative^[k] (C c * p) = C c * (Polynomial.derivative^[k] p) := by
          intro k c
          induction k with
          | zero => simp
          | succ k ihk =>
            intro p
            rw [Function.iterate_succ_apply' Polynomial.derivative k, ihk, derivative_C_mul,
              ← Function.iterate_succ_apply' Polynomial.derivative k]
        rw [hd, hiter_C, ihm, ← C_mul, Nat.factorial_succ]
        push_cast; rfl
    rw [hderiv_pow (K - 1), polyDefInt_C_mul] at hparts
    have hRR_pos : 0 < polyDefInt RR := by
      apply polyDefInt_pos_of_pos_Ioo
      intro x hx
      dsimp [RR]
      simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X]
      have h1 : 0 < 1 - x := sub_pos.mpr hx.2
      have h2 : 0 < 1 + x := by linarith [hx.1]
      exact mul_pos (pow_pos h1 _) (pow_pos h2 _)
    have hfac_pos : 0 < (Nat.factorial (K - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (K - 1)
    have hsign_ne : (-1 : ℝ) ^ (K - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hprod_ne : (-1 : ℝ) ^ (K - 1) * ((Nat.factorial (K - 1) : ℝ) * polyDefInt RR) ≠ 0 :=
      mul_ne_zero hsign_ne (mul_ne_zero hfac_pos.ne' hRR_pos.ne')
    exact hprod_ne (hparts.symm.trans hPR_int0)
  exact ⟨sG, wG, sR, wR, hsG_mono, hsR_mono, hsR_0, hsG_in, hsG_abs, hsR_abs,
    hposG (by omega), hposR le_rfl, hsumG, hsumR, hmom_match, hmom_gap,
    fun p hp => by rw [hexG p (by omega), polyDefInt_eq_integral], fun p hp => by
      rw [hexR p (by omega), polyDefInt_eq_integral]⟩

end V77GaussRadau

namespace V77Cost

open Finset MeasureTheory ProbabilityTheory V77Price V77Target
open scoped NNReal ENNReal

/-! ## Part 2. Matched pairs: kernel gap and response gap -/

/-- The `K`-group population with nodes `r_c + Δ s_i` and weights `W w_i`. -/
noncomputable def pop {ι : Type*} [Fintype ι] (W c Δ : ℝ) (w s : ι → ℝ) : ℝ →₀ ℝ :=
  ofGroups (fun i => W * w i) (fun i => c + Δ * s i)

/-- A positive rule of mass one with nodes in `[-1, 1]`. -/
structure IsRule {ι : Type*} [Fintype ι] (w s : ι → ℝ) : Prop where
  node : ∀ i, |s i| ≤ 1
  pos : ∀ i, 0 < w i
  mass : ∑ i, w i = 1

variable {ι ι' : Type} [Fintype ι] [Fintype ι']

lemma kern_pop (W c Δ : ℝ) (w s : ι → ℝ) (m : ℕ) :
    kern (pop W c Δ w s) m = W * ∑ i, w i * (c + Δ * s i) ^ m := by
  unfold pop; rw [kern_ofGroups, mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- **Taylor bound for the kernel gap of a matched pair**, tap by tap. -/
lemma kern_gap {w s : ι → ℝ} {w' s' : ι' → ℝ} (h : IsRule w s) (h' : IsRule w' s') {W c Δ : ℝ} (hW : 0 ≤ W)
    (hc : 0 ≤ c) (hΔ : 0 ≤ Δ) {n : ℕ} (hmom : ∀ j < n, ∑ i, w i * s i ^ j = ∑ i, w' i * s' i ^ j) (m : ℕ) :
    |kern (pop W c Δ w s) m - kern (pop W c Δ w' s') m| ≤
      2 * W * Δ ^ n * ((m.choose n : ℝ) * (c + Δ) ^ (m - n)) := by
  set B := (m.choose n : ℝ) * (c + Δ) ^ (m - n) * Δ ^ n
  let P : ℝ → ℝ := fun x => ∑ j ∈ range n, (m.choose j : ℝ) * c ^ (m - j) * (Δ * x) ^ j
  have key : ∀ {κ : Type} [Fintype κ] {u t : κ → ℝ}, IsRule u t →
      |∑ i, u i * (c + Δ * t i) ^ m - ∑ i, u i * P (t i)| ≤ B := by
    intro κ _ u t hu
    rw [← sum_sub_distrib]
    calc |∑ i, (u i * (c + Δ * t i) ^ m - u i * P (t i))| ≤ ∑ i, u i * B := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_pos (hu.pos i)]
          refine mul_le_mul_of_nonneg_left ?_ (hu.pos i).le
          have hr : |(c + Δ * t i) - c| ≤ Δ := by
            rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hΔ]
            exact mul_le_of_le_one_right hΔ (hu.node i)
          have := pow_remainder hc hr m n
          simpa only [add_sub_cancel_left] using this
      _ = B := by rw [← sum_mul, hu.mass, one_mul]
  have hP : ∑ i, w i * P (s i) = ∑ i, w' i * P (s' i) := by
    simp only [P, mul_sum]
    rw [sum_comm, sum_comm (s := univ) (t := range n)]
    refine sum_congr rfl fun j hj => ?_
    have e : ∀ {κ : Type} [Fintype κ] (u t : κ → ℝ), ∑ i, u i * ((m.choose j : ℝ) * c ^ (m - j) * (Δ * t i) ^ j) =
        (m.choose j : ℝ) * c ^ (m - j) * Δ ^ j * ∑ i, u i * t i ^ j := by
      intro κ _ u t; rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_pow]; ring
    rw [e, e, hmom j (mem_range.1 hj)]
  have h1 := abs_le.1 (key h)
  have h2 := abs_le.1 (key h')
  rw [kern_pop, kern_pop, ← mul_sub, abs_mul, abs_of_nonneg hW,
    show 2 * W * Δ ^ n * ((m.choose n : ℝ) * (c + Δ) ^ (m - n)) = W * (2 * B) by simp only [B]; ring]
  refine mul_le_mul_of_nonneg_left ?_ hW
  rw [abs_le]; constructor <;> linarith [hP]

lemma sum_choose_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n N : ℕ) :
    ∑ m ∈ range N, (m.choose n : ℝ) * ρ ^ (m - n) ≤ 1 / (1 - ρ) ^ (n + 1) := by
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one n (r := ρ) (by rwa [Real.norm_eq_abs, abs_of_nonneg h0])
  calc ∑ m ∈ range N, (m.choose n : ℝ) * ρ ^ (m - n) ≤ ∑ m ∈ range (n + N), (m.choose n : ℝ) * ρ ^ (m - n) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _)) fun _ _ _ => by positivity
    _ = ∑ j ∈ range N, ((j + n).choose n : ℝ) * ρ ^ j := by
        rw [sum_range_add, sum_eq_zero fun m hm => by
          rw [Nat.choose_eq_zero_of_lt (mem_range.1 hm)]; simp, zero_add]
        exact sum_congr rfl fun j _ => by rw [add_comm n j, Nat.add_sub_cancel]
    _ ≤ _ := sum_le_hasSum _ (fun _ _ => by positivity) hs

lemma kern_gap_l1 {w s : ι → ℝ} {w' s' : ι' → ℝ} (h : IsRule w s) (h' : IsRule w' s') {W c Δ : ℝ} (hW : 0 ≤ W)
    (hc : 0 ≤ c) (hΔ : 0 ≤ Δ) (h1 : c + Δ < 1) {n : ℕ} (hmom : ∀ j < n, ∑ i, w i * s i ^ j = ∑ i, w' i * s' i ^ j)
    (N : ℕ) :
    ∑ m ∈ range N, |kern (pop W c Δ w s) m - kern (pop W c Δ w' s') m| ≤
      2 * W * Δ ^ n * (1 / (1 - (c + Δ)) ^ (n + 1)) := by
  calc _ ≤ ∑ m ∈ range N, 2 * W * Δ ^ n * ((m.choose n : ℝ) * (c + Δ) ^ (m - n)) :=
        sum_le_sum fun m _ => kern_gap h h' hW hc hΔ hmom m
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_choose_le (by linarith) h1 n N) (by positivity)

/-- Finite `ℓ¹` bounds give `ℓ²` bounds. -/
lemma sq_sum_le_of_l1 {f : ℕ → ℝ} {B : ℝ} (hf : ∀ N, ∑ m ∈ range N, |f m| ≤ B) (N : ℕ) :
    ∑ m ∈ range N, (f m) ^ 2 ≤ B ^ 2 := by
  calc ∑ m ∈ range N, (f m) ^ 2 = ∑ m ∈ range N, |f m| ^ 2 := by simp only [sq_abs]
    _ ≤ (∑ m ∈ range N, |f m|) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
    _ ≤ B ^ 2 := pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (hf N) 2

lemma l1_nonneg {f : ℕ → ℝ} {B : ℝ} (hf : ∀ N, ∑ m ∈ range N, |f m| ≤ B) : 0 ≤ B := by simpa using hf 0

/-- `Σ_t |h_t - h'_t| ≤ E/(1-s)²` when `Σ_j |c_j - c'_j| ≤ E`. -/
lemma resp_diff_l1 {c c' : ℕ → ℝ} {s E : ℝ} (hc : ∀ N, ∑ j ∈ range N, |c j| ≤ s)
    (hc' : ∀ N, ∑ j ∈ range N, |c' j| ≤ s) (hs : s < 1) (hE : ∀ N, ∑ j ∈ range N, |c j - c' j| ≤ E) (N : ℕ) :
    ∑ t ∈ range N, |resp c t - resp c' t| ≤ E / (1 - s) ^ 2 := by
  have h1s : 0 < 1 - s := by linarith
  have hs0 := l1_nonneg hc
  have hE0 := l1_nonneg hE
  have hH := resp_l1 hc' hs
  set D := ∑ t ∈ range N, |resp c t - resp c' t| with hD
  have key : D ≤ s * D + E * (1 / (1 - s)) := by
    rw [hD]
    cases N with
    | zero => simp; positivity
    | succ N =>
      rw [sum_range_succ', resp_zero, resp_zero, sub_self, abs_zero, add_zero]
      have e : ∀ t, resp c (t + 1) - resp c' (t + 1) =
          conv c (fun i => resp c i - resp c' i) t + conv (fun j => c j - c' j) (resp c') t := by
        intro t; rw [resp_succ, resp_succ]; unfold conv
        rw [← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
      simp only [e]
      have hmono : ∑ i ∈ range N, |resp c i - resp c' i| ≤ ∑ i ∈ range N, |conv c (fun i => resp c i - resp c' i) i +
          conv (fun j => c j - c' j) (resp c') i| := by
        have h2 : ∑ i ∈ range N, |resp c i - resp c' i| ≤ ∑ i ∈ range (N + 1), |resp c i - resp c' i| :=
          sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N)) fun _ _ _ => abs_nonneg _
        rw [sum_range_succ', resp_zero, resp_zero, sub_self, abs_zero, add_zero] at h2
        simpa only [e] using h2
      calc _ ≤ ∑ t ∈ range N, |conv c (fun i => resp c i - resp c' i) t| +
            ∑ t ∈ range N, |conv (fun j => c j - c' j) (resp c') t| := by
            rw [← sum_add_distrib]; exact sum_le_sum fun _ _ => abs_add_le _ _
        _ ≤ s * ∑ i ∈ range N, |resp c i - resp c' i| + E * (1 / (1 - s)) := by
            refine add_le_add ((conv_abs_le _ _ N).trans ?_) ((conv_abs_le _ _ N).trans ?_)
            · exact mul_le_mul_of_nonneg_right (hc N) (sum_nonneg fun _ _ => abs_nonneg _)
            · exact mul_le_mul (hE N) (hH N) (sum_nonneg fun _ _ => abs_nonneg _) hE0
        _ ≤ _ := by gcongr
  have : D * (1 - s) ≤ E / (1 - s) := by rw [div_eq_mul_one_div]; linarith
  rw [sq, ← div_div, le_div_iff₀ h1s]; exact this

/-! ## Part 3. Two-point testing bound, reset records -/

lemma Phi_half : Phi (1 / 2) < 3 / 4 :=
  Phi_lt (by norm_num) 2 (by norm_num [J, sum_range_succ, Nat.factorial]) (by norm_num)

/-- **Reset records.** If a test has both errors at most `1/4`, then `σ² < N Σ_{t<L} (h_t - h'_t)²`. -/
theorem reset_two_point {N L : ℕ} {h₀ h₁ : ℕ → ℝ} {σ : ℝ} (hσ : 0 < σ) {E : Set (Fin N × Fin L → ℝ)}
    (hE : MeasurableSet E) (e0 : (resetLaw N L h₀ σ).real E ≤ 1 / 4) (e1 : (resetLaw N L h₁ σ).real Eᶜ ≤ 1 / 4) :
    σ ^ 2 < N * ∑ t ∈ range L, (h₁ t - h₀ t) ^ 2 := by
  rw [← gap_reset]
  set g := gap (fun p : Fin N × Fin L => h₀ p.2) (fun p => h₁ p.2) with hgdef
  have hg0 : 0 ≤ g := sum_nonneg fun _ _ => sq_nonneg _
  rcases hg0.eq_or_lt with hg | hg
  · exfalso
    have hall := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hg.symm
    have : resetLaw N L h₀ σ = resetLaw N L h₁ σ := by
      unfold resetLaw; congr 1; funext p
      have := hall p (mem_univ p)
      exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)).symm
    rw [this] at e0
    have := probReal_add_probReal_compl (μ := resetLaw N L h₁ σ) hE
    linarith
  · have h1 := neyman_pearson_sum (fun p : Fin N × Fin L => h₀ p.2) (fun p => h₁ p.2) hσ hg hE
    have h2 : Phi (-(√g / σ / 2)) < Phi (-(1 / 2)) := by
      rw [Phi_neg (1 / 2)]; have := Phi_half; unfold resetLaw at e0 e1; linarith
    have h3 := Phi_strictMono.lt_iff_lt.1 h2
    have h4 : σ < √g := by
      have : 1 < √g / σ := by linarith
      rwa [lt_div_iff₀ hσ, one_mul] at this
    calc σ ^ 2 < √g ^ 2 := pow_lt_pow_left₀ h4 hσ.le two_ne_zero
      _ = g := Real.sq_sqrt hg0

/-! ## Part 4. Two-point testing bound, one stationary passive record

`x_0, …, x_{T-1}` are `T` consecutive prices of the stationary process. The comparison keeps the news before date `0`
and shifts the news at dates `0, …, T-1` by a predictable amount that turns the record of economy 2 into the record of
economy 1; the change of measure for predictable shifts of Gaussian news is `girsanov`. -/

/-- Law of `T` consecutive prices from the stationary process. -/
noncomputable def passiveLaw (c : ℕ → ℝ) (v : ℝ≥0) (T : ℕ) : Measure (Fin T → ℝ) :=
  (statLaw c v).map fun x t => x (t : ℕ)

/-- `T` i.i.d. `N(0, v)` draws. -/
noncomputable def gT (v : ℝ≥0) (T : ℕ) : Measure (Fin T → ℝ) := Measure.pi fun _ => gaussianReal 0 v

instance (v : ℝ≥0) (T : ℕ) : IsProbabilityMeasure (gT v T) := by unfold gT; infer_instance

lemma shift_one {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (x + a) * ENNReal.ofReal (Real.exp (-((2 * x * a + a ^ 2) / (2 * v)))) ∂(gaussianReal 0 v) =
      ∫⁻ x, f x ∂(gaussianReal 0 v) := by
  let g : ℝ → ℝ≥0∞ := fun y => f y * ENNReal.ofReal (Real.exp (-((2 * y * a - a ^ 2) / (2 * v))))
  have hg : Measurable g := by fun_prop
  have e1 : ∀ x, f (x + a) * ENNReal.ofReal (Real.exp (-((2 * x * a + a ^ 2) / (2 * v)))) = g (x + a) := fun x => by
    simp only [g]; congr 5; ring
  simp only [e1]
  rw [← lintegral_map hg (measurable_add_const a), gaussianReal_map_add_const, zero_add, gauss_ratio 0 a hv,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, g]
  rw [mul_comm, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have : -((2 * x * a - a ^ 2) / (2 * v)) + (a - 0) * (x - (0 + a) / 2) / v = 0 := by field_simp; ring
  rw [this]; simp

/-- Exponent of the change of measure. -/
noncomputable def expo (v : ℝ≥0) {T : ℕ} (e d : Fin T → ℝ) : ℝ := ∑ t, (2 * e t * d t + d t ^ 2) / (2 * v)

/-- **Change of measure for predictable shifts.** -/
theorem girsanov {v : ℝ≥0} (hv : v ≠ 0) : ∀ (T : ℕ) (d : (Fin T → ℝ) → Fin T → ℝ), Measurable d →
    (∀ t e e', (∀ s < t, e s = e' s) → d e t = d e' t) → ∀ F : (Fin T → ℝ) → ℝ≥0∞, Measurable F →
    ∫⁻ e, F (e + d e) * ENNReal.ofReal (Real.exp (-expo v e (d e))) ∂(gT v T) = ∫⁻ e, F e ∂(gT v T) := by
  intro T
  induction T with
  | zero =>
    intro d _ _ F _
    refine lintegral_congr fun e => ?_
    rw [Subsingleton.elim (e + d e) e]; simp [expo]
  | succ T ih =>
    intro d hd hpred F hF
    let φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) => ℝ) (Fin.last T)
    have hφ : MeasurePreserving φ (gT v (T + 1)) ((gaussianReal 0 v).prod (gT v T)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) => gaussianReal 0 v) (Fin.last T)
    have hsymm : ∀ p : ℝ × (Fin T → ℝ), φ.symm p = Fin.snoc (α := fun _ => ℝ) p.2 p.1 := fun p => by
      change Fin.insertNth (α := fun _ => ℝ) (Fin.last T) p.1 p.2 = _
      rw [Fin.insertNth_last']
    have split : ∀ G : (Fin (T + 1) → ℝ) → ℝ≥0∞, Measurable G → ∫⁻ e, G e ∂(gT v (T + 1)) =
        ∫⁻ y, ∫⁻ x, G (Fin.snoc (α := fun _ => ℝ) y x) ∂(gaussianReal 0 v) ∂(gT v T) := by
      intro G hG
      have h1 := hφ.symm.lintegral_comp hG
      have hm : Measurable fun p : ℝ × (Fin T → ℝ) => G (φ.symm p) := hG.comp φ.symm.measurable
      rw [← h1, lintegral_prod_symm' _ hm]
      simp only [hsymm]
    have hsnoc : Measurable fun p : (Fin T → ℝ) × ℝ => (Fin.snoc (α := fun _ => ℝ) p.1 p.2 : Fin (T + 1) → ℝ) := by
      have : (fun p : (Fin T → ℝ) × ℝ => (Fin.snoc (α := fun _ => ℝ) p.1 p.2 : Fin (T + 1) → ℝ)) =
          φ.symm ∘ Prod.swap := by funext p; simp [hsymm]
      rw [this]; exact φ.symm.measurable.comp measurable_swap
    let d' : (Fin T → ℝ) → Fin T → ℝ := fun y t => d (Fin.snoc (α := fun _ => ℝ) y 0) t.castSucc
    let a : (Fin T → ℝ) → ℝ := fun y => d (Fin.snoc (α := fun _ => ℝ) y 0) (Fin.last T)
    have hsn0 : Measurable fun y : Fin T → ℝ => (Fin.snoc (α := fun _ => ℝ) y 0 : Fin (T + 1) → ℝ) :=
      hsnoc.comp (measurable_id.prodMk measurable_const)
    have hd' : Measurable d' := measurable_pi_iff.2 fun t => (measurable_pi_apply _).comp (hd.comp hsn0)
    have dcast : ∀ y x (t : Fin T), d (Fin.snoc (α := fun _ => ℝ) y x) t.castSucc = d' y t := fun y x t =>
      hpred _ _ _ fun s hs => by
        obtain ⟨s', rfl⟩ : ∃ s' : Fin T, s = s'.castSucc := ⟨⟨s, by have h1 : (s : ℕ) < t := Fin.lt_def.1 hs; have := t.2; omega⟩, rfl⟩
        simp
    have dlast : ∀ y x, d (Fin.snoc (α := fun _ => ℝ) y x) (Fin.last T) = a y := fun y x =>
      hpred _ _ _ fun s hs => by
        obtain ⟨s', rfl⟩ : ∃ s' : Fin T, s = s'.castSucc := ⟨⟨s, by have := Fin.lt_def.1 hs; simpa using this⟩, rfl⟩
        simp
    have hpred' : ∀ t e e', (∀ s < t, e s = e' s) → d' e t = d' e' t := fun t e e' h =>
      hpred _ _ _ fun s hs => by
        obtain ⟨s', rfl⟩ : ∃ s' : Fin T, s = s'.castSucc := ⟨⟨s, by have h1 : (s : ℕ) < t := Fin.lt_def.1 hs; have := t.2; omega⟩, rfl⟩
        simpa using h s' (Fin.castSucc_lt_castSucc_iff.1 hs)
    let F' : (Fin T → ℝ) → ℝ≥0∞ := fun y => ∫⁻ x, F (Fin.snoc (α := fun _ => ℝ) y x) ∂(gaussianReal 0 v)
    have hF' : Measurable F' := (hF.comp hsnoc).lintegral_prod_right'
    have hG : Measurable fun e => F (e + d e) * ENNReal.ofReal (Real.exp (-expo v e (d e))) := by
      have h1 : Measurable fun e : Fin (T + 1) → ℝ => e + d e := measurable_id.add hd
      have h2 : Measurable fun e : Fin (T + 1) → ℝ => expo v e (d e) := by
        unfold expo
        refine Finset.measurable_sum _ fun t _ => ?_
        have m1 : Measurable fun e : Fin (T + 1) → ℝ => e t := measurable_pi_apply t
        have m2 : Measurable fun e : Fin (T + 1) → ℝ => d e t := (measurable_pi_apply t).comp hd
        exact (((m1.const_mul 2).mul m2).add (m2.pow_const 2)).div_const _
      exact (hF.comp h1).mul (Real.measurable_exp.comp h2.neg).ennreal_ofReal
    rw [split _ hG, split F hF]
    have hinner : ∀ y, ∫⁻ x, F (Fin.snoc (α := fun _ => ℝ) y x + d (Fin.snoc (α := fun _ => ℝ) y x)) *
        ENNReal.ofReal (Real.exp (-expo v (Fin.snoc (α := fun _ => ℝ) y x) (d (Fin.snoc (α := fun _ => ℝ) y x))))
          ∂(gaussianReal 0 v) = F' (y + d' y) * ENNReal.ofReal (Real.exp (-expo v y (d' y))) := by
      intro y
      have e1 : ∀ x : ℝ, (Fin.snoc (α := fun _ => ℝ) y x : Fin (T + 1) → ℝ) + d (Fin.snoc (α := fun _ => ℝ) y x) =
          Fin.snoc (α := fun _ => ℝ) (y + d' y) (x + a y) := fun x => by
        funext t
        refine Fin.lastCases ?_ (fun t => ?_) t
        · simp [dlast]
        · simp [dcast]
      have e2 : ∀ x : ℝ, expo v (Fin.snoc (α := fun _ => ℝ) y x) (d (Fin.snoc (α := fun _ => ℝ) y x)) =
          expo v y (d' y) + (2 * x * a y + a y ^ 2) / (2 * v) := fun x => by
        unfold expo; rw [Fin.sum_univ_castSucc]; simp [dcast, dlast]
      simp only [e1, e2, neg_add, Real.exp_add]
      have hFs : Measurable fun x => F (Fin.snoc (α := fun _ => ℝ) (y + d' y) x) :=
        hF.comp (hsnoc.comp (measurable_const.prodMk measurable_id))
      have := shift_one hv (a y) hFs
      simp only [F']
      rw [← this, ← lintegral_mul_const _ (by fun_prop)]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
    simp only [hinner]
    exact ih d' hd' hpred' F' hF'

/-- News equal to `e` at dates `0, …, T-1` and to `z` elsewhere. -/
def splice {T : ℕ} (z : ℤ → ℝ) (e : Fin T → ℝ) (i : ℤ) : ℝ :=
  if h : 0 ≤ i ∧ i < T then e ⟨i.toNat, by omega⟩ else z i

lemma splice_measurable (T : ℕ) : Measurable fun p : (ℤ → ℝ) × (Fin T → ℝ) => splice p.1 p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold splice
  by_cases h : 0 ≤ i ∧ i < T
  · simp only [h, and_self, dite_true]; exact (measurable_pi_apply _).comp measurable_snd
  · simp only [h, dite_false]; exact (measurable_pi_apply _).comp measurable_fst

lemma splice_nat {T : ℕ} (z : ℤ → ℝ) (e : Fin T → ℝ) (t : Fin T) : splice z e ((t : ℕ) : ℤ) = e t := by
  unfold splice; rw [dite_eq_left (by constructor <;> omega)]; congr 1

lemma splice_law (v : ℝ≥0) (T : ℕ) :
    ((news v).prod (gT v T)).map (fun p => splice p.1 p.2) = news v := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (splice_measurable T) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let s₁ := s.filter fun i : ℤ => ¬ (0 ≤ i ∧ i < (T : ℤ))
  let B : Fin T → Set ℝ := fun j => if ((j : ℕ) : ℤ) ∈ s then t (j : ℕ) else Set.univ
  have hset : (fun p : (ℤ → ℝ) × (Fin T → ℝ) => splice p.1 p.2) ⁻¹' (Set.pi s t) =
      (Set.pi (s₁ : Set ℤ) t) ×ˢ (Set.univ.pi B) := by
    ext ⟨z, e⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Set.mem_univ, true_imp_iff]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun j => ?_⟩
      · have := h i (mem_filter.1 hi).1
        rwa [splice, dite_eq_right (mem_filter.1 hi).2] at this
      · simp only [B]; split_ifs with hj
        · have := h _ hj; rwa [splice_nat] at this
        · trivial
    · rintro ⟨h1, h2⟩ i hi
      by_cases hr : 0 ≤ i ∧ i < T
      · have := h2 ⟨i.toNat, by omega⟩
        have hc : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg hr.1
        simp only [B, hc, hi, ite_true] at this
        rwa [splice, dite_eq_left hr]
      · rw [splice, dite_eq_right hr]; exact h1 i (mem_filter.2 ⟨hi, hr⟩)
  have hB : ∀ j, gaussianReal 0 v (B j) = if ((j : ℕ) : ℤ) ∈ s then gaussianReal 0 v (t (j : ℕ)) else 1 := fun j => by
    simp only [B]; split_ifs <;> simp
  rw [hset, Measure.prod_prod]
  have h1 : news v (Set.pi (s₁ : Set ℤ) t) = ∏ i ∈ s₁, gaussianReal 0 v (t i) :=
    Measure.infinitePi_pi _ fun i _ => ht i
  have h2 : gT v T (Set.univ.pi B) = ∏ i ∈ s.filter (fun i : ℤ => 0 ≤ i ∧ i < (T : ℤ)), gaussianReal 0 v (t i) := by
    unfold gT; rw [Measure.pi_pi]; simp only [hB]
    rw [prod_ite, prod_const_one, mul_one]
    refine prod_bij (fun j _ => ((j : ℕ) : ℤ)) (fun j hj => ?_) (fun j _ j' _ h => ?_) (fun i hi => ?_) fun _ _ => rfl
    · exact mem_filter.2 ⟨(mem_filter.1 hj).2, by omega, by omega⟩
    · exact Fin.ext (by exact_mod_cast h)
    · obtain ⟨hi1, hi2, hi3⟩ := mem_filter.1 hi
      exact ⟨⟨i.toNat, by omega⟩, mem_filter.2 ⟨mem_univ _, by simpa [Int.toNat_of_nonneg hi2] using hi1⟩,
        Int.toNat_of_nonneg hi2⟩
  rw [h1, h2, mul_comm]
  exact prod_filter_mul_prod_filter_not s (fun i => 0 ≤ i ∧ i < (T : ℤ)) _

/-! ### Causal algebra through power series -/

lemma conv_eq_coeff (f g : ℕ → ℝ) (n : ℕ) :
    conv f g n = PowerSeries.coeff n (PowerSeries.mk f * PowerSeries.mk g) := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [conv]

lemma mk_conv (f g : ℕ → ℝ) : PowerSeries.mk (conv f g) = PowerSeries.mk f * PowerSeries.mk g := by
  ext n; rw [PowerSeries.coeff_mk, conv_eq_coeff]

lemma mk_pef_resp (c : ℕ → ℝ) : PowerSeries.mk (pef c) * PowerSeries.mk (resp c) = 1 := by
  ext n; rw [← conv_eq_coeff, conv_pef_resp, PowerSeries.coeff_one]

/-- `h * (pef * y) = y`. -/
lemma resp_conv_pef (c y : ℕ → ℝ) : conv (resp c) (conv (pef c) y) = y := by
  funext n
  rw [conv_eq_coeff, mk_conv, ← mul_assoc, mul_comm (PowerSeries.mk (resp c)), mk_pef_resp, one_mul,
    PowerSeries.coeff_mk]

/-- Delay by `k`. -/
def delay (k : ℕ) (u : ℕ → ℝ) (n : ℕ) : ℝ := if n < k then 0 else u (n - k)

lemma lin_delay (u : ℕ → ℝ) (ω : ℤ → ℝ) (t : ℤ) (k : ℕ) : lin u ω (t - k) = lin (delay k u) ω t := by
  unfold lin
  have hinj : Function.Injective fun n : ℕ => n + k := add_left_injective k
  rw [← hinj.tsum_eq (f := fun n : ℕ => delay k u n * ω (t - n))]
  · refine tsum_congr fun n => ?_
    simp only [delay, Nat.add_sub_cancel, show ¬ n + k < k by omega, ite_false]
    congr 2; push_cast; ring
  · intro n hn
    by_cases h : n < k
    · simp [delay, h] at hn
    · exact ⟨n - k, by simp only; omega⟩

lemma delay_l1 {u : ℕ → ℝ} {B : ℝ} (hu : ∀ N, ∑ n ∈ range N, |u n| ≤ B) (k N : ℕ) :
    ∑ n ∈ range N, |delay k u n| ≤ B := by
  calc ∑ n ∈ range N, |delay k u n| ≤ ∑ n ∈ range (k + N), |delay k u n| :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _)) fun _ _ _ => abs_nonneg _
    _ = ∑ n ∈ range N, |u n| := by
        rw [sum_range_add, sum_eq_zero fun n hn => by simp [delay, mem_range.1 hn], zero_add]
        exact sum_congr rfl fun n _ => by simp [delay]
    _ ≤ B := hu N

section Passive

variable (c₁ c₂ : ℕ → ℝ)

/-- Difference of the two unit responses. -/
noncomputable def dh (n : ℕ) : ℝ := resp c₁ n - resp c₂ n

/-- Predictable shift of the news at date `t`. -/
noncomputable def shft (ω : ℤ → ℝ) (t : ℕ) : ℝ := conv (pef c₂) (fun s => lin (dh c₁ c₂) ω s) t

/-- Lag weights of `shft`. -/
noncomputable def shftW (t n : ℕ) : ℝ := ∑ j ∈ range (t + 1), pef c₂ j * delay j (dh c₁ c₂) n

lemma dh_zero : dh c₁ c₂ 0 = 0 := by simp [dh, resp_zero]

lemma shftW_zero (t : ℕ) : shftW c₁ c₂ t 0 = 0 := by
  unfold shftW; refine sum_eq_zero fun j _ => ?_
  cases j with
  | zero => simp [delay, dh_zero]
  | succ j => simp [delay]

variable {c₁ c₂} {s η : ℝ}

lemma pef_l1 {c : ℕ → ℝ} (hc : ∀ N, ∑ j ∈ range N, |c j| ≤ s) (N : ℕ) : ∑ j ∈ range N, |pef c j| ≤ 1 + s := by
  cases N with
  | zero => simp; have := l1_nonneg hc; linarith
  | succ N => rw [sum_range_succ']; simp only [pef, abs_neg, abs_one]; linarith [hc N]

lemma shftW_l1 (hc₂ : ∀ N, ∑ j ∈ range N, |c₂ j| ≤ s) (hη : ∀ N, ∑ j ∈ range N, |dh c₁ c₂ j| ≤ η) (t N : ℕ) :
    ∑ n ∈ range N, |shftW c₁ c₂ t n| ≤ (1 + s) * η := by
  calc ∑ n ∈ range N, |shftW c₁ c₂ t n|
      ≤ ∑ n ∈ range N, ∑ j ∈ range (t + 1), |pef c₂ j| * |delay j (dh c₁ c₂) n| :=
        sum_le_sum fun n _ => (abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
    _ = ∑ j ∈ range (t + 1), |pef c₂ j| * ∑ n ∈ range N, |delay j (dh c₁ c₂) n| := by
        rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [mul_sum]
    _ ≤ ∑ j ∈ range (t + 1), |pef c₂ j| * η :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (delay_l1 hη j N) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (pef_l1 hc₂ _) (l1_nonneg hη)

lemma shft_eq (v : ℝ≥0) (hη : ∀ N, ∑ j ∈ range N, |dh c₁ c₂ j| ≤ η) (t : ℕ) :
    ∀ᵐ ω ∂(news v), shft c₁ c₂ ω t = lin (shftW c₁ c₂ t) ω t := by
  have h : ∀ᵐ ω ∂(news v), ∀ j : ℕ, Summable fun n : ℕ => |delay j (dh c₁ c₂) n * ω (t - n)| :=
    ae_all_iff.2 fun j => lin_summable v (summable_of_l1 (delay_l1 hη j)) t
  filter_upwards [h] with ω hω
  unfold shft conv
  have e : ∀ j ∈ range (t + 1), pef c₂ j * lin (dh c₁ c₂) ω ((t - j : ℕ) : ℤ) =
      ∑' n : ℕ, pef c₂ j * (delay j (dh c₁ c₂) n * ω (t - n)) := fun j hj => by
    rw [Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 hj)), lin_delay, tsum_mul_left]; rfl
  rw [sum_congr rfl e, ← Summable.tsum_finsetSum fun j _ => (hω j).of_abs.mul_left _]
  unfold lin shftW
  exact tsum_congr fun n => by rw [sum_mul]; exact sum_congr rfl fun j _ => by ring

lemma tsum_sq_le {u : ℕ → ℝ} {B : ℝ} (hu : ∀ N, ∑ n ∈ range N, |u n| ≤ B) : ∑' n, u n * u n ≤ B ^ 2 :=
  Real.tsum_le_of_sum_range_le (fun _ => mul_self_nonneg _) fun N => by
    simpa only [sq] using sq_sum_le_of_l1 hu N

/-- First and second moments of the shift. -/
lemma shft_moments (v : ℝ≥0) (hc₂ : ∀ N, ∑ j ∈ range N, |c₂ j| ≤ s)
    (hη : ∀ N, ∑ j ∈ range N, |dh c₁ c₂ j| ≤ η) (t : ℕ) :
    Integrable (fun ω => ω (t : ℤ) * shft c₁ c₂ ω t) (news v) ∧
    ∫ ω, ω (t : ℤ) * shft c₁ c₂ ω t ∂(news v) = 0 ∧
    Integrable (fun ω => shft c₁ c₂ ω t ^ 2) (news v) ∧
    ∫ ω, shft c₁ c₂ ω t ^ 2 ∂(news v) ≤ v * ((1 + s) * η) ^ 2 := by
  have hW := shftW_l1 hc₂ hη t
  have hWs := summable_of_l1 hW
  have hδ : Summable fun n : ℕ => |if n = 0 then (1 : ℝ) else 0| :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => by simp [mem_singleton.not.1 hn]
  have hae := shft_eq (c₁ := c₁) (c₂ := c₂) v hη t
  obtain ⟨i1, m1⟩ := lin_inner v hδ hWs t
  obtain ⟨i2, m2⟩ := lin_inner v hWs hWs t
  have a1 : (fun ω => lin (fun n => if n = 0 then 1 else 0) ω t * lin (shftW c₁ c₂ t) ω t) =ᵐ[news v]
      fun ω => ω (t : ℤ) * shft c₁ c₂ ω t := by filter_upwards [hae] with ω h; rw [lin_delta, h]
  have a2 : (fun ω => lin (shftW c₁ c₂ t) ω t * lin (shftW c₁ c₂ t) ω t) =ᵐ[news v]
      fun ω => shft c₁ c₂ ω t ^ 2 := by filter_upwards [hae] with ω h; rw [h, sq]
  refine ⟨i1.congr a1, ?_, i2.congr a2, ?_⟩
  · rw [← integral_congr_ae a1, m1, tsum_eq_single 0 fun n hn => by simp [hn], shftW_zero]; simp
  · rw [← integral_congr_ae a2, m2]
    exact mul_le_mul_of_nonneg_left (tsum_sq_le hW) v.2

/-- `T` consecutive prices as a function of the news. -/
noncomputable def record (c : ℕ → ℝ) (T : ℕ) (ω : ℤ → ℝ) (t : Fin T) : ℝ := statPrice c ω (t : ℕ)

lemma record_measurable (c : ℕ → ℝ) (T : ℕ) : Measurable (record c T) :=
  measurable_pi_iff.2 fun _ => lin_measurable _ _

lemma passiveLaw_eq (c : ℕ → ℝ) (v : ℝ≥0) (T : ℕ) : passiveLaw c v T = (news v).map (record c T) := by
  unfold passiveLaw statLaw
  rw [Measure.map_map (measurable_pi_iff.2 fun _ => measurable_pi_apply _) (statPrice_measurable c)]; rfl

lemma shft_measurable (t : ℕ) : Measurable fun ω => shft c₁ c₂ ω t := by
  unfold shft conv
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul (lin_measurable _ _)

/-- Shifting the news on `[0, T)` turns the record of economy 2 into that of economy 1. -/
lemma record_shift {T : ℕ} {z : ℤ → ℝ} {e : Fin T → ℝ}
    (h1 : ∀ t : ℕ, Summable fun n : ℕ => |resp c₁ n * splice z e (t - n)|)
    (h2 : ∀ t : ℕ, Summable fun n : ℕ => |resp c₂ n * splice z e (t - n)|) :
    record c₂ T (splice z (e + fun t : Fin T => shft c₁ c₂ (splice z e) (t : ℕ))) = record c₁ T (splice z e) := by
  set ω := splice z e
  set d : ℕ → ℝ := fun t => shft c₁ c₂ ω t
  have hsp : ∀ t : ℕ, t < T → ∀ n : ℕ, splice z (e + fun t : Fin T => d t) ((t : ℤ) - n) =
      ω (t - n) + if n ≤ t then d (t - n) else 0 := by
    intro t ht n
    by_cases hn : n ≤ t
    · have hc : ((t : ℤ) - n) = (((⟨t - n, by omega⟩ : Fin T) : ℕ) : ℤ) := by simp only; omega
      simp only [ω]; rw [hc, splice_nat, splice_nat]; simp [hn]
    · have hneg : ¬ (0 ≤ (t : ℤ) - n ∧ (t : ℤ) - n < T) := by omega
      simp only [ω, splice, dite_eq_right hneg, hn, ite_false, add_zero]
  funext t
  unfold record statPrice lin
  have hfin : ∀ n : ℕ, n ∉ range ((t : ℕ) + 1) → resp c₂ n * (if n ≤ (t : ℕ) then d (t - n) else 0) = 0 := fun n hn => by
    rw [ite_eq_right (by simpa [Nat.lt_succ_iff] using hn), mul_zero]
  have hs2 : Summable fun n : ℕ => resp c₂ n * (if n ≤ (t : ℕ) then d (t - n) else 0) :=
    summable_of_ne_finset_zero hfin
  refine (tsum_congr fun n : ℕ => show _ = resp c₂ n * ω ((t : ℕ) - n) +
    resp c₂ n * (if n ≤ (t : ℕ) then d (t - n) else 0) from by
      rw [← mul_add]; exact congrArg _ (hsp t t.2 n)).trans ?_
  rw [((h2 t).of_abs).tsum_add hs2, tsum_eq_sum hfin]
  have e1 : ∑ n ∈ range ((t : ℕ) + 1), resp c₂ n * (if n ≤ (t : ℕ) then d (t - n) else 0) =
      conv (resp c₂) (conv (pef c₂) fun s => lin (dh c₁ c₂) ω s) t :=
    sum_congr rfl fun n hn => by rw [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hn))]; rfl
  rw [e1, resp_conv_pef]
  unfold lin dh
  simp only [sub_mul]
  rw [((h1 t).of_abs).tsum_sub (h2 t).of_abs]; ring

/-- **Change of measure for the passive record.** For every event, `P₂(record ∈ A) = E[1{record of 1 ∈ A} e^{-G}]`. -/
lemma passive_change {v : ℝ≥0} (hv : v ≠ 0) (hc₁ : ∀ N, ∑ j ∈ range N, |c₁ j| ≤ s)
    (hc₂ : ∀ N, ∑ j ∈ range N, |c₂ j| ≤ s) (hs : s < 1) {T : ℕ} {A : Set (Fin T → ℝ)} (hA : MeasurableSet A) :
    ∫⁻ ω in record c₁ T ⁻¹' A, ENNReal.ofReal
      (Real.exp (-expo v (fun t : Fin T => ω (t : ℕ)) fun t => shft c₁ c₂ ω (t : ℕ))) ∂(news v) =
      news v (record c₂ T ⁻¹' A) := by
  set Λ : (ℤ → ℝ) → ℝ≥0∞ := fun ω => ENNReal.ofReal
      (Real.exp (-expo v (fun t : Fin T => ω (t : ℕ)) fun t => shft c₁ c₂ ω (t : ℕ))) with hΛ
  have mΛ : Measurable Λ := by
    have : Measurable fun ω : ℤ → ℝ => expo v (fun t : Fin T => ω (t : ℕ)) fun t => shft c₁ c₂ ω (t : ℕ) := by
      unfold expo
      refine Finset.measurable_sum _ fun t _ => ?_
      have m1 : Measurable fun ω : ℤ → ℝ => ω ((t : ℕ) : ℤ) := measurable_pi_apply _
      have m2 := shft_measurable (c₁ := c₁) (c₂ := c₂) (t : ℕ)
      exact (((m1.const_mul 2).mul m2).add (m2.pow_const 2)).div_const _
    exact (Real.measurable_exp.comp this.neg).ennreal_ofReal
  have mI : Measurable (A.indicator (1 : (Fin T → ℝ) → ℝ≥0∞)) := measurable_one.indicator hA
  have msp := splice_measurable T
  -- both sides as integrals over the split news
  have hL : ∫⁻ ω in record c₁ T ⁻¹' A, Λ ω ∂(news v) =
      ∫⁻ p, A.indicator 1 (record c₁ T (splice p.1 p.2)) * Λ (splice p.1 p.2) ∂((news v).prod (gT v T)) := by
    rw [← lintegral_indicator (record_measurable c₁ T hA)]
    have e : (record c₁ T ⁻¹' A).indicator Λ = fun ω => A.indicator 1 (record c₁ T ω) * Λ ω := by
      funext ω; by_cases h : record c₁ T ω ∈ A
      · rw [Set.indicator_of_mem (by exact h), Set.indicator_of_mem h]; simp
      · rw [Set.indicator_of_notMem (by exact h), Set.indicator_of_notMem h, zero_mul]
    rw [e]; nth_rewrite 1 [← splice_law v T]
    exact lintegral_map ((mI.comp (record_measurable c₁ T)).mul mΛ) msp
  have hR : news v (record c₂ T ⁻¹' A) =
      ∫⁻ p, A.indicator 1 (record c₂ T (splice p.1 p.2)) ∂((news v).prod (gT v T)) := by
    rw [← lintegral_indicator_one (record_measurable c₂ T hA)]
    have e : (record c₂ T ⁻¹' A).indicator (1 : (ℤ → ℝ) → ℝ≥0∞) = fun ω => A.indicator 1 (record c₂ T ω) := rfl
    rw [e]; nth_rewrite 1 [← splice_law v T]
    exact lintegral_map (mI.comp (record_measurable c₂ T)) msp
  have mR : Measurable fun p : (ℤ → ℝ) × (Fin T → ℝ) => A.indicator (1 : (Fin T → ℝ) → ℝ≥0∞)
      (record c₂ T (splice p.1 p.2)) := mI.comp ((record_measurable c₂ T).comp msp)
  rw [hL, hR, lintegral_prod _ mR.aemeasurable]
  have hstep : ∀ z : ℤ → ℝ, ∫⁻ e, A.indicator 1 (record c₂ T (splice z e)) ∂(gT v T) =
      ∫⁻ e, A.indicator 1 (record c₂ T (splice z (e + fun t : Fin T => shft c₁ c₂ (splice z e) (t : ℕ)))) * Λ (splice z e)
        ∂(gT v T) := by
    intro z
    have mz : Measurable fun e : Fin T → ℝ => splice z e := msp.comp (measurable_const.prodMk measurable_id)
    have := girsanov hv T (fun e t => shft c₁ c₂ (splice z e) (t : ℕ))
      (measurable_pi_iff.2 fun t => (shft_measurable _).comp mz) ?_
      (fun e => A.indicator 1 (record c₂ T (splice z e))) (mI.comp ((record_measurable c₂ T).comp mz))
    · rw [← this]
      refine lintegral_congr fun e => ?_
      simp only [hΛ, splice_nat]
    · intro t e e' hee
      unfold shft conv
      refine sum_congr rfl fun j hj => ?_
      congr 1
      unfold lin
      refine tsum_congr fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [dh_zero, zero_mul, zero_mul]
      · congr 1
        unfold splice
        by_cases h : 0 ≤ (((t : ℕ) - j : ℕ) : ℤ) - n ∧ (((t : ℕ) - j : ℕ) : ℤ) - n < T
        · rw [dite_eq_left h, dite_eq_left h]
          exact hee _ (by rw [Fin.lt_def]; simp only; omega)
        · rw [dite_eq_right h, dite_eq_right h]
  simp only [hstep]
  have mfull : Measurable fun p : (ℤ → ℝ) × (Fin T → ℝ) =>
      A.indicator 1 (record c₁ T (splice p.1 p.2)) * Λ (splice p.1 p.2) :=
    (mI.comp ((record_measurable c₁ T).comp msp)).mul (mΛ.comp msp)
  rw [lintegral_prod _ mfull.aemeasurable]
  have hgood : ∀ᵐ ω ∂(news v), (∀ t : ℕ, Summable fun n : ℕ => |resp c₁ n * ω (t - n)|) ∧
      ∀ t : ℕ, Summable fun n : ℕ => |resp c₂ n * ω (t - n)| :=
    (ae_all_iff.2 fun t : ℕ => lin_summable v (summable_of_l1 (resp_l1 hc₁ hs)) t).and
      (ae_all_iff.2 fun t : ℕ => lin_summable v (summable_of_l1 (resp_l1 hc₂ hs)) t)
  rw [← splice_law v T] at hgood
  have hgood' := Measure.ae_ae_of_ae_prod (ae_of_ae_map msp.aemeasurable hgood)
  refine lintegral_congr_ae ?_
  filter_upwards [hgood'] with z hz
  refine lintegral_congr_ae ?_
  filter_upwards [hz] with e he
  rw [record_shift he.1 he.2]

/-- **One stationary passive record.** If a test on `T` consecutive prices has both errors at most `1/4`, then
`1 ≤ 2 (1+s)² η² T`, where `η` bounds the `ℓ¹` gap of the two unit responses and `s` the lag sums. -/
theorem passive_two_point {v : ℝ≥0} (hv : v ≠ 0) (hc₁ : ∀ N, ∑ j ∈ range N, |c₁ j| ≤ s)
    (hc₂ : ∀ N, ∑ j ∈ range N, |c₂ j| ≤ s) (hs : s < 1) (hη : ∀ N, ∑ j ∈ range N, |dh c₁ c₂ j| ≤ η) {T : ℕ}
    {E : Set (Fin T → ℝ)} (hE : MeasurableSet E) (e1 : (passiveLaw c₁ v T).real E ≤ 1 / 4)
    (e2 : (passiveLaw c₂ v T).real Eᶜ ≤ 1 / 4) : 1 ≤ 2 * ((1 + s) * η) ^ 2 * T := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  let G : (ℤ → ℝ) → ℝ := fun ω => expo v (fun t : Fin T => ω (t : ℕ)) fun t => shft c₁ c₂ ω (t : ℕ)
  let B : Set (ℤ → ℝ) := record c₁ T ⁻¹' Eᶜ
  have hB : MeasurableSet B := record_measurable c₁ T hE.compl
  have mom := fun t : ℕ => shft_moments (c₁ := c₁) (c₂ := c₂) v hc₂ hη t
  have hterm : ∀ t : Fin T, Integrable (fun ω : ℤ → ℝ => (2 * ω (t : ℕ) * shft c₁ c₂ ω (t : ℕ) +
      shft c₁ c₂ ω (t : ℕ) ^ 2) / (2 * v)) (news v) ∧ ∫ ω, (2 * ω (t : ℕ) * shft c₁ c₂ ω (t : ℕ) +
      shft c₁ c₂ ω (t : ℕ) ^ 2) / (2 * v) ∂(news v) ≤ ((1 + s) * η) ^ 2 / 2 := by
    intro t
    obtain ⟨i1, m1, i2, m2⟩ := mom t
    have e : ∀ ω : ℤ → ℝ, (2 * ω (t : ℕ) * shft c₁ c₂ ω (t : ℕ) + shft c₁ c₂ ω (t : ℕ) ^ 2) / (2 * v) =
        (v : ℝ)⁻¹ * (ω (t : ℕ) * shft c₁ c₂ ω (t : ℕ)) + (2 * v : ℝ)⁻¹ * shft c₁ c₂ ω (t : ℕ) ^ 2 := fun ω => by
      field_simp
    simp only [e]
    refine ⟨(i1.const_mul _).add (i2.const_mul _), ?_⟩
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, m1, mul_zero, zero_add,
      inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ _ := m2
      _ = _ := by ring
  have iG : Integrable G (news v) := integrable_finsetSum _ fun t _ => (hterm t).1
  have mG : ∫ ω, G ω ∂(news v) ≤ T * (((1 + s) * η) ^ 2 / 2) := by
    simp only [G, expo]
    rw [integral_finsetSum _ fun t _ => (hterm t).1]
    refine (sum_le_sum fun t _ => (hterm t).2).trans ?_
    simp
  have hch := fun {A : Set (Fin T → ℝ)} (hA : MeasurableSet A) =>
    passive_change (c₁ := c₁) (c₂ := c₂) hv hc₁ hc₂ hs hA
  have iexp : Integrable (fun ω => Real.exp (-G ω)) (news v) := by
    refine ⟨(Real.continuous_exp.comp_aestronglyMeasurable iG.aestronglyMeasurable.neg), ?_⟩
    have h := hch MeasurableSet.univ
    simp only [Set.preimage_univ, Measure.restrict_univ, measure_univ] at h
    unfold HasFiniteIntegral
    have e : ∀ ω, ‖Real.exp (-G ω)‖ₑ = ENNReal.ofReal (Real.exp (-G ω)) := fun ω =>
      Real.enorm_eq_ofReal (Real.exp_pos _).le
    simp only [e]; rw [h]; exact ENNReal.one_lt_top
  have hreal : ∀ {A : Set (Fin T → ℝ)}, MeasurableSet A →
      ∫ ω in record c₁ T ⁻¹' A, Real.exp (-G ω) ∂(news v) = (news v).real (record c₂ T ⁻¹' A) := fun {A} hA => by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      iexp.aestronglyMeasurable.restrict, hch hA]; rfl
  have hpass : ∀ (c : ℕ → ℝ) {A : Set (Fin T → ℝ)}, MeasurableSet A →
      (passiveLaw c v T).real A = (news v).real (record c T ⁻¹' A) := fun c A hA => by
    rw [passiveLaw_eq, map_measureReal_apply (record_measurable c T) hA]
  have q1 : ∫ ω in B, Real.exp (-G ω) ∂(news v) ≤ 1 / 4 := by rw [hreal hE.compl, ← hpass c₂ hE.compl]; exact e2
  have q2 : ∫ ω in Bᶜ, Real.exp (-G ω) ∂(news v) = 1 - ∫ ω in B, Real.exp (-G ω) ∂(news v) := by
    have h := integral_add_compl hB iexp
    have h1 := hreal MeasurableSet.univ
    simp only [Set.preimage_univ, setIntegral_univ, probReal_univ] at h1
    linarith
  have p1 : (news v).real Bᶜ ≤ 1 / 4 := by
    have : Bᶜ = record c₁ T ⁻¹' E := by simp [B, Set.preimage_compl]
    rw [this, ← hpass c₁ hE]; exact e1
  have p2 : (news v).real B = 1 - (news v).real Bᶜ := by
    have := probReal_add_probReal_compl (μ := news v) hB; linarith
  -- pointwise: 1 - G/2 ≤ e^{-G/2} ≤ (λ e^{-G} + 1/λ)/2
  have hpt : ∀ (l : ℝ), 0 < l → ∀ ω, 1 - G ω / 2 ≤ (l * Real.exp (-G ω) + l⁻¹) / 2 := by
    intro l hl ω
    have h1 := Real.add_one_le_exp (-(G ω / 2))
    set y := Real.exp (-(G ω / 2))
    have h2 : Real.exp (-G ω) = y ^ 2 := by simp only [y]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2]
    have h3 : 0 ≤ l⁻¹ * (l * y - 1) ^ 2 := by positivity
    have h4 : l⁻¹ * (l * y - 1) ^ 2 = l * y ^ 2 - 2 * y + l⁻¹ := by field_simp; ring
    linarith
  have iH : Integrable (fun ω => 1 - G ω / 2) (news v) := (integrable_const _).sub (iG.div_const _)
  have hset : ∀ (l : ℝ), 0 < l → ∀ {A : Set (ℤ → ℝ)}, MeasurableSet A → ∫ ω in A, (1 - G ω / 2) ∂(news v) ≤
      (l * ∫ ω in A, Real.exp (-G ω) ∂(news v) + l⁻¹ * (news v).real A) / 2 := by
    intro l hl A hA
    calc _ ≤ ∫ ω in A, (l * Real.exp (-G ω) + l⁻¹) / 2 ∂(news v) :=
          integral_mono iH.integrableOn
            (((iexp.integrableOn.const_mul l).add (integrable_const _)).div_const 2) fun ω => hpt l hl ω
      _ = _ := by
          rw [integral_div, integral_add (iexp.integrableOn.const_mul l) (integrable_const _), integral_const_mul,
            setIntegral_const, smul_eq_mul, mul_comm (l⁻¹)]
  have t1 := hset (7 / 4) (by norm_num) hB
  have t2 := hset (4 / 7) (by norm_num) hB.compl
  have t3 := integral_add_compl hB iH
  have t4 : ∫ ω, (1 - G ω / 2) ∂(news v) = 1 - (∫ ω, G ω ∂(news v)) / 2 := by
    rw [integral_sub (integrable_const _) (iG.div_const _), integral_div]; simp
  rw [q2] at t2
  norm_num at t1 t2
  nlinarith

end Passive

/-! ## Part 5. Sample sizes for any matched pair of rules -/

/-- Two `K`-point rules on `[-1, 1]` with distinct nodes, mean zero and equal moments of order `< 2K - 1`. -/
structure Matched (K : ℕ) (w s w' s' : Fin K → ℝ) : Prop where
  rule : IsRule w s
  rule' : IsRule w' s'
  inj : Function.Injective s
  inj' : Function.Injective s'
  mean : ∑ i, w i * s i = 0
  mom : ∀ j < 2 * K - 1, ∑ i, w i * s i ^ j = ∑ i, w' i * s' i ^ j

lemma Matched.mean' {K : ℕ} (hK : 2 ≤ K) {w s w' s' : Fin K → ℝ} (h : Matched K w s w' s') : ∑ i, w' i * s' i = 0 := by
  have := h.mom 1 (by omega); simp only [pow_one] at this; rw [← this, h.mean]

lemma pop_apply_self {K : ℕ} {W c Δ : ℝ} {w s : Fin K → ℝ} (hs : Function.Injective s) (hΔ : Δ ≠ 0) (i : Fin K) :
    pop W c Δ w s (c + Δ * s i) = W * w i := by
  unfold pop ofGroups
  rw [Finsupp.finsetSum_apply, sum_eq_single i (fun j _ hj => Finsupp.single_eq_of_ne fun h => hj (hs ?_)) (by simp)]
  · simp
  · have : Δ * s j = Δ * s i := by linarith
    exact mul_left_cancel₀ hΔ this

lemma pop_support {K : ℕ} {W c Δ : ℝ} {w s : Fin K → ℝ} (hW : 0 < W) (h : IsRule w s) (hs : Function.Injective s)
    (hΔ : Δ ≠ 0) : (pop W c Δ w s).support = univ.image fun i => c + Δ * s i := by
  ext x
  rw [Finsupp.mem_support_iff, mem_image]
  constructor
  · intro hx
    by_contra hcon
    refine hx ?_
    unfold pop ofGroups
    rw [Finsupp.finsetSum_apply]
    exact sum_eq_zero fun j _ => Finsupp.single_eq_of_ne fun h => hcon ⟨j, mem_univ j, h.symm⟩
  · rintro ⟨i, _, rfl⟩
    rw [pop_apply_self hs hΔ]; exact (mul_pos hW (h.pos i)).ne'

lemma pop_card {K : ℕ} {W c Δ : ℝ} {w s : Fin K → ℝ} (hW : 0 < W) (h : IsRule w s) (hs : Function.Injective s)
    (hΔ : Δ ≠ 0) : (pop W c Δ w s).support.card = K := by
  rw [pop_support hW h hs hΔ, card_image_of_injective _ fun i j hij => hs ?_, card_univ, Fintype.card_fin]
  have : Δ * s i = Δ * s j := by simpa using hij
  exact mul_left_cancel₀ hΔ this

lemma budget_pop (a κ W c Δ : ℝ) (w s : ι → ℝ) :
    budget a κ (pop W c Δ w s) = a + κ * W * ∑ i, w i / (1 - (c + Δ * s i)) := by
  unfold pop; rw [budget_ofGroups, mul_assoc]; congr 2; rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_div_assoc]

/-- With mean zero the budget stays below `(1 + s₀)/2`, `s₀ = a + κW/(1 - r_c)`: the printed Schur condition alone
keeps the pair uniformly away from instability. -/
lemma budget_pop_lt {w s : ι → ℝ} (h : IsRule w s) (hm : ∑ i, w i * s i = 0) {a κ W c Δ : ℝ} (hκ : 0 < κ) (hW : 0 < W)
    (hΔ : 0 < Δ) (h1 : c + Δ < 1) (hS : a + κ * W / (1 - c - Δ) < 1) :
    budget a κ (pop W c Δ w s) < (1 + (a + κ * W / (1 - c))) / 2 := by
  rw [budget_pop]
  set u := 1 - c
  have hu : 0 < u := by simp only [u]; linarith
  have huΔ : 0 < u - Δ := by simp only [u]; linarith
  have hprod : 0 < u ^ 2 - Δ ^ 2 := by nlinarith
  have hterm : ∀ i, w i / (1 - (c + Δ * s i)) ≤ (u * w i + Δ * (w i * s i)) / (u ^ 2 - Δ ^ 2) := fun i => by
    obtain ⟨l, r⟩ := abs_le.1 (h.node i)
    have hd : 0 < 1 - (c + Δ * s i) := by simp only [u] at huΔ; nlinarith
    rw [div_le_div_iff₀ hd hprod]
    have e : (u * w i + Δ * (w i * s i)) * (1 - (c + Δ * s i)) - w i * (u ^ 2 - Δ ^ 2) =
        w i * Δ ^ 2 * (1 - s i ^ 2) := by simp only [u]; ring
    have : 0 ≤ w i * Δ ^ 2 * (1 - s i ^ 2) := by
      have := (h.pos i).le
      have : 0 ≤ 1 - s i ^ 2 := by nlinarith
      positivity
    linarith
  have hsum : ∑ i, w i / (1 - (c + Δ * s i)) ≤ (1 / (u - Δ) + 1 / u) / 2 := by
    calc _ ≤ ∑ i, (u * w i + Δ * (w i * s i)) / (u ^ 2 - Δ ^ 2) := sum_le_sum fun i _ => hterm i
      _ = u / (u ^ 2 - Δ ^ 2) := by
          rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, h.mass, hm]; ring
      _ ≤ _ := by
          rw [div_add_div _ _ huΔ.ne' hu.ne', div_div, div_le_div_iff₀ hprod (by positivity)]
          nlinarith [mul_pos hu huΔ, mul_pos hΔ hu, mul_pos hΔ huΔ, mul_pos (mul_pos hΔ hu) huΔ, mul_pos (mul_pos hΔ hΔ) huΔ]
  have h2 := mul_le_mul_of_nonneg_left hsum (mul_pos hκ hW).le
  have e : κ * W * ((1 / (u - Δ) + 1 / u) / 2) = (κ * W / (u - Δ) + κ * W / u) / 2 := by ring
  rw [e] at h2
  linarith

lemma pop_admissible {K : ℕ} {w s : Fin K → ℝ} (h : IsRule w s) (hinj : Function.Injective s) {a κ W c Δ : ℝ}
    (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hΔ : 0 < Δ) (hc : Δ < c) (h1 : c + Δ < 1)
    (hS : budget a κ (pop W c Δ w s) < 1) : Admissible a κ (pop W c Δ w s) where
  a_nonneg := ha
  κ_pos := hκ
  rate r hr := by
    rw [pop_support hW h hinj hΔ.ne', mem_image] at hr
    obtain ⟨i, _, rfl⟩ := hr
    obtain ⟨l, r⟩ := abs_le.1 (h.node i)
    constructor <;> nlinarith
  weight r := by
    unfold pop ofGroups; rw [Finsupp.finsetSum_apply]
    refine sum_nonneg fun i _ => ?_
    rw [Finsupp.single_apply]; split_ifs
    exacts [(mul_pos hW (h.pos i)).le, le_rfl]
  stable := hS

/-- **Kernel gap and sample sizes for every matched pair**, with constants depending only on
`(K, r_c, W, a, κ)`: they do not depend on the spacing `Δ`, the noise, or the record. -/
theorem matched_sample_size {K : ℕ} (hK : 2 ≤ K) {w s w' s' : Fin K → ℝ} (h : Matched K w s w' s') {c W a κ : ℝ}
    (hW : 0 < W) (ha : 0 ≤ a) (hκ : 0 < κ) :
    ∃ C > 0, ∃ γ > 0, ∀ Δ, 0 < Δ → Δ < c → c + Δ < 1 → a + κ * W / (1 - c - Δ) < 1 →
      Admissible a κ (pop W c Δ w s) ∧ Admissible a κ (pop W c Δ w' s') ∧
      (Summable fun m => (kern (pop W c Δ w s) m - kern (pop W c Δ w' s') m) ^ 2) ∧
      √(∑' m, (kern (pop W c Δ w s) m - kern (pop W c Δ w' s') m) ^ 2) ≤ C * W * Δ ^ (2 * K - 1) ∧
      (∀ (σ : ℝ), 0 < σ → ∀ (N L : ℕ) (E : Set (Fin N × Fin L → ℝ)), MeasurableSet E →
        (resetLaw N L (resp (coef a κ (pop W c Δ w s))) σ).real E ≤ 1 / 4 →
        (resetLaw N L (resp (coef a κ (pop W c Δ w' s'))) σ).real Eᶜ ≤ 1 / 4 →
        γ * σ ^ 2 / Δ ^ (4 * K - 2) ≤ N) ∧
      (∀ (v : ℝ≥0), v ≠ 0 → ∀ (T : ℕ) (E : Set (Fin T → ℝ)), MeasurableSet E →
        (passiveLaw (coef a κ (pop W c Δ w s)) v T).real E ≤ 1 / 4 →
        (passiveLaw (coef a κ (pop W c Δ w' s')) v T).real Eᶜ ≤ 1 / 4 →
        γ / Δ ^ (4 * K - 2) ≤ T) := by
  set s₀ := a + κ * W / (1 - c) with hs₀
  by_cases hs0 : s₀ < 1 ∧ c < 1
  swap
  · refine ⟨1, one_pos, 1, one_pos, fun Δ hΔ _ h1 hS => absurd ?_ hs0⟩
    refine ⟨lt_of_le_of_lt ?_ hS, by linarith⟩
    have : κ * W / (1 - c) ≤ κ * W / (1 - c - Δ) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    linarith
  obtain ⟨hs0, hc1⟩ := hs0
  have hκW : 0 < κ * W := by positivity
  have ha1 : 0 < 1 - a := by
    have : 0 < κ * W / (1 - c) := div_pos hκW (by linarith)
    linarith
  set b := (1 + s₀) / 2 with hb
  have hb1 : 0 < 1 - b := by rw [hb]; linarith
  have hb0 : 0 ≤ b := by
    have : 0 < κ * W / (1 - c) := div_pos hκW (by linarith)
    rw [hb]; linarith
  set q := κ * W / (1 - a) with hq
  have hq0 : 0 < q := by positivity
  set C := 2 / q ^ (2 * K) with hC
  have hC0 : 0 < C := by positivity
  set D := κ * (C * W) / (1 - b) ^ 2 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨C, hC0, min (1 / D ^ 2) (1 / (2 * ((1 + b) * D) ^ 2)), by positivity, ?_⟩
  intro Δ hΔ hΔc h1 hS
  have hρ : q ≤ 1 - (c + Δ) := by
    have h2 : κ * W / (1 - c - Δ) < 1 - a := by linarith
    rw [div_lt_iff₀ (by linarith)] at h2
    rw [hq, div_le_iff₀ ha1]; nlinarith
  have hS1 := budget_pop_lt h.rule h.mean hκ hW hΔ h1 hS
  have hS2 := budget_pop_lt h.rule' (h.mean' hK) hκ hW hΔ h1 hS
  have A1 := pop_admissible h.rule h.inj ha hκ hW hΔ hΔc h1 (by linarith)
  have A2 := pop_admissible h.rule' h.inj' ha hκ hW hΔ hΔc h1 (by linarith)
  set M₁ := pop W c Δ w s
  set M₂ := pop W c Δ w' s'
  have hker : ∀ N, ∑ m ∈ range N, |kern M₁ m - kern M₂ m| ≤ C * W * Δ ^ (2 * K - 1) := fun N => by
    refine (kern_gap_l1 h.rule h.rule' hW.le (by linarith) hΔ.le h1 h.mom N).trans ?_
    rw [show 2 * K - 1 + 1 = 2 * K by omega, hC]
    have : 1 / (1 - (c + Δ)) ^ (2 * K) ≤ 1 / q ^ (2 * K) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hq0.le hρ _)
    calc 2 * W * Δ ^ (2 * K - 1) * (1 / (1 - (c + Δ)) ^ (2 * K)) ≤ 2 * W * Δ ^ (2 * K - 1) * (1 / q ^ (2 * K)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hsq := sq_sum_le_of_l1 hker
  have hsum : Summable fun m => (kern M₁ m - kern M₂ m) ^ 2 := summable_of_sum_range_le (fun _ => sq_nonneg _) hsq
  have hcoef : ∀ N, ∑ j ∈ range N, |coef a κ M₁ j - coef a κ M₂ j| ≤ κ * (C * W * Δ ^ (2 * K - 1)) := fun N => by
    have e : ∀ j, |coef a κ M₁ j - coef a κ M₂ j| = κ * |kern M₁ j - kern M₂ j| := fun j => by
      unfold coef; rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hκ]
    simp only [e, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hker N) hκ.le
  have hl1 := fun N => (coef_l1 A1 N).trans hS1.le
  have hl2 := fun N => (coef_l1 A2 N).trans hS2.le
  have hresp : ∀ N, ∑ t ∈ range N, |dh (coef a κ M₁) (coef a κ M₂) t| ≤ D * Δ ^ (2 * K - 1) := fun N => by
    refine (resp_diff_l1 hl1 hl2 (by linarith) hcoef N).trans (le_of_eq ?_)
    rw [hD]; ring
  have hpow : (Δ ^ (2 * K - 1)) ^ 2 = Δ ^ (4 * K - 2) := by rw [← pow_mul]; congr 1; omega
  have hΔp : 0 < Δ ^ (4 * K - 2) := by positivity
  refine ⟨A1, A2, hsum, ?_, ?_, ?_⟩
  · rw [Real.sqrt_le_left (by positivity)]
    exact Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) hsq
  · intro σ hσ N L E hE e0 e1
    have h2 := reset_two_point hσ hE e0 e1
    have h3 : ∑ t ∈ range L, (resp (coef a κ M₂) t - resp (coef a κ M₁) t) ^ 2 ≤ D ^ 2 * Δ ^ (4 * K - 2) := by
      have := sq_sum_le_of_l1 hresp L
      rw [mul_pow, hpow] at this
      refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) this
      unfold dh; ring
    have h4 : σ ^ 2 ≤ N * (D ^ 2 * Δ ^ (4 * K - 2)) :=
      h2.le.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg N))
    rw [div_le_iff₀ hΔp]
    calc _ ≤ 1 / D ^ 2 * σ ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg σ)
      _ ≤ 1 / D ^ 2 * (N * (D ^ 2 * Δ ^ (4 * K - 2))) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by field_simp
  · intro v hv T E hE e0 e1
    have h2 := passive_two_point hv hl1 hl2 (by linarith) hresp hE e0 e1
    have e : ((1 + b) * (D * Δ ^ (2 * K - 1))) ^ 2 = ((1 + b) * D) ^ 2 * Δ ^ (4 * K - 2) := by
      rw [← hpow]; ring
    rw [e] at h2
    rw [div_le_iff₀ hΔp]
    have hpos : 0 < 2 * ((1 + b) * D) ^ 2 := by positivity
    calc _ ≤ 1 / (2 * ((1 + b) * D) ^ 2) := min_le_right _ _
      _ ≤ T * Δ ^ (4 * K - 2) := by
          rw [div_le_iff₀ hpos]; linarith

/-! ## Part 6. The Wasserstein-1 distance and its lower bound -/

/-- `π` is a coupling of the finite-support measures `M` and `M'`. -/
structure Coupling (M M' : ℝ →₀ ℝ) (π : ℝ × ℝ →₀ ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ π p
  fst : π.mapDomain Prod.fst = M
  snd : π.mapDomain Prod.snd = M'

/-- Transport cost `Σ π(x, y) |x - y|`. -/
noncomputable def cost (π : ℝ × ℝ →₀ ℝ) : ℝ := π.sum fun p v => v * |p.1 - p.2|

/-- **Wasserstein-1 distance** of two finite-support measures of equal mass: least transport cost over couplings. -/
noncomputable def W1 (M M' : ℝ →₀ ℝ) : ℝ := sInf (cost '' {π | Coupling M M' π})

/-- Every Lipschitz test function bounds the cost of every coupling from below. -/
lemma cost_ge {M M' : ℝ →₀ ℝ} {π : ℝ × ℝ →₀ ℝ} (hπ : Coupling M M' π) {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    |(M.sum fun r w => w * f r) - M'.sum fun r w => w * f r| ≤ L * cost π := by
  have e1 : (M.sum fun r w => w * f r) = π.sum fun p v => v * f p.1 := by
    rw [← hπ.fst, Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by ring]
  have e2 : (M'.sum fun r w => w * f r) = π.sum fun p v => v * f p.2 := by
    rw [← hπ.snd, Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by ring]
  rw [e1, e2]; unfold cost Finsupp.sum
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hπ.nonneg p)]
  calc _ ≤ π p * (L * |p.1 - p.2|) := mul_le_mul_of_nonneg_left (hf _ _) (hπ.nonneg p)
    _ = _ := by ring

/-- The product coupling. -/
lemma coupling_exists {w : ι → ℝ} {w' : ι' → ℝ} {W : ℝ} (hW : 0 < W) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i)
    (h : ∑ i, w i = W) (h' : ∑ i, w' i = W) (r : ι → ℝ) (r' : ι' → ℝ) :
    ∃ π, Coupling (ofGroups w r) (ofGroups w' r') π := by
  refine ⟨∑ i, ∑ j, Finsupp.single (r i, r' j) (w i * w' j / W), ?_, ?_, ?_⟩
  · intro p
    rw [Finsupp.finsetSum_apply]
    refine sum_nonneg fun i _ => ?_
    rw [Finsupp.finsetSum_apply]
    refine sum_nonneg fun j _ => ?_
    rw [Finsupp.single_apply]; split_ifs
    · have := hw i; have := hw' j; positivity
    · exact le_rfl
  · simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, ofGroups]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finsupp.single_finsetSum, ← sum_div, ← mul_sum, h', mul_div_assoc, div_self hW.ne', mul_one]
  · simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, ofGroups]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← Finsupp.single_finsetSum, ← sum_div, ← sum_mul, h, mul_comm, mul_div_assoc, div_self hW.ne', mul_one]

/-- Clip to `[-1, 1]`. -/
noncomputable def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

lemma clip_of_abs {x : ℝ} (h : |x| ≤ 1) : clip x = x := by
  obtain ⟨l, r⟩ := abs_le.1 h; unfold clip; rw [min_eq_right r, max_eq_right l]

lemma clip_abs (x : ℝ) : |clip x| ≤ 1 := by
  unfold clip; rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clip_lip (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  unfold clip
  calc _ ≤ |min 1 x - min 1 y| := by
        have := abs_max_sub_max_le_max (-1 : ℝ) (min 1 x) (-1) (min 1 y); simpa using this
    _ ≤ |x - y| := by have := abs_min_sub_min_le_max (1 : ℝ) x 1 y; simpa using this

lemma pow_lip {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n : ℕ) : |x ^ n - y ^ n| ≤ n * |x - y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow]
    have h1 : |x| * |x ^ n - y ^ n| ≤ 1 * (n * |x - y|) := mul_le_mul hx ih (abs_nonneg _) zero_le_one
    have h2 : |x - y| * |y| ^ n ≤ |x - y| * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hy) (abs_nonneg _)
    push_cast; linarith

/-- **The `W₁` separation.** Any two rules whose moments of order `n ≥ 1` differ give populations at distance at least
`(|gap|/n) W Δ`. -/
theorem W1_pop_ge {w s : ι → ℝ} {w' s' : ι' → ℝ} (h : IsRule w s) (h' : IsRule w' s') {W c Δ : ℝ} (hW : 0 < W)
    (hΔ : 0 < Δ) {n : ℕ} (hn : 0 < n) :
    |∑ i, w i * s i ^ n - ∑ i, w' i * s' i ^ n| / n * W * Δ ≤ W1 (pop W c Δ w s) (pop W c Δ w' s') := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let f : ℝ → ℝ := fun x => clip ((x - c) / Δ) ^ n
  have hf : ∀ x y, |f x - f y| ≤ n / Δ * |x - y| := fun x y => by
    refine (pow_lip (clip_abs _) (clip_abs _) n).trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((clip_lip _ _).trans (le_of_eq ?_)) hn'.le
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hΔ]
  have hval : ∀ {κ : Type} [Fintype κ] {u t : κ → ℝ}, IsRule u t →
      ((pop W c Δ u t).sum fun r x => x * f r) = W * ∑ i, u i * t i ^ n := by
    intro κ _ u t hu
    unfold pop; rw [sum_ofGroups, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [f]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hΔ.ne', clip_of_abs (hu.node i)]; ring
  unfold W1
  refine le_csInf ?_ ?_
  · obtain ⟨π, hπ⟩ := coupling_exists hW (fun i => (mul_pos hW (h.pos i)).le) (fun i => (mul_pos hW (h'.pos i)).le)
      (by rw [← mul_sum, h.mass, mul_one]) (by rw [← mul_sum, h'.mass, mul_one]) (fun i => c + Δ * s i)
      fun i => c + Δ * s' i
    exact ⟨_, π, hπ, rfl⟩
  · rintro _ ⟨π, hπ, rfl⟩
    have := cost_ge hπ hf
    rw [hval h, hval h', ← mul_sub, abs_mul, abs_of_pos hW, div_mul_eq_mul_div, le_div_iff₀ hΔ] at this
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hn']
    linarith

/-! ## Part 7. Theorem `n:cost` -/

/-- `(w, s)` is the `K`-point Gauss–Legendre rule for the uniform probability on `[-1, 1]`: increasing nodes in
`(-1, 1)`, positive weights, exact through degree `2K - 1`. -/
structure IsGauss (K : ℕ) (w s : Fin K → ℝ) : Prop where
  mono : StrictMono s
  mem : ∀ i, s i ∈ Set.Ioo (-1 : ℝ) 1
  pos : ∀ i, 0 < w i
  exact : ∀ p : Polynomial ℝ, p.natDegree ≤ 2 * K - 1 → ∑ i, w i * p.eval (s i) = (∫ x in (-1 : ℝ)..1, p.eval x) / 2

/-- `(w, s)` is the `K`-point (left) Gauss–Radau rule: a node at `-1`, exact through degree `2K - 2`. -/
structure IsRadau (K : ℕ) (w s : Fin K → ℝ) : Prop where
  mono : StrictMono s
  left : ∃ i, s i = -1
  mem : ∀ i, |s i| ≤ 1
  pos : ∀ i, 0 < w i
  exact : ∀ p : Polynomial ℝ, p.natDegree ≤ 2 * K - 2 → ∑ i, w i * p.eval (s i) = (∫ x in (-1 : ℝ)..1, p.eval x) / 2

/-- The Gauss and Gauss–Radau rules exist, match, and differ at order `2K - 1`. -/
theorem gauss_radau_pair {K : ℕ} (hK : 2 ≤ K) : ∃ wG sG wR sR : Fin K → ℝ, IsGauss K wG sG ∧ IsRadau K wR sR ∧
    Matched K wG sG wR sR ∧ ∑ i, wG i * sG i ^ (2 * K - 1) ≠ ∑ i, wR i * sR i ^ (2 * K - 1) := by
  obtain ⟨sG, wG, sR, wR, mG, mR, r0, iG, aG, aR, pG, pR, sumG, sumR, mm, gap, exG, exR⟩ :=
    V77GaussRadau.p1_gauss_radau_general_K_exists K hK
  refine ⟨wG, sG, wR, sR, ⟨mG, iG, pG, exG⟩, ⟨mR, ⟨_, r0⟩, aR, pR, exR⟩,
    ⟨⟨aG, pG, sumG⟩, ⟨aR, pR, sumR⟩, mG.injective, mR.injective, ?_, mm⟩, gap⟩
  have := exG Polynomial.X (by rw [Polynomial.natDegree_X]; omega)
  simp only [Polynomial.eval_X] at this
  rw [this, integral_id]; norm_num

/-- **Main Theorem `n:cost` (The cost of composition).** For every `K ≥ 2` there are the `K`-point Gauss and
Gauss–Radau rules and `c_K > 0` such that, for every center, total weight and price impact, there are `C, γ > 0` with
the following for **every** half-spacing `Δ` that satisfies the printed Schur condition. The affine images `M₁, M₂` are
stable `K`-group economies with `W₁(M₁, M₂) ≥ c_K W Δ` and `‖k(M₁) - k(M₂)‖₂ ≤ C W Δ^(2K-1)`; any test with both
errors at most `1/4` needs `N ≥ γ σ² Δ^{-(4K-2)}` reset records, of any number `L` of lags, or a stationary passive
record of length `T ≥ γ Δ^{-(4K-2)}`. -/
theorem cost_of_composition {K : ℕ} (hK : 2 ≤ K) :
    ∃ wG sG wR sR : Fin K → ℝ, IsGauss K wG sG ∧ IsRadau K wR sR ∧ ∃ cK > 0,
      ∀ c W a κ : ℝ, 0 < W → 0 ≤ a → 0 < κ → ∃ C > 0, ∃ γ > 0,
      ∀ Δ, 0 < Δ → Δ < c → c + Δ < 1 → a + κ * W / (1 - c - Δ) < 1 →
      let M₁ := pop W c Δ wG sG
      let M₂ := pop W c Δ wR sR
      Admissible a κ M₁ ∧ Admissible a κ M₂ ∧ M₁.support.card = K ∧ M₂.support.card = K ∧
      cK * W * Δ ≤ W1 M₁ M₂ ∧
      (Summable fun m => (kern M₁ m - kern M₂ m) ^ 2) ∧
      √(∑' m, (kern M₁ m - kern M₂ m) ^ 2) ≤ C * W * Δ ^ (2 * K - 1) ∧
      (∀ (σ : ℝ), 0 < σ → ∀ (N L : ℕ) (E : Set (Fin N × Fin L → ℝ)), MeasurableSet E →
        (resetLaw N L (resp (coef a κ M₁)) σ).real E ≤ 1 / 4 →
        (resetLaw N L (resp (coef a κ M₂)) σ).real Eᶜ ≤ 1 / 4 → γ * σ ^ 2 / Δ ^ (4 * K - 2) ≤ N) ∧
      (∀ (v : ℝ≥0), v ≠ 0 → ∀ (T : ℕ) (E : Set (Fin T → ℝ)), MeasurableSet E →
        (passiveLaw (coef a κ M₁) v T).real E ≤ 1 / 4 →
        (passiveLaw (coef a κ M₂) v T).real Eᶜ ≤ 1 / 4 → γ / Δ ^ (4 * K - 2) ≤ T) := by
  obtain ⟨wG, sG, wR, sR, hG, hR, hm, hgap⟩ := gauss_radau_pair hK
  have hn : 0 < 2 * K - 1 := by omega
  refine ⟨wG, sG, wR, sR, hG, hR, |∑ i, wG i * sG i ^ (2 * K - 1) - ∑ i, wR i * sR i ^ (2 * K - 1)| / (2 * K - 1 : ℕ),
    div_pos (abs_pos.2 (sub_ne_zero.2 hgap)) (by exact_mod_cast hn), fun c W a κ hW ha hκ => ?_⟩
  obtain ⟨C, hC, γ, hγ, H⟩ := matched_sample_size (c := c) hK hm hW ha hκ
  refine ⟨C, hC, γ, hγ, fun Δ hΔ hΔc h1 hS => ?_⟩
  obtain ⟨A1, A2, hs, hl, hr, hp⟩ := H Δ hΔ hΔc h1 hS
  exact ⟨A1, A2, pop_card hW hm.rule hm.inj hΔ.ne', pop_card hW hm.rule' hm.inj' hΔ.ne',
    W1_pop_ge hm.rule hm.rule' hW hΔ hn, hs, hl, hr, hp⟩

end V77Cost
