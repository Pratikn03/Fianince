import Proofs.Formal.V77_BaseOrder
import Proofs.Formal.V77_Sweep
set_option linter.all false

/-!
# cor:kink_groups (ii)--(v)

Part (i) and the budget bound of (iii) are in `V77_BaseOrder` (`groups_first_response`,
`groups_truncated`, `groups_pooled`, `halt_budget`); the slope jump of (i) is `slope_jump` here.

* **(ii)** `groups_hard_pair`: for every `K ≥ 2` there are `c_K > 0`, `0 < u_K ≤ K²`, depending on
  `K` only, `c₂ = ½`, `u₂ = 2`, with everything in the printed statement, for EVERY `K`-node
  Gauss--Legendre rule and EVERY left Gauss--Radau rule on `[-1,1]` (weights normalized to sum 1);
  both exist (`rules_exist`) and each is unique (`gauss_unique`, `radau_unique`).  The weights carry
  no `Δη`: the paper's markets have memory rates affine in the nodes and weights `W ωᵢ`.
* **(iii)** `halt_rate`: the bisection design, its accuracy, and its explicit number of records.
* **(iv)** `second_response` (S-prop:second_response) and `first_silent`.
* **(v)** `probes_identify`, and `probes_identify_common` for a common known deadband.

DIFFERENCES FROM PRINT.
* (ii), lower bound: proved with the constant `4σ²` instead of the printed `2σ²`, by the Gaussian
  affinity instead of `KL` and Bretagnolle--Huber; the printed bound is also stated.  Tests are
  randomized (seed in `U`) and the pulses may depend on the seed and on all earlier records.  The
  two `β` conditions are on the two error probabilities.  In the midpoint test ties count as errors.
* (ii), weights: proved without orthogonal polynomials.  An endpoint inequality on `[0,1]`
  (`endpoint`, from partial fractions) is applied on both sides of a node (`christoffel`).
* (iii): noise is independent within a round; nothing is assumed across rounds.  The `O(ε⁻²)` is an
  explicit bound with one logarithm of `1/ε` in front and one inside.
* (iv): `K · n₀` kept records.  The kept first-period noise is any variable in `[-σ,σ]`; the
  second-period noise of the kept records is iid `N(0,σ²)`, which is what independence of the
  selection gives.  The share `0.68` of kept records is not used or proved.  Groups are numbered
  from `0`, and `w K = 0`.
* (v): probes with `x₀ ≥ 0` and `x₁ > 0` are enough.  Dates `0` and `1` probes enter only through
  the second response, as in the printed proof.

The existence proof for the two rules (section `V77Quad`, from `polyAnti` to `gauss_radau_exists`)
is copied from `research_extension/current_manuscript_lean_20261008/CurrentProofs/
Paper1QuadratureAndStatisticalClosure.lean`, which is a separate package and cannot be imported.
-/

namespace V77Quad
open Finset BigOperators Polynomial Filter Topology MeasureTheory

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
    push_neg at hall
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
          rw [Fin.lt_iff_val_lt_val]; dsimp; omega)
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

/-- **Theorem 5.1 & Proposition 7.1 (Existence of the `K`-point Gauss–Legendre & Gauss–Radau pair
for EVERY `K ≥ 2`, proved outright without external quadrature assumptions).** -/
theorem gauss_radau_exists (K : ℕ) (hK : 2 ≤ K) :
    ∃ sG wG sR wR : Fin K → ℝ, Function.Injective sG ∧ (∀ i, sG i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      Function.Injective sR ∧ (∀ i, sR i ∈ Set.Icc (-1 : ℝ) 1) ∧ (∃ i, sR i = -1) ∧
      (∀ p : ℝ[X], p.natDegree ≤ 2 * K - 1 → ∑ i, wG i * p.eval (sG i) = polyDefInt p / 2) ∧
      (∀ p : ℝ[X], p.natDegree ≤ 2 * K - 2 → ∑ i, wR i * p.eval (sR i) = polyDefInt p / 2) := by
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
  exact ⟨sG, wG, sR, wR, hsG_mono.injective, hsG_in, hsR_mono.injective,
    fun i => abs_le.1 (hsR_abs i), ⟨⟨0, by omega⟩, by simp [sR]⟩,
    fun p hp => hexG p (by omega), fun p hp => hexR p (by omega)⟩

end V77Quad

namespace V77Quad
open Finset BigOperators Polynomial MeasureTheory

/-- `∫₀¹ p` for a polynomial, as a linear functional. -/
noncomputable def I01 : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x in (0:ℝ)..1, p.eval x
  map_add' p q := by
    simp only [eval_add]
    exact intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
      (q.continuous.intervalIntegrable _ _)
  map_smul' c p := by
    simp only [eval_smul, RingHom.id_apply]
    exact intervalIntegral.integral_smul c _

lemma I01_X_pow (n : ℕ) : I01 (X ^ n) = 1 / ((n : ℝ) + 1) := by
  show ∫ x in (0:ℝ)..1, (X ^ n : ℝ[X]).eval x = _
  simp [integral_pow]

lemma I01_sq_nonneg (p : ℝ[X]) : 0 ≤ I01 (p * p) := by
  show 0 ≤ ∫ x in (0:ℝ)..1, (p * p).eval x
  refine intervalIntegral.integral_nonneg zero_le_one fun x _ => ?_
  rw [eval_mul]; exact mul_self_nonneg _

lemma I01_sq_eq_zero {p : ℝ[X]} (h : I01 (p * p) = 0) : p = 0 := by
  by_contra hp
  have hpos : 0 < ∫ x in (0:ℝ)..1, (p * p).eval x := by
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Set.Icc (0:ℝ) 1, p.eval x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hp (Polynomial.eq_zero_of_infinite_isRoot p
        ((Set.Icc_infinite (zero_lt_one' ℝ)).mono fun x hx => hall x hx))
    refine intervalIntegral.integral_pos zero_lt_one (p * p).continuous.continuousOn
      (fun x _ => by rw [eval_mul]; exact mul_self_nonneg _) ⟨x, hx, ?_⟩
    rw [eval_mul]; exact lt_of_le_of_ne (mul_self_nonneg _) (mul_self_ne_zero.2 hx0).symm
  exact hpos.ne' h

/-- The endpoint extremal polynomial on `[0,1]`. -/
lemma exists_extremal (K : ℕ) (hK : 1 ≤ K) : ∃ e : ℝ[X], e.degree < K ∧ e.eval 0 = 1 ∧
    (2 ≤ K → e.coeff 1 ≠ 0) ∧
    ∀ q : ℝ[X], q.degree < K → I01 (e * q) = q.eval 0 / (K : ℝ) ^ 2 := by
  -- partial fractions
  set v : ℕ → ℝ := fun j => -((j : ℝ) + 1)
  have hv : Set.InjOn v (range K : Set ℕ) := fun a _ b _ h => by
    have : (a : ℝ) = b := by simp only [v] at h; linarith
    exact_mod_cast this
  set N : ℝ[X] := ∏ i ∈ range (K - 1), (X - C ((i : ℝ) + 1))
  have hN : N.degree < (range K).card := by
    rw [card_range, degree_prod]
    simp only [degree_X_sub_C, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast (by omega : K - 1 < K)
  have hinterp := Lagrange.eq_interpolate hv hN
  set R : ℕ → ℝ := fun j => N.eval (v j) * ∏ l ∈ (range K).erase j, (v j - v l)⁻¹
  have hvne : ∀ j ∈ range K, ∀ l ∈ (range K).erase j, v j - v l ≠ 0 := fun j hj l hl h =>
    (mem_erase.1 hl).1 (hv (mem_erase.1 hl).2 hj (by linarith)) 
  -- evaluation at s ≥ 0
  have hpf : ∀ s : ℕ, ∑ j ∈ range K, R j / ((s : ℝ) + j + 1) =
      N.eval (s : ℝ) / ∏ j ∈ range K, ((s : ℝ) + j + 1) := by
    intro s
    have hne : ∀ j ∈ range K, (s : ℝ) + j + 1 ≠ 0 := fun j _ => by positivity
    rw [eq_div_iff (prod_ne_zero_iff.2 hne)]
    conv_rhs => rw [hinterp]
    rw [Lagrange.interpolate_apply, eval_finset_sum, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [eval_mul, eval_C, Lagrange.basis, eval_prod, ← mul_prod_erase _ _ hj]
    simp only [Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X, prod_mul_distrib]
    have : ∀ l ∈ (range K).erase j, (s : ℝ) - v l = s + l + 1 := fun l _ => by simp only [v]; ring
    rw [prod_congr rfl this]
    have := hne j hj
    have eN : N.eval (v j) = ∏ x ∈ range (K - 1), (v j - ((x : ℝ) + 1)) := by
      simp only [N, eval_prod, eval_sub, eval_X, eval_C]
    simp only [R]
    rw [eN]
    field_simp
  have hR0 : R 0 ≠ 0 := by
    refine mul_ne_zero ?_ (prod_ne_zero_iff.2 fun l hl => inv_ne_zero (hvne 0 (by simp; omega) l hl))
    rw [eval_prod]
    refine prod_ne_zero_iff.2 fun i _ => ?_
    simp only [eval_sub, eval_X, eval_C, v]
    have : (0:ℝ) ≤ i := by positivity
    push_cast; intro h; linarith
  have hR1 : 2 ≤ K → R 1 ≠ 0 := fun h2 => by
    refine mul_ne_zero ?_ (prod_ne_zero_iff.2 fun l hl => inv_ne_zero (hvne 1 (by simp; omega) l hl))
    rw [eval_prod]
    refine prod_ne_zero_iff.2 fun i _ => ?_
    simp only [eval_sub, eval_X, eval_C, v]
    have : (0:ℝ) ≤ i := by positivity
    push_cast; intro h; linarith
  set e : ℝ[X] := ∑ j ∈ range K, C (R j / R 0) * X ^ j
  have hcoeff : ∀ j, e.coeff j = if j ∈ range K then R j / R 0 else 0 := fun j => by
    simp only [e, finset_sum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]
  have hIe : ∀ s : ℕ, I01 (e * X ^ s) = (N.eval (s : ℝ) / ∏ j ∈ range K, ((s : ℝ) + j + 1)) / R 0 := by
    intro s
    rw [← hpf, sum_mul, map_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, ← smul_eq_C_mul, map_smul, I01_X_pow, smul_eq_mul]
    push_cast; ring
  have hzero : ∀ s, 1 ≤ s → s < K → I01 (e * X ^ s) = 0 := fun s h1 h2 => by
    rw [hIe, eval_prod, prod_eq_zero (mem_range.2 (by omega : s - 1 < K - 1))]
    · simp
    · simp only [eval_sub, eval_X, eval_C]; push_cast [Nat.cast_sub h1]; ring
  have hone : I01 (e * X ^ 0) = 1 / (K : ℝ) ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    rw [hIe, div_div, div_eq_div_iff ?_ (by positivity)]
    · simp only [R, N, eval_prod, eval_sub, eval_X, eval_C, v, Nat.add_sub_cancel]
      have e0 : (range (k + 1)).erase 0 = (range k).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext x; simp only [mem_erase, mem_range, mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun h => ⟨x - 1, by omega, by omega⟩, by rintro ⟨y, h, rfl⟩; omega⟩
      have e1 : ∏ i ∈ range k, (((0:ℕ):ℝ) - ((i:ℝ) + 1)) = (-1) ^ k * (k.factorial : ℝ) := by
        rw [← prod_range_add_one_eq_factorial]; push_cast
        rw [← card_range k, ← prod_const, card_range, ← prod_mul_distrib]
        exact prod_congr rfl fun i _ => by ring
      have e2 : ∏ i ∈ range k, (-(((0:ℕ):ℝ) + 1) - ((i:ℝ) + 1)) = (-1) ^ k * ((k+1).factorial : ℝ) := by
        rw [← prod_range_add_one_eq_factorial, prod_range_succ']; push_cast
        rw [zero_add, mul_one, ← card_range k, ← prod_const, card_range, ← prod_mul_distrib]
        exact prod_congr rfl fun i _ => by ring
      have e3 : ∏ j ∈ range (k+1), (((0:ℕ):ℝ) + j + 1) = ((k+1).factorial : ℝ) := by
        rw [← prod_range_add_one_eq_factorial]; push_cast
        exact prod_congr rfl fun i _ => by ring
      have e4 : ∏ l ∈ (range (k+1)).erase 0, (-(((0:ℕ):ℝ) + 1) - -((l:ℝ) + 1))⁻¹ =
          ((k.factorial : ℝ))⁻¹ := by
        rw [e0, prod_map, ← prod_range_add_one_eq_factorial, prod_inv_distrib]; push_cast
        congr 1
        exact prod_congr rfl fun i _ => by simp
      rw [e1, e2, e3, e4, Nat.factorial_succ]
      push_cast
      have : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    · refine mul_ne_zero (prod_ne_zero_iff.2 fun j _ => by positivity) hR0
  have hdeg : e.degree < K := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm; rw [hcoeff, if_neg (by simpa using hm)]
  refine ⟨e, hdeg, ?_, fun h2 => ?_, fun q hq => ?_⟩
  · rw [← coeff_zero_eq_eval_zero, hcoeff, if_pos (by simp; omega), div_self hR0]
  · rw [hcoeff, if_pos (by simp; omega)]; exact div_ne_zero (hR1 h2) hR0
  · have hq2 : q = ∑ i ∈ range K, C (q.coeff i) * X ^ i := by
      ext m
      simp only [finset_sum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq]
      split_ifs with h
      · rfl
      · exact (degree_lt_iff_coeff_zero _ _).1 hq m (by simpa using h)
    have : I01 (e * q) = ∑ i ∈ range K, q.coeff i * I01 (e * X ^ i) := by
      conv_lhs => rw [hq2]
      rw [mul_sum, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show e * (C (q.coeff i) * X ^ i) = C (q.coeff i) * (e * X ^ i) by ring, ← smul_eq_C_mul,
        map_smul, smul_eq_mul]
    rw [this, sum_eq_single 0, hone, coeff_zero_eq_eval_zero]
    · ring
    · intro i hi h0; rw [hzero i (by omega) (mem_range.1 hi), mul_zero]
    · intro h; simp at h; omega

/-- Endpoint inequality on `[0,1]`, with its equality case. -/
lemma endpoint {K : ℕ} {e : ℝ[X]} (hK : 1 ≤ K) (hd : e.degree < K) (h0 : e.eval 0 = 1)
    (he : ∀ q : ℝ[X], q.degree < K → I01 (e * q) = q.eval 0 / (K : ℝ) ^ 2)
    {p : ℝ[X]} (hp : p.degree < K) :
    p.eval 0 ^ 2 / (K : ℝ) ^ 2 ≤ I01 (p * p) ∧
    (I01 (p * p) = p.eval 0 ^ 2 / (K : ℝ) ^ 2 → p = C (p.eval 0) * e) := by
  have key : I01 ((p - C (p.eval 0) * e) * (p - C (p.eval 0) * e)) =
      I01 (p * p) - p.eval 0 ^ 2 / (K : ℝ) ^ 2 := by
    have : (p - C (p.eval 0) * e) * (p - C (p.eval 0) * e) =
        p * p - C (2 * p.eval 0) * (e * p) + C (p.eval 0 ^ 2) * (e * e) := by
      rw [C_mul, C_pow, show (C 2 : ℝ[X]) = 2 from rfl]; ring
    rw [this, map_add, map_sub, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, he p hp,
      he e hd, h0, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨by linarith [key ▸ I01_sq_nonneg (p - C (p.eval 0) * e)], fun h => ?_⟩
  exact sub_eq_zero.1 (I01_sq_eq_zero (by rw [key, h, sub_self]))

/-- `½ ∫_{-1}^1 p`. -/
noncomputable def avg (p : ℝ[X]) : ℝ := (∫ x in (-1:ℝ)..1, p.eval x) / 2

/-- Rescaling to the interval between `s` and `s + h`. -/
lemma I01_comp (p : ℝ[X]) (s h : ℝ) :
    h * I01 (p.comp (C s + C h * X)) = ∫ x in s..(s + h), p.eval x := by
  show h * ∫ x in (0:ℝ)..1, (p.comp (C s + C h * X)).eval x = _
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X]
  have := intervalIntegral.mul_integral_comp_add_mul (f := fun x => p.eval x) (a := 0) (b := 1) h s
  simpa using this

lemma comp_deg {p : ℝ[X]} {K : ℕ} (hp : p.degree < K) (s h : ℝ) :
    (p.comp (C s + C h * X)).degree < K := by
  rcases eq_or_ne p 0 with rfl | h0
  · simpa using hp
  by_cases hc : p.comp (C s + C h * X) = 0
  · rw [hc, degree_zero]; exact WithBot.bot_lt_coe _
  rw [degree_eq_natDegree hc]
  rw [degree_eq_natDegree h0] at hp
  have h1 : (C s + C h * X : ℝ[X]).natDegree ≤ 1 := by
    rw [add_comm]; exact natDegree_linear_le
  have h2 := natDegree_comp_le (p := p) (q := C s + C h * X)
  have h3 : p.natDegree < K := by exact_mod_cast hp
  have : (p.comp (C s + C h * X)).natDegree < K := by nlinarith
  exact_mod_cast this

/-- **Christoffel bound, by splitting `[-1,1]` at the point**: `p(s)² ≤ K² · avg p²` for
`deg p < K`, `|s| ≤ 1`, strictly for `|s| < 1`, `K ≥ 2` and `p(s) ≠ 0`. -/
theorem christoffel {K : ℕ} (hK : 2 ≤ K) {p : ℝ[X]} (hp : p.degree < K) {s : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    p.eval s ^ 2 / (K : ℝ) ^ 2 ≤ avg (p * p) ∧
    (s ∈ Set.Ioo (-1 : ℝ) 1 → p.eval s ≠ 0 → p.eval s ^ 2 / (K : ℝ) ^ 2 < avg (p * p)) := by
  obtain ⟨e, hd, h0, h1, he⟩ := exists_extremal K (by omega)
  set r := p.comp (C s + C (1 - s) * X)
  set l := p.comp (C s + C (-1 - s) * X)
  have hr0 : r.eval 0 = p.eval s := by simp [r, eval_comp]
  have hl0 : l.eval 0 = p.eval s := by simp [l, eval_comp]
  have hr := endpoint (by omega) hd h0 he (comp_deg hp s (1 - s))
  have hl := endpoint (by omega) hd h0 he (comp_deg hp s (-1 - s))
  change r.eval 0 ^ 2 / _ ≤ I01 (r * r) ∧ (I01 (r * r) = _ → r = _) at hr
  change l.eval 0 ^ 2 / _ ≤ I01 (l * l) ∧ (I01 (l * l) = _ → l = _) at hl
  rw [hr0] at hr
  rw [hl0] at hl
  have ir : (1 - s) * I01 (r * r) = ∫ x in s..1, (p * p).eval x := by
    have := I01_comp (p * p) s (1 - s)
    rwa [mul_comp, add_sub_cancel] at this
  have il : (1 + s) * I01 (l * l) = ∫ x in (-1)..s, (p * p).eval x := by
    have := I01_comp (p * p) s (-1 - s)
    rw [mul_comp, add_sub_cancel, intervalIntegral.integral_symm] at this
    linear_combination -this
  have hsum : 2 * avg (p * p) = (1 + s) * I01 (l * l) + (1 - s) * I01 (r * r) := by
    rw [ir, il, avg, intervalIntegral.integral_add_adjacent_intervals]
    · ring
    all_goals exact (p * p).continuous.intervalIntegrable _ _
  have hs1 : 0 ≤ 1 + s := by linarith [hs.1]
  have hs2 : 0 ≤ 1 - s := by linarith [hs.2]
  have a1 := mul_le_mul_of_nonneg_left hl.1 hs1
  have a2 := mul_le_mul_of_nonneg_left hr.1 hs2
  refine ⟨by linarith, fun hs' hne => lt_of_le_of_ne (by linarith) fun heq => ?_⟩
  have p1 : 0 < 1 + s := by linarith [hs'.1]
  have p2 : 0 < 1 - s := by linarith [hs'.2]
  have q1 : I01 (l * l) = p.eval s ^ 2 / (K : ℝ) ^ 2 := by
    refine le_antisymm ?_ hl.1
    have : (1 + s) * I01 (l * l) ≤ (1 + s) * (p.eval s ^ 2 / (K : ℝ) ^ 2) := by linarith
    exact le_of_mul_le_mul_left this p1
  have q2 : I01 (r * r) = p.eval s ^ 2 / (K : ℝ) ^ 2 := by
    refine le_antisymm ?_ hr.1
    have : (1 - s) * I01 (r * r) ≤ (1 - s) * (p.eval s ^ 2 / (K : ℝ) ^ 2) := by linarith
    exact le_of_mul_le_mul_left this p2
  have e1 := hl.2 q1
  have e2 := hr.2 q2
  -- first derivatives at zero
  have d : ∀ h : ℝ, (derivative (p.comp (C s + C h * X))).eval 0 = h * (derivative p).eval s := by
    intro h; rw [derivative_comp]; simp [eval_comp]
  have dl := d (-1 - s)
  have dr := d (1 - s)
  change (derivative l).eval 0 = _ at dl
  change (derivative r).eval 0 = _ at dr
  rw [e1, derivative_C_mul, eval_mul, eval_C] at dl
  rw [e2, derivative_C_mul, eval_mul, eval_C] at dr
  have c1 : (derivative e).eval 0 = e.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
  rw [c1] at dl dr
  have : 2 * (p.eval s * e.coeff 1) = 0 := by linear_combination (1 - s) * dl + (1 + s) * dr
  exact mul_ne_zero two_ne_zero (mul_ne_zero hne (h1 hK)) this

/-- A `K`-node rule on `[-1,1]`, exact for the uniform law up to degree `d`. -/
structure Rule (K d : ℕ) where
  t : Fin K → ℝ
  w : Fin K → ℝ
  inj : Function.Injective t
  mem : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1
  exact' : ∀ p : ℝ[X], p.natDegree ≤ d → ∑ i, w i * p.eval (t i) = avg p

/-- Gauss--Legendre: exact to degree `2K-1`. -/
abbrev Gauss (K : ℕ) := Rule K (2 * K - 1)

/-- Left Gauss--Radau: a node at `-1`, exact to degree `2K-2`. -/
structure Radau (K : ℕ) extends Rule K (2 * K - 2) where
  left : ∃ i, t i = -1

lemma avg_nonneg_sq (p : ℝ[X]) : 0 ≤ avg (p * p) := by
  refine div_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun x _ => ?_) two_pos.le
  rw [eval_mul]; exact mul_self_nonneg _

lemma avg_pos {p : ℝ[X]} (hp : p ≠ 0) (h : ∀ x ∈ Set.Icc (-1:ℝ) 1, 0 ≤ p.eval x) : 0 < avg p := by
  refine div_pos ?_ two_pos
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Set.Icc (-1:ℝ) 1, p.eval x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp (Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.Icc_infinite (by norm_num : (-1:ℝ) < 1)).mono fun x hx => hall x hx))
  exact intervalIntegral.integral_pos (by norm_num) p.continuous.continuousOn
    (fun x hx => h x ⟨hx.1.le, hx.2⟩) ⟨x, hx, lt_of_le_of_ne (h x hx) hx0.symm⟩

lemma avg_one : avg 1 = 1 := by simp [avg]

namespace Rule
variable {K d : ℕ} (R : Rule K d)

/-- Lagrange basis at node `i`. -/
noncomputable def L (i : Fin K) : ℝ[X] := Lagrange.basis univ R.t i

lemma L_self (i : Fin K) : (R.L i).eval (R.t i) = 1 :=
  Lagrange.eval_basis_self R.inj.injOn (mem_univ i)
lemma L_ne {i j : Fin K} (h : i ≠ j) : (R.L i).eval (R.t j) = 0 :=
  Lagrange.eval_basis_of_ne h (mem_univ j)
lemma L_deg (i : Fin K) : (R.L i).natDegree = K - 1 := by
  have := Lagrange.natDegree_basis R.inj.injOn (mem_univ i)
  rwa [card_univ, Fintype.card_fin] at this
lemma L_degree (i : Fin K) : (R.L i).degree < K := by
  have h : R.L i ≠ 0 := fun h => by have := R.L_self i; rw [h] at this; simp at this
  rw [degree_eq_natDegree h, L_deg]
  exact_mod_cast (by have := i.2; omega : K - 1 < K)

lemma w_eq (hd : 2 * K - 2 ≤ d) (i : Fin K) : R.w i = avg (R.L i * R.L i) := by
  rw [← R.exact' _ (natDegree_mul_le.trans (by rw [L_deg]; omega)), sum_eq_single i]
  · rw [eval_mul, L_self]; ring
  · intro j _ h; rw [eval_mul, R.L_ne h.symm]; ring
  · simp

/-- Every weight is at least `1/K²`, and more at an interior node. -/
theorem w_ge (hK : 2 ≤ K) (hd : 2 * K - 2 ≤ d) (i : Fin K) : 1 / (K : ℝ) ^ 2 ≤ R.w i ∧
    (R.t i ∈ Set.Ioo (-1 : ℝ) 1 → 1 / (K : ℝ) ^ 2 < R.w i) := by
  have h := christoffel hK (R.L_degree i) (R.mem i)
  rw [R.L_self, ← R.w_eq hd] at h
  simpa using h

lemma w_pos (hK : 2 ≤ K) (hd : 2 * K - 2 ≤ d) (i : Fin K) : 0 < R.w i :=
  lt_of_lt_of_le (by positivity) (R.w_ge hK hd i).1

lemma w_sum : ∑ i, R.w i = 1 := by
  have := R.exact' 1 (by simp)
  simpa [avg_one] using this

/-- Nodal polynomial. -/
noncomputable def nod : ℝ[X] := ∏ i, (X - C (R.t i))
lemma nod_monic : R.nod.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
lemma nod_deg : R.nod.natDegree = K := by
  unfold nod; rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
lemma nod_eval (i : Fin K) : R.nod.eval (R.t i) = 0 := by
  unfold nod; rw [eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)
lemma nod_root {x : ℝ} (h : R.nod.eval x = 0) : ∃ i, R.t i = x := by
  unfold nod at h; rw [eval_prod, prod_eq_zero_iff] at h
  obtain ⟨i, _, hi⟩ := h
  exact ⟨i, by simp at hi; linarith⟩
lemma nod_orth {q : ℝ[X]} (h : K + q.natDegree ≤ d) : avg (R.nod * q) = 0 := by
  rw [← R.exact' _ (natDegree_mul_le.trans (by rw [nod_deg]; exact h))]
  exact sum_eq_zero fun i _ => by rw [eval_mul, nod_eval]; ring

/-- Two rules with the same node polynomial have the same weights, as a multiset. -/
lemma weights_eq {R' : Rule K d} (hd : 2 * K - 2 ≤ d) (h : R.nod = R'.nod) :
    ∃ σ : Fin K ≃ Fin K, ∀ i, R'.t (σ i) = R.t i ∧ R'.w (σ i) = R.w i := by
  have hex : ∀ i, ∃ j, R'.t j = R.t i := fun i => R'.nod_root (by rw [← h, nod_eval])
  choose f hf using hex
  have hinj : Function.Injective f := fun a b hab => R.inj (by rw [← hf a, ← hf b, hab])
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun i => ⟨hf i, ?_⟩⟩
  show R'.w (f i) = R.w i
  -- integrate the same Lagrange polynomial
  have h1 := R.exact' (R.L i) (by rw [L_deg]; have := i.2; omega)
  have h2 := R'.exact' (R.L i) (by rw [L_deg]; have := i.2; omega)
  rw [sum_eq_single i (fun j _ hj => by rw [R.L_ne hj.symm, mul_zero]) (by simp), L_self,
    mul_one] at h1
  rw [sum_eq_single (f i) (fun j _ hj => ?_) (by simp), hf, L_self, mul_one] at h2
  · rw [h1, h2]
  · obtain ⟨k, rfl⟩ := (Finite.injective_iff_surjective.1 hinj) j
    rw [hf, R.L_ne (fun h => hj (by rw [h])), mul_zero]
end Rule

lemma avg_sub (p q : ℝ[X]) : avg (p - q) = avg p - avg q := by
  unfold avg
  simp only [eval_sub]
  rw [intervalIntegral.integral_sub (p.continuous.intervalIntegrable _ _)
    (q.continuous.intervalIntegrable _ _)]
  ring

lemma sub_monic_deg {p q : ℝ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : p.Monic) (hq : q.Monic)
    (h1 : p.natDegree = n) (h2 : q.natDegree = n) : (p - q).natDegree ≤ n - 1 := by
  by_cases h : p - q = 0
  · rw [h]; simp
  have hdd : p.degree = q.degree := by
    rw [degree_eq_natDegree hp.ne_zero, degree_eq_natDegree hq.ne_zero, h1, h2]
  have hll : p.leadingCoeff = q.leadingCoeff := hp.leadingCoeff.trans hq.leadingCoeff.symm
  have := degree_sub_lt hdd hp.ne_zero hll
  rw [degree_eq_natDegree h, degree_eq_natDegree hp.ne_zero, h1] at this
  have : (p - q).natDegree < n := by exact_mod_cast this
  omega

/-- **The Gauss rule is unique.** -/
theorem gauss_unique {K : ℕ} (hK : 2 ≤ K) (R R' : Gauss K) :
    ∃ σ : Fin K ≃ Fin K, ∀ i, R'.t (σ i) = R.t i ∧ R'.w (σ i) = R.w i := by
  refine R.weights_eq (by omega) ?_
  set δ := R.nod - R'.nod
  have hδ : δ.natDegree ≤ K - 1 :=
    sub_monic_deg (by omega) R.nod_monic R'.nod_monic R.nod_deg R'.nod_deg
  have h0 : avg (δ * δ) = 0 := by
    have : δ * δ = R.nod * δ - R'.nod * δ := by simp only [δ]; ring
    rw [this, avg_sub, R.nod_orth (by omega), R'.nod_orth (by omega), sub_zero]
  by_contra hne
  have := avg_pos (p := δ * δ) (mul_self_ne_zero.2 (sub_ne_zero.2 hne))
    fun x _ => by rw [eval_mul]; exact mul_self_nonneg _
  linarith

/-- **The left Radau rule is unique.** -/
theorem radau_unique {K : ℕ} (hK : 2 ≤ K) (R R' : Radau K) :
    ∃ σ : Fin K ≃ Fin K, ∀ i, R'.t (σ i) = R.t i ∧ R'.w (σ i) = R.w i := by
  refine R.toRule.weights_eq (by omega) ?_
  set δ := R.nod - R'.nod
  have hδ : δ.natDegree ≤ K - 1 :=
    sub_monic_deg (by omega) R.nod_monic R'.nod_monic R.nod_deg R'.nod_deg
  obtain ⟨i, hi⟩ := R.left
  obtain ⟨j, hj⟩ := R'.left
  have hroot : δ.eval (-1) = 0 := by
    have h1 := R.nod_eval i
    have h2 := R'.nod_eval j
    rw [hi] at h1; rw [hj] at h2
    simp only [δ, eval_sub]; rw [h1, h2, sub_zero]
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hroot
  by_contra hne
  have hδ0 : δ ≠ 0 := sub_ne_zero.2 hne
  have hq0 : q ≠ 0 := fun h => hδ0 (by rw [hq, h, mul_zero])
  have hqd : q.natDegree + 1 ≤ K - 1 := by
    have := congrArg natDegree hq
    rw [natDegree_mul (X_sub_C_ne_zero _) hq0, natDegree_X_sub_C] at this
    omega
  have h0 : avg (δ * q) = 0 := by
    have : δ * q = R.nod * q - R'.nod * q := by simp only [δ]; ring
    rw [this, avg_sub, R.toRule.nod_orth (by omega), R'.toRule.nod_orth (by omega), sub_zero]
  have hform : δ * q = (X - C (-1)) * (q * q) := by rw [hq]; ring
  have := avg_pos (p := δ * q) (mul_ne_zero hδ0 hq0) fun x hx => by
    rw [hform, eval_mul, eval_mul]
    refine mul_nonneg ?_ (mul_self_nonneg _)
    simp; linarith [hx.1]
  linarith

/-- **The Radau weight at `-1` is `1/K²`.** -/
theorem radau_left {K : ℕ} (hK : 2 ≤ K) (R : Radau K) {i : Fin K} (hi : R.t i = -1) :
    R.w i = 1 / (K : ℝ) ^ 2 := by
  refine le_antisymm ?_ (R.toRule.w_ge hK le_rfl i).1
  obtain ⟨e, hd, h0, _, he⟩ := exists_extremal K (by omega)
  -- the extremal polynomial, moved to `[-1,1]` with its endpoint at `-1`
  set p := e.comp (C (1/2) + C (1/2) * X)
  have hpd : p.degree < K := comp_deg hd _ _
  have hp1 : p.eval (-1) = 1 := by simp [p, eval_comp]; norm_num [h0]
  have hback : p.comp (C (-1) + C 2 * X) = e := by
    have : (C (1/2) + C (1/2) * X : ℝ[X]).comp (C (-1) + C 2 * X) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul, ← add_assoc, ← C_add]; norm_num
    rw [comp_assoc, this, comp_X]
  have havg : avg (p * p) = 1 / (K : ℝ) ^ 2 := by
    have := I01_comp (p * p) (-1) 2
    rw [mul_comp, hback, he e hd, h0] at this
    unfold avg; norm_num at this ⊢; rw [← this]; ring
  have hpn : p.natDegree ≤ K - 1 := by
    have h : p ≠ 0 := fun h => by rw [h] at hp1; simp at hp1
    rw [degree_eq_natDegree h] at hpd
    have : p.natDegree < K := by exact_mod_cast hpd
    omega
  have hsum := R.exact' (p * p) (natDegree_mul_le.trans (by omega))
  rw [havg] at hsum
  have := single_le_sum (f := fun j => R.w j * (p * p).eval (R.t j)) (fun j _ => by
    simp only [eval_mul]
    exact mul_nonneg (R.toRule.w_pos hK le_rfl j).le (mul_self_nonneg _)) (mem_univ i)
  simp only [hi, eval_mul, hp1, mul_one] at this
  simp only [eval_mul] at hsum
  linarith

/-- Gauss nodes are interior. -/
theorem gauss_interior {K : ℕ} (hK : 2 ≤ K) (R : Gauss K) (i : Fin K) :
    R.t i ∈ Set.Ioo (-1 : ℝ) 1 := by
  have key : ∀ c : ℝ, (c = 1 ∨ c = -1) → R.t i ≠ c := by
    intro c hc h
    -- integrate `(1 - c x) L_i²`
    set q : ℝ[X] := (1 - C c * X) * (R.L i * R.L i)
    have hq0 : R.L i ≠ 0 := fun h => by have := R.L_self i; rw [h] at this; simp at this
    have hl : (1 - C c * X : ℝ[X]) ≠ 0 := fun h' => by
      have := congrArg (eval 0) h'; simp at this
    have hld : (1 - C c * X : ℝ[X]).natDegree ≤ 1 := by
      rw [sub_eq_add_neg, add_comm, ← neg_mul, ← C_neg, ← C_1]; exact natDegree_linear_le
    have hd : q.natDegree ≤ 2 * K - 1 := by
      refine natDegree_mul_le.trans ?_
      have := natDegree_mul_le (p := R.L i) (q := R.L i)
      rw [R.L_deg] at this; omega
    have h1 := R.exact' q hd
    have h2 := avg_pos (p := q) (mul_ne_zero hl (mul_self_ne_zero.2 hq0)) fun x hx => by
      rw [eval_mul, eval_mul]
      refine mul_nonneg ?_ (mul_self_nonneg _)
      rcases hc with rfl | rfl <;> simp <;> linarith [hx.1, hx.2]
    rw [← h1, sum_eq_zero fun j _ => ?_] at h2
    · exact lt_irrefl _ h2
    · by_cases hj : j = i
      · rw [hj, eval_mul, h]; rcases hc with rfl | rfl <;> simp
      · rw [eval_mul, eval_mul, R.L_ne (Ne.symm hj)]; ring
  exact ⟨lt_of_le_of_ne (R.mem i).1 (key _ (Or.inr rfl)).symm,
    lt_of_le_of_ne (R.mem i).2 (key _ (Or.inl rfl))⟩

end V77Quad

namespace V77KinkGroups
open Finset BigOperators Polynomial MeasureTheory V77Quad V77KinkReveals V77KinkCurve V77BaseOrder

lemma avg_eq_polyDefInt (p : ℝ[X]) : avg p = polyDefInt p / 2 := by
  unfold avg polyDefInt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (polyAnti p).eval x)
    (fun x _ => ?_) (p.continuous.intervalIntegrable _ _)]
  have h := p1_poly_hasDerivAt (polyAnti p) x
  rwa [polyAnti_derivative] at h

/-- **Both rules exist** for every `K ≥ 2`. -/
theorem rules_exist (K : ℕ) (hK : 2 ≤ K) : Nonempty (Gauss K) ∧ Nonempty (Radau K) := by
  obtain ⟨sG, wG, sR, wR, h1, h2, h3, h4, h5, h6, h7⟩ := gauss_radau_exists K hK
  exact ⟨⟨⟨sG, wG, h1, fun i => Set.Ioo_subset_Icc_self (h2 i), fun p hp => by
      rw [avg_eq_polyDefInt]; exact h6 p hp⟩⟩,
    ⟨⟨⟨sR, wR, h3, h4, fun p hp => by rw [avg_eq_polyDefInt]; exact h7 p hp⟩, h5⟩⟩⟩

/-- Difference of the two normalized first responses, `u = W A/θ`. -/
noncomputable def D {K : ℕ} (w w' : Fin K → ℝ) (u : ℝ) : ℝ :=
  ∑ i, max (w i * u - 1) 0 - ∑ i, max (w' i * u - 1) 0

lemma D_cont {K : ℕ} (w w' : Fin K → ℝ) : Continuous (D w w') := by unfold D; fun_prop

lemma D_eq_G {K : ℕ} (w w' : Fin K → ℝ) (u : ℝ) :
    D w w' u = G 1 (univ.val.map w) u - G 1 (univ.val.map w') u := by
  unfold D G; simp only [Multiset.map_map]; rfl

lemma D_large {K : ℕ} (hK : 2 ≤ K) (R : Gauss K) (R' : Radau K) {u : ℝ} (hu : (K : ℝ) ^ 2 ≤ u) :
    D R.w R'.w u = 0 := by
  have hK0 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have key : ∀ x : ℝ, 1 / (K : ℝ) ^ 2 ≤ x → max (x * u - 1) 0 = x * u - 1 := fun x hx => by
    refine max_eq_left ?_
    have : 1 / (K : ℝ) ^ 2 * (K : ℝ) ^ 2 ≤ x * u := mul_le_mul hx hu hK0.le (le_trans (by positivity) hx)
    rw [div_mul_cancel₀ _ hK0.ne'] at this; linarith
  unfold D
  rw [sum_congr rfl fun i _ => key _ (R.w_ge hK (by omega) i).1,
    sum_congr rfl fun i _ => key _ (R'.toRule.w_ge hK le_rfl i).1]
  simp only [sum_sub_distrib, ← sum_mul, R.w_sum, R'.toRule.w_sum]; ring

/-- The two weight multisets differ, so the difference is not identically zero. -/
lemma D_ne {K : ℕ} (hK : 2 ≤ K) (R : Gauss K) (R' : Radau K) : ∃ u, 0 < u ∧ D R.w R'.w u ≠ 0 := by
  by_contra h
  push Not at h
  have := (kink_identifies_iff (θ := 1) one_pos (s := univ.val.map R.w) (t := univ.val.map R'.w)
    (by intro w hw; obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hw; exact R.w_pos hK (by omega) i)
    (by intro w hw; obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hw
        exact R'.toRule.w_pos hK le_rfl i)).1
    fun A hA => by have := h A hA; rw [D_eq_G] at this; linarith
  obtain ⟨i, hi⟩ := R'.left
  have hmem : R'.w i ∈ univ.val.map R.w := by rw [this]; exact Multiset.mem_map_of_mem _ (mem_univ i)
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.1 hmem
  have h1 := (R.w_ge hK (by omega) j).2 (gauss_interior hK R j)
  rw [hj, radau_left hK R' hi] at h1
  exact lt_irrefl _ h1

lemma D_perm {K : ℕ} {w₁ w₁' w₂ w₂' : Fin K → ℝ} (h₁ : ∃ σ : Fin K ≃ Fin K, ∀ i, w₁' (σ i) = w₁ i)
    (h₂ : ∃ σ : Fin K ≃ Fin K, ∀ i, w₂' (σ i) = w₂ i) (u : ℝ) : D w₁ w₂ u = D w₁' w₂' u := by
  obtain ⟨σ, hσ⟩ := h₁
  obtain ⟨ρ, hρ⟩ := h₂
  unfold D
  rw [← Equiv.sum_comp σ (fun i => max (w₁' i * u - 1) 0),
    ← Equiv.sum_comp ρ (fun i => max (w₂' i * u - 1) 0)]
  simp only [hσ, hρ]

/-- For `K = 2` the weights are `(½,½)` and `(¼,¾)`, in some order. -/
lemma weights_two (R : Gauss 2) (R' : Radau 2) : (∀ i, R.w i = 1 / 2) ∧
    ((R'.w 0 = 1 / 4 ∧ R'.w 1 = 3 / 4) ∨ (R'.w 0 = 3 / 4 ∧ R'.w 1 = 1 / 4)) := by
  constructor
  · have s0 := R.w_sum
    have a1 : avg (X : ℝ[X]) = 0 := by simp [avg]
    have a3 : avg (X ^ 3 : ℝ[X]) = 0 := by simp [avg, integral_pow]; norm_num
    have s1 := R.exact' X (by simp)
    have s3 := R.exact' (X ^ 3) (by simp)
    rw [a1] at s1; rw [a3] at s3
    simp only [Fin.sum_univ_two, eval_X, eval_pow] at s0 s1 s3
    have p0 := R.w_pos le_rfl (by norm_num) 0
    have p1 := R.w_pos le_rfl (by norm_num) 1
    have hne : R.t 0 ≠ R.t 1 := fun h => by have := R.inj h; simp at this
    -- `t₀(t₀² - t₁²) = 0`
    have e : R.w 0 * R.t 0 * ((R.t 0 - R.t 1) * (R.t 0 + R.t 1)) = 0 := by
      linear_combination s3 - R.t 1 ^ 2 * s1
    have hd := sub_ne_zero.2 hne
    have hopp : R.t 0 + R.t 1 = 0 := by
      rcases mul_eq_zero.1 e with h | h
      · have h0 : R.t 0 = 0 := (mul_eq_zero.1 h).resolve_left p0.ne'
        rw [h0] at s1
        have : R.t 1 = 0 := by
          have : R.w 1 * R.t 1 = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left p1.ne'
        exact absurd (h0.trans this.symm) hne
      · exact (mul_eq_zero.1 h).resolve_left hd
    have h1 : R.t 1 = -R.t 0 := by linarith
    have h0 : R.t 0 ≠ 0 := fun h => hne (by rw [h1, h, neg_zero])
    have : (R.w 0 - R.w 1) * R.t 0 = 0 := by rw [h1] at s1; linarith
    have := (mul_eq_zero.1 this).resolve_right h0
    intro i; fin_cases i <;> simp <;> linarith
  · have s0 := R'.toRule.w_sum
    rw [Fin.sum_univ_two] at s0
    obtain ⟨i, hi⟩ := R'.left
    have h := radau_left le_rfl R' hi
    norm_num at h
    fin_cases i
    · left; simp at h; exact ⟨by linarith, by linarith⟩
    · right; simp at h; exact ⟨by linarith, by linarith⟩

lemma D_two (R : Gauss 2) (R' : Radau 2) (u : ℝ) :
    D R.w R'.w u = 2 * max (u / 2 - 1) 0 - (max (u / 4 - 1) 0 + max (3 * u / 4 - 1) 0) := by
  obtain ⟨h, h'⟩ := weights_two R R'
  unfold D
  rw [Fin.sum_univ_two, Fin.sum_univ_two, h, h]
  have e1 : (1 / 2 : ℝ) * u - 1 = u / 2 - 1 := by ring
  have e2 : (1 / 4 : ℝ) * u - 1 = u / 4 - 1 := by ring
  have e3 : (3 / 4 : ℝ) * u - 1 = 3 * u / 4 - 1 := by ring
  rcases h' with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, e1, e2, e3] <;> ring

/-- **cor:kink_groups (ii), the pair.**  For every `K ≥ 2` there are `c_K > 0` and `0 < u_K ≤ K²`,
depending on `K` only, with `c₂ = ½`, `u₂ = 2`, such that for all Gauss and left-Radau rules: the
Radau rule has a weight equal to `1/K²`, every Gauss weight is larger, `|D|` equals `c_K` at `u_K`
and never exceeds it. -/
theorem hard_pair (K : ℕ) (hK : 2 ≤ K) : ∃ c u : ℝ, 0 < c ∧ 0 < u ∧ u ≤ (K : ℝ) ^ 2 ∧
    (K = 2 → c = 1 / 2 ∧ u = 2) ∧ ∀ (R : Gauss K) (R' : Radau K),
      (∃ i, R'.w i = 1 / (K : ℝ) ^ 2) ∧ (∀ i, 1 / (K : ℝ) ^ 2 < R.w i) ∧
      |D R.w R'.w u| = c ∧ ∀ v, 0 < v → |D R.w R'.w v| ≤ c := by
  have hw : ∀ (R : Gauss K) (R' : Radau K),
      (∃ i, R'.w i = 1 / (K : ℝ) ^ 2) ∧ (∀ i, 1 / (K : ℝ) ^ 2 < R.w i) := fun R R' =>
    ⟨by obtain ⟨i, hi⟩ := R'.left; exact ⟨i, radau_left hK R' hi⟩,
     fun i => (R.w_ge hK (by omega) i).2 (gauss_interior hK R i)⟩
  rcases eq_or_ne K 2 with rfl | hK2
  · refine ⟨1 / 2, 2, by norm_num, by norm_num, by norm_num, fun _ => ⟨rfl, rfl⟩, fun R R' =>
      ⟨(hw R R').1, (hw R R').2, ?_, fun v hv => ?_⟩⟩
    · rw [D_two]; norm_num [abs_of_neg]
    · rw [D_two, abs_le]
      rcases max_cases (v / 2 - 1) 0 with h | h <;> rcases max_cases (v / 4 - 1) 0 with h' | h' <;>
        rcases max_cases (3 * v / 4 - 1) 0 with h'' | h'' <;> constructor <;> linarith [h.1, h'.1, h''.1]
  · obtain ⟨⟨G₀⟩, ⟨R₀⟩⟩ := rules_exist K hK
    have hK0 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
    obtain ⟨u, hu, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (K : ℝ) ^ 2)).exists_isMaxOn
      (Set.nonempty_Icc.2 hK0.le) (D_cont G₀.w R₀.w).abs.continuousOn
    have hall : ∀ v, 0 < v → |D G₀.w R₀.w v| ≤ |D G₀.w R₀.w u| := fun v hv => by
      rcases le_total v ((K : ℝ) ^ 2) with h | h
      · exact hmax ⟨hv.le, h⟩
      · rw [D_large hK _ _ h, abs_zero]; exact abs_nonneg _
    obtain ⟨v, hv, hne⟩ := D_ne hK G₀ R₀
    have hc : 0 < |D G₀.w R₀.w u| := (abs_pos.2 hne).trans_le (hall v hv)
    have hu0 : u ≠ 0 := fun h => by
      rw [h] at hc; simp [D] at hc
    refine ⟨|D G₀.w R₀.w u|, u, hc, lt_of_le_of_ne hu.1 hu0.symm, hu.2, fun h => absurd h hK2,
      fun R R' => ⟨(hw R R').1, (hw R R').2, ?_⟩⟩
    have hp : ∀ v, D R.w R'.w v = D G₀.w R₀.w v := by
      obtain ⟨σ, hσ⟩ := gauss_unique hK R G₀
      obtain ⟨ρ, hρ⟩ := radau_unique hK R' R₀
      exact D_perm ⟨σ, fun i => (hσ i).2⟩ ⟨ρ, fun i => (hρ i).2⟩
    refine ⟨by rw [hp], fun v hv => ?_⟩
    rw [hp]; exact hall v hv

/-- Mean first response `aA + κ Σᵢ (wᵢA - θ)₊` of the market with normalized weights `ω`. -/
noncomputable def mean1 {K : ℕ} (a κ θ W : ℝ) (ω : Fin K → ℝ) (A : ℝ) : ℝ :=
  a * A + κ * G θ (univ.val.map fun i => W * ω i) A

/-- The means differ by `κθ |D(WA/θ)|`. -/
lemma mean_gap {K : ℕ} (a : ℝ) {κ θ W : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (ω ω' : Fin K → ℝ) (A : ℝ) :
    |mean1 a κ θ W ω A - mean1 a κ θ W ω' A| = κ * θ * |D ω ω' (W * A / θ)| := by
  have e : ∀ x : ℝ, max (W * x * A - θ) 0 = θ * max (x * (W * A / θ) - 1) 0 := fun x => by
    rw [mul_max_of_nonneg _ _ hθ.le, mul_zero]; congr 1; field_simp
  have : mean1 a κ θ W ω A - mean1 a κ θ W ω' A = κ * θ * D ω ω' (W * A / θ) := by
    unfold mean1 G D
    simp only [Multiset.map_map, Function.comp_def, e]
    show a * A + κ * ∑ i, _ - (a * A + κ * ∑ i, _) = _
    rw [← mul_sum, ← mul_sum]; ring
  rw [this, abs_mul, abs_of_pos (mul_pos hκ hθ)]
end V77KinkGroups

namespace V77Seq
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

/-! ## Gaussian records: tail and midpoint test -/

lemma half_line {v : ℝ≥0} (hv : v ≠ 0) : gaussianReal 0 v (Set.Ici 0) = 1 / 2 := by
  have h1 : gaussianReal 0 v (Set.Iic 0) = gaussianReal 0 v (Set.Ici 0) := by
    have h : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
      rw [gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← h]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1; ext x; simp
  have h2 : gaussianReal 0 v (Set.Iio 0) = gaussianReal 0 v (Set.Iic 0) := by
    have := nullSingletonClass_gaussianReal (μ := 0) hv
    exact measure_congr Iio_ae_eq_Iic
  have h3 : gaussianReal 0 v (Set.Iio 0) + gaussianReal 0 v (Set.Ici 0) = 1 := by
    rw [← Set.compl_Iio, measure_add_measure_compl measurableSet_Iio, measure_univ]
  rw [h2, h1, ← two_mul] at h3
  rw [one_div]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h3)

/-- `P(N(0,v) ≥ t) ≤ ½ e^{-t²/(2v)}`, `t ≥ 0`. -/
lemma tail {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real (Set.Ici t) ≤ 1 / 2 * Real.exp (-t ^ 2 / (2 * v)) := by
  have hv0 : (0 : ℝ) < v := by positivity
  have h1 : gaussianReal 0 v (Set.Ici t) = gaussianReal (-t) v (Set.Ici 0) := by
    have := gaussianReal_map_add_const (μ := -t) (v := v) t
    rw [neg_add_cancel] at this
    rw [← this, Measure.map_apply (by fun_prop) measurableSet_Ici]
    congr 1; ext x; simp
  have h2 : gaussianReal (-t) v (Set.Ici 0) ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * v))) * gaussianReal 0 v (Set.Ici 0) := by
    rw [gaussianReal_apply _ hv, gaussianReal_apply _ hv, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono (by fun_prop) fun x hx => ?_
    unfold gaussianPDF
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold gaussianPDFReal
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ x * t := mul_nonneg hx ht
    nlinarith
  rw [Measure.real, h1]
  refine (ENNReal.toReal_mono (by rw [half_line hv]; finiteness) h2).trans ?_
  rw [half_line hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  simp [mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma sum_law {ι : Type*} [DecidableEq ι] {v : ℝ≥0} {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hm : ∀ i, Measurable (ε i)) (hlaw : ∀ i, P.map (ε i) = gaussianReal 0 v) (s : Finset ι) :
    P.map (fun ω => ∑ i ∈ s, ε i ω) = gaussianReal 0 (s.card * v) := by
  induction s using Finset.induction_on with
  | empty => simp [Measure.map_const]
  | insert a s ha ih =>
    have hi : IndepFun (fun ω => ∑ i ∈ s, ε i ω) (ε a) P := by
      have := hind.indepFun_finset_sum_of_notMem hm ha
      convert this using 1; ext ω; simp
    have := gaussianReal_add_gaussianReal_of_indepFun hi
      ⟨(Finset.measurable_sum s fun i _ => hm i).aemeasurable, ih⟩ ⟨(hm a).aemeasurable, hlaw a⟩
    have e : (fun ω => ∑ i ∈ insert a s, ε i ω) = (fun ω => ∑ i ∈ s, ε i ω) + ε a := by
      ext ω; rw [sum_insert ha, Pi.add_apply, add_comm]
    rw [e, this, card_insert_of_notMem ha]
    congr 1
    · simp
    · push_cast; ring

/-- One-sided bound for a sum of `N` independent `N(0,σ²)`. -/
lemma sum_tail {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ) {ε : Fin N → Ω → ℝ} (hind : iIndepFun ε P)
    (hm : ∀ i, Measurable (ε i)) (hlaw : ∀ i, P.map (ε i) = gaussianReal 0 (σ ^ 2).toNNReal)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | N * t ≤ ∑ i, ε i ω} ≤ 1 / 2 * Real.exp (-(N * t ^ 2) / (2 * σ ^ 2)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hv : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hv0 : (σ ^ 2).toNNReal ≠ 0 := by
    intro h
    have h0 : (0 : ℝ) < σ ^ 2 := by positivity
    rw [← hv, h] at h0; simp at h0
  have h := sum_law hind hm hlaw univ
  have hset : P.real {ω | N * t ≤ ∑ i, ε i ω} =
      (P.map fun ω => ∑ i, ε i ω).real (Set.Ici (N * t)) := by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]; rfl
  rw [hset, h]
  refine (tail (mul_ne_zero (by simp; omega) hv0) (by positivity)).trans (le_of_eq ?_)
  congr 2
  rw [card_univ, Fintype.card_fin]; push_cast [hv]
  field_simp

/-- **The midpoint test.**  `y_n = μ_j + ε_n`; compare the sample mean with the midpoint.  Both error
probabilities (ties counted as errors) are at most `β` once `N ≥ 8σ² log(1/(2β))/(μ₂-μ₁)²`. -/
theorem midpoint {N : ℕ} (hN : 0 < N) {σ β μ₁ μ₂ : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hne : μ₁ ≠ μ₂)
    {ε : Fin N → Ω → ℝ} (hind : iIndepFun ε P) (hm : ∀ i, Measurable (ε i))
    (hlaw : ∀ i, P.map (ε i) = gaussianReal 0 (σ ^ 2).toNNReal)
    (hlarge : 8 * σ ^ 2 * Real.log (1 / (2 * β)) / (μ₁ - μ₂) ^ 2 ≤ N) :
    P.real {ω | 0 ≤ ((∑ n, (μ₁ + ε n ω)) / N - (μ₁ + μ₂) / 2) * (μ₂ - μ₁)} ≤ β ∧
    P.real {ω | ((∑ n, (μ₂ + ε n ω)) / N - (μ₁ + μ₂) / 2) * (μ₂ - μ₁) ≤ 0} ≤ β := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set g := |μ₁ - μ₂|
  have hg : 0 < g := abs_pos.2 (sub_ne_zero.2 hne)
  have hg2 : g ^ 2 = (μ₁ - μ₂) ^ 2 := sq_abs _
  have hb : 1 / 2 * Real.exp (-(N * (g / 2) ^ 2) / (2 * σ ^ 2)) ≤ β := by
    rw [← hg2, div_le_iff₀ (by positivity)] at hlarge
    have h1 : Real.log (1 / (2 * β)) ≤ N * (g / 2) ^ 2 / (2 * σ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h2 : Real.exp (-(N * (g / 2) ^ 2) / (2 * σ ^ 2)) ≤ 2 * β := by
      rw [neg_div, Real.exp_neg]
      rw [Real.log_le_iff_le_exp (by positivity), one_div] at h1
      exact inv_le_of_inv_le₀ (by positivity) h1
    linarith
  have hnind : iIndepFun (fun i ω => -ε i ω) P := hind.comp (fun _ x => -x) fun _ => measurable_neg
  have hnlaw : ∀ i, P.map (fun ω => -ε i ω) = gaussianReal 0 (σ ^ 2).toNNReal := fun i => by
    have : (fun ω => -ε i ω) = (fun x => -x) ∘ ε i := rfl
    rw [this, ← Measure.map_map measurable_neg (hm i), hlaw, gaussianReal_map_neg, neg_zero]
  have up := (sum_tail hN hσ hind hm hlaw (half_pos hg).le).trans hb
  have dn := (sum_tail hN hσ hnind (fun i => (hm i).neg) hnlaw (half_pos hg).le).trans hb
  simp only [sum_neg_distrib] at dn
  have e : ∀ μ ω, (∑ n, (μ + ε n ω)) / N = μ + (∑ n, ε n ω) / N := fun μ ω => by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, add_div,
      mul_div_cancel_left₀ _ hN0.ne']
  simp only [e]
  rcases lt_or_gt_of_ne hne with h | h
  · have hgv : g = μ₂ - μ₁ := by simp only [g]; rw [abs_of_neg (by linarith)]; ring
    constructor
    · refine (measureReal_mono fun ω hω => ?_).trans up
      have h1 : 0 ≤ μ₁ + (∑ n, ε n ω) / N - (μ₁ + μ₂) / 2 :=
        nonneg_of_mul_nonneg_left hω (by linarith)
      show N * (g / 2) ≤ _
      rw [← le_div_iff₀' hN0]; linarith
    · refine (measureReal_mono fun ω hω => ?_).trans dn
      have h1 : μ₂ + (∑ n, ε n ω) / N - (μ₁ + μ₂) / 2 ≤ 0 :=
        nonpos_of_mul_nonpos_left hω (by linarith)
      show N * (g / 2) ≤ _
      rw [← le_div_iff₀' hN0, neg_div]; linarith
  · have hgv : g = μ₁ - μ₂ := abs_of_pos (by linarith)
    constructor
    · refine (measureReal_mono fun ω hω => ?_).trans dn
      have h0 : 0 ≤ (μ₁ + (∑ n, ε n ω) / N - (μ₁ + μ₂) / 2) * (μ₂ - μ₁) := hω
      have h1 : μ₁ + (∑ n, ε n ω) / N - (μ₁ + μ₂) / 2 ≤ 0 := by
        by_contra hc
        have := mul_neg_of_pos_of_neg (not_le.1 hc) (by linarith : μ₂ - μ₁ < 0)
        linarith
      show N * (g / 2) ≤ _
      rw [← le_div_iff₀' hN0, neg_div]; linarith
    · refine (measureReal_mono fun ω hω => ?_).trans up
      have h0 : (μ₂ + (∑ n, ε n ω) / N - (μ₁ + μ₂) / 2) * (μ₂ - μ₁) ≤ 0 := hω
      have h1 : 0 ≤ μ₂ + (∑ n, ε n ω) / N - (μ₁ + μ₂) / 2 := by
        by_contra hc
        have := mul_pos_of_neg_of_neg (not_le.1 hc) (by linarith : μ₂ - μ₁ < 0)
        linarith
      show N * (g / 2) ≤ _
      rw [← le_div_iff₀' hN0]; linarith

/-! ## Sequential experiments -/

/-- History before record `n`: a seed (private randomization) and the first `n` records. -/
def Hist (U : Type) : ℕ → Type
  | 0 => U
  | n + 1 => Hist U n × ℝ

instance instHist (U : Type) [inst : MeasurableSpace U] : ∀ n, MeasurableSpace (Hist U n)
  | 0 => inst
  | n + 1 => @Prod.instMeasurableSpace _ _ (instHist U n) _

variable {U : Type} [MeasurableSpace U]

/-- Law of the history when record `n` is `m n h + N(0,v)`, with `h` the history before it. -/
noncomputable def law (ρ : Measure U) (v : ℝ≥0) (m : ∀ n, Hist U n → ℝ) : ∀ n, Measure (Hist U n)
  | 0 => ρ
  | n + 1 => ((law ρ v m n).prod (gaussianReal 0 v)).map fun p => (p.1, m n p.1 + p.2)

/-- Log-likelihood ratio of `m` against `m'`. -/
noncomputable def llrS (v : ℝ≥0) (m m' : ∀ n, Hist U n → ℝ) : ∀ n, Hist U n → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun p => llrS v m m' n p.1 +
      (m n p.1 - m' n p.1) * (2 * p.2 - m n p.1 - m' n p.1) / (2 * v)

variable {ρ : Measure U} [IsProbabilityMeasure ρ] {v : ℝ≥0} {m m' : ∀ n, Hist U n → ℝ}

lemma meas_step (hm : ∀ n, Measurable (m n)) (n : ℕ) :
    Measurable fun p : Hist U n × ℝ => (p.1, m n p.1 + p.2) :=
  measurable_fst.prodMk (((hm n).comp measurable_fst).add measurable_snd)

lemma law_prob (hm : ∀ n, Measurable (m n)) : ∀ n, IsProbabilityMeasure (law ρ v m n)
  | 0 => ‹_›
  | n + 1 => by
    have := law_prob hm n
    exact (Measure.isProbabilityMeasure_map_iff (meas_step hm n).aemeasurable).2 inferInstance

lemma llr_meas (hm : ∀ n, Measurable (m n)) (hm' : ∀ n, Measurable (m' n)) :
    ∀ n, Measurable (llrS v m m' n)
  | 0 => measurable_const
  | n + 1 => by
    have hf : Measurable (Prod.fst : Hist U n × ℝ → Hist U n) := measurable_fst
    have hs : Measurable (Prod.snd : Hist U n × ℝ → ℝ) := measurable_snd
    have h := (llr_meas hm hm' n).comp hf
    have h1 := (hm n).comp hf
    have h2 := (hm' n).comp hf
    exact h.add (((h1.sub h2).mul (((hs.const_mul 2).sub h1).sub h2)).div_const _)

lemma shift_int {X : Type*} [MeasurableSpace X] {g : X × ℝ → ℝ≥0∞} (hg : Measurable g) (a : ℝ)
    (h : X) : ∫⁻ y, g (h, y) ∂(gaussianReal a v) = ∫⁻ e, g (h, a + e) ∂(gaussianReal 0 v) := by
  have e := gaussianReal_map_const_add (μ := 0) (v := v) a
  rw [zero_add] at e
  have hg2 : Measurable fun y => g (h, y) := hg.comp measurable_prodMk_left
  rw [← e, lintegral_map hg2 (by fun_prop)]

lemma lintegral_law (hm : ∀ n, Measurable (m n)) (n : ℕ) {g : Hist U n × ℝ → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ p, g p ∂(law ρ v m (n + 1)) =
      ∫⁻ h, ∫⁻ y, g (h, y) ∂(gaussianReal (m n h) v) ∂(law ρ v m n) := by
  have := law_prob (ρ := ρ) (v := v) hm n
  show ∫⁻ p, g p ∂(((law ρ v m n).prod (gaussianReal 0 v)).map _) = _
  have hg2 : Measurable fun p : Hist U n × ℝ => g (p.1, m n p.1 + p.2) := hg.comp (meas_step hm n)
  rw [lintegral_map hg (meas_step hm n), lintegral_prod _ hg2.aemeasurable]
  exact lintegral_congr fun h => (shift_int hg (m n h) h).symm

/-- One Gaussian against another. -/
lemma gauss_density (hv : v ≠ 0) (a b : ℝ) : gaussianReal a v = (gaussianReal b v).withDensity
    fun y => ENNReal.ofReal (Real.exp ((a - b) * (2 * y - a - b) / (2 * v))) := by
  have hv0 : (0 : ℝ) < v := by positivity
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1; funext y
  rw [Pi.mul_apply]; unfold gaussianPDF gaussianPDFReal
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc (√(2 * Real.pi * v))⁻¹, ← Real.exp_add]
  congr 3; field_simp; ring

/-- `law m` has density `exp (llr)` with respect to `law m'`. -/
lemma change (hv : v ≠ 0) (hm : ∀ n, Measurable (m n)) (hm' : ∀ n, Measurable (m' n)) :
    ∀ n, ∀ g : Hist U n → ℝ≥0∞, Measurable g → ∫⁻ h, g h ∂(law ρ v m n) =
      ∫⁻ h, ENNReal.ofReal (Real.exp (llrS v m m' n h)) * g h ∂(law ρ v m' n) := by
  intro n
  induction n with
  | zero => intro g _; simp [llrS, law]
  | succ n ih =>
    intro g hg
    have hL := llr_meas (v := v) hm hm' n
    have hL1 := llr_meas (v := v) hm hm' (n + 1)
    have e1 : ∀ h, ∫⁻ y, g (h, y) ∂(gaussianReal (m n h) v) = ∫⁻ y, ENNReal.ofReal
        (Real.exp ((m n h - m' n h) * (2 * y - m n h - m' n h) / (2 * v))) * g (h, y)
          ∂(gaussianReal (m' n h) v) := fun h => by
      conv_lhs => rw [gauss_density hv (m n h) (m' n h)]
      have hg2 : Measurable fun y => g (h, y) := hg.comp measurable_prodMk_left
      rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg2]
      rfl
    have hD : Measurable fun p : Hist U n × ℝ => ENNReal.ofReal
        (Real.exp ((m n p.1 - m' n p.1) * (2 * p.2 - m n p.1 - m' n p.1) / (2 * v))) := by
      have hf : Measurable (Prod.fst : Hist U n × ℝ → Hist U n) := measurable_fst
      have h1 := (hm n).comp hf
      have h2 := (hm' n).comp hf
      exact (((h1.sub h2).mul ((((measurable_snd (α := Hist U n)).const_mul 2).sub h1).sub h2)).div_const _).exp.ennreal_ofReal
    have hI : Measurable fun h => ∫⁻ y, g (h, y) ∂(gaussianReal (m n h) v) := by
      have : Measurable fun h => ∫⁻ e, g (h, m n h + e) ∂(gaussianReal 0 v) :=
        (hg.comp (meas_step hm n)).lintegral_prod_right'
      convert this using 2 with h
      exact shift_int hg (m n h) h
    have hG : Measurable fun p : Hist U n × ℝ =>
        ENNReal.ofReal (Real.exp (llrS v m m' (n + 1) p)) * g p := hL1.exp.ennreal_ofReal.mul hg
    refine (lintegral_law hm n hg).trans (((ih _ hI).trans ?_).trans
      (lintegral_law hm' n hG).symm)
    refine lintegral_congr fun h => ?_
    have hG2 : Measurable fun y => ENNReal.ofReal (Real.exp ((m n h - m' n h) *
        (2 * y - m n h - m' n h) / (2 * v))) * g (h, y) := by
      have hg' : Measurable fun p : Hist U n × ℝ => g p := hg
      have a2 : Measurable fun y : ℝ => g (h, y) := hg'.comp measurable_prodMk_left
      refine Measurable.mul ?_ a2
      fun_prop
    rw [e1, ← lintegral_const_mul _ hG2]
    refine lintegral_congr fun y => ?_
    show _ = ENNReal.ofReal (Real.exp (llrS v m m' n h + _)) * _
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]

/-- Gaussian affinity. -/
lemma gauss_aff (hv : v ≠ 0) (a b : ℝ) : ∫⁻ y, ENNReal.ofReal
    (Real.exp ((a - b) * (2 * y - a - b) / (2 * v) / 2)) ∂(gaussianReal b v) =
      ENNReal.ofReal (Real.exp (-(a - b) ^ 2 / (8 * v))) := by
  have hv0 : (0 : ℝ) < v := by positivity
  set t := (a - b) / (2 * v)
  have e : ∀ y, Real.exp ((a - b) * (2 * y - a - b) / (2 * v) / 2) =
      Real.exp (-(a - b) * (a + b) / (4 * v)) * Real.exp (t * y) := fun y => by
    rw [← Real.exp_add]; congr 1; simp only [t]; field_simp; ring
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_mul_gaussianReal t).const_mul _)
    (Filter.Eventually.of_forall fun y => by positivity), integral_const_mul]
  have := congrFun (mgf_fun_id_gaussianReal (μ := b) (v := v)) t
  unfold mgf at this
  rw [this, ← Real.exp_add]
  congr 2; simp only [t]; field_simp; ring

/-- **Affinity of two adaptive experiments** whose conditional means differ by at most `g`. -/
lemma affinity (hv : v ≠ 0) (hm : ∀ n, Measurable (m n)) (hm' : ∀ n, Measurable (m' n)) {g : ℝ}
    (hg : ∀ n h, |m n h - m' n h| ≤ g) : ∀ n : ℕ,
    ENNReal.ofReal (Real.exp (-(n * g ^ 2) / (8 * v))) ≤
      ∫⁻ h, ENNReal.ofReal (Real.exp (llrS v m m' n h / 2)) ∂(law ρ v m' n) := by
  intro n
  induction n with
  | zero =>
    show _ ≤ ∫⁻ h : U, ENNReal.ofReal (Real.exp (0 / 2)) ∂ρ
    simp
  | succ n ih =>
    have hv0 : (0 : ℝ) < v := by positivity
    have hL := llr_meas (v := v) hm hm' n
    have hG : Measurable fun p : Hist U n × ℝ =>
        ENNReal.ofReal (Real.exp (llrS v m m' (n + 1) p / 2)) :=
      ((llr_meas hm hm' (n + 1)).div_const 2).exp.ennreal_ofReal
    refine le_trans ?_ (lintegral_law hm' n hG).symm.le
    have e : ∀ h, ∫⁻ y, ENNReal.ofReal (Real.exp (llrS v m m' (n + 1) (h, y) / 2))
        ∂(gaussianReal (m' n h) v) = ENNReal.ofReal (Real.exp (llrS v m m' n h / 2)) *
          ENNReal.ofReal (Real.exp (-(m n h - m' n h) ^ 2 / (8 * v))) := fun h => by
      rw [← gauss_aff hv, ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← add_div]; rfl
    have h1 : ∀ h, ENNReal.ofReal (Real.exp (llrS v m m' n h / 2)) *
        ENNReal.ofReal (Real.exp (-g ^ 2 / (8 * v))) ≤
        ∫⁻ y, ENNReal.ofReal (Real.exp (llrS v m m' (n + 1) (h, y) / 2)) ∂(gaussianReal (m' n h) v) :=
      fun h => by
        rw [e]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
        refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg n h) 2
    refine le_trans ?_ (lintegral_mono h1)
    rw [lintegral_mul_const _ (hL.div_const 2).exp.ennreal_ofReal]
    refine le_trans (le_of_eq ?_) (mul_le_mul_left ih _)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2; push_cast; ring

/-- **Le Cam's bound**: if the affinity is at least `a`, the total error `s` of any test satisfies
`a² ≤ s (2 - s)`. -/
lemma le_cam (hv : v ≠ 0) (hm : ∀ n, Measurable (m n)) (hm' : ∀ n, Measurable (m' n)) (n : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (haff : ENNReal.ofReal a ≤
      ∫⁻ h, ENNReal.ofReal (Real.exp (llrS v m m' n h / 2)) ∂(law ρ v m' n))
    {E : Set (Hist U n)} (hE : MeasurableSet E) :
    a ^ 2 ≤ ((law ρ v m n).real E + (law ρ v m' n).real Eᶜ) *
      (2 - ((law ρ v m n).real E + (law ρ v m' n).real Eᶜ)) := by
  have i1 := law_prob (ρ := ρ) (v := v) hm n
  have i2 := law_prob (ρ := ρ) (v := v) hm' n
  have hL := llr_meas (v := v) hm hm' n
  -- Cauchy--Schwarz on a set
  have cs : ∀ S : Set (Hist U n), MeasurableSet S →
      ∫⁻ h in S, ENNReal.ofReal (Real.exp (llrS v m m' n h / 2)) ∂(law ρ v m' n) ≤
        ENNReal.ofReal (√((law ρ v m n).real S * (law ρ v m' n).real S)) := fun S hS => by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ((law ρ v m' n).restrict S)
      Real.HolderConjugate.two_two (hL.div_const 2).exp.ennreal_ofReal.aemeasurable
      (g := fun _ => 1) aemeasurable_const
    have e : ∀ h, ENNReal.ofReal (Real.exp (llrS v m m' n h / 2)) ^ (2 : ℝ) =
        ENNReal.ofReal (Real.exp (llrS v m m' n h)) := fun h => by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) two_pos.le, ← Real.exp_mul]
      congr 2; ring
    have hPS : ∫⁻ h in S, ENNReal.ofReal (Real.exp (llrS v m m' n h)) ∂(law ρ v m' n) =
        (law ρ v m n) S := by
      have := change (ρ := ρ) hv hm hm' n (S.indicator 1) (measurable_one.indicator hS)
      rw [lintegral_indicator_one hS] at this
      rw [this, ← lintegral_indicator hS]
      refine lintegral_congr fun h => ?_
      by_cases hh : h ∈ S <;> simp [hh]
    simp only [Pi.mul_apply, mul_one, e, ENNReal.one_rpow, lintegral_const, one_mul,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hPS] at h
    refine h.trans (le_of_eq ?_)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]
  have h := haff
  rw [← lintegral_add_compl _ hE] at h
  have h2 := h.trans (add_le_add (cs E hE) (cs Eᶜ hE.compl))
  rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have c1 : (law ρ v m n).real Eᶜ = 1 - (law ρ v m n).real E := by rw [probReal_compl_eq_one_sub hE]
  have c2 : (law ρ v m' n).real Eᶜ = 1 - (law ρ v m' n).real E := by rw [probReal_compl_eq_one_sub hE]
  have b1 : 0 ≤ (law ρ v m n).real Eᶜ := measureReal_nonneg
  have b2 : 0 ≤ (law ρ v m' n).real Eᶜ := measureReal_nonneg
  have b3 : 0 ≤ (law ρ v m n).real E := measureReal_nonneg
  have b4 : 0 ≤ (law ρ v m' n).real E := measureReal_nonneg
  rw [c1] at h2 b1
  rw [c2] at h2 b2 ⊢
  generalize (law ρ v m n).real E = p at *
  generalize (law ρ v m' n).real E = q at *
  -- `(√(pq) + √((1-p)(1-q)))² ≤ (p + 1 - q)(q + 1 - p)`
  have s1 := Real.sq_sqrt (mul_nonneg b3 b4)
  have s2 := Real.sq_sqrt (mul_nonneg b1 b2)
  rw [Real.sqrt_mul b3] at h2 s1
  rw [Real.sqrt_mul b1] at h2 s2
  have x1 := Real.sq_sqrt b3
  have x2 := Real.sq_sqrt b4
  have x3 := Real.sq_sqrt b1
  have x4 := Real.sq_sqrt b2
  calc a ^ 2 ≤ (√p * √q + √(1 - p) * √(1 - q)) ^ 2 := pow_le_pow_left₀ ha h2 2
    _ ≤ (√p ^ 2 + √(1 - q) ^ 2) * (√q ^ 2 + √(1 - p) ^ 2) := by
      nlinarith [sq_nonneg (√p * √(1 - p) - √q * √(1 - q))]
    _ = _ := by rw [x1, x2, x3, x4]; ring

/-- **No adaptive design can beat `4σ² log(1/(4β))/g²`** when conditional means differ by at most
`g` and both errors are at most `β`. -/
theorem adaptive_lower (hm : ∀ n, Measurable (m n)) (hm' : ∀ n, Measurable (m' n)) {g σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hg0 : 0 < g) (hg : ∀ n h, |m n h - m' n h| ≤ g) (N : ℕ)
    {E : Set (Hist U N)} (hE : MeasurableSet E)
    (h1 : (law ρ (σ ^ 2).toNNReal m N).real E ≤ β)
    (h2 : (law ρ (σ ^ 2).toNNReal m' N).real Eᶜ ≤ β) :
    4 * σ ^ 2 * Real.log (1 / (4 * β)) / g ^ 2 ≤ N := by
  have hvv : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hv : (σ ^ 2).toNNReal ≠ 0 := by
    intro h
    have h0 : (0 : ℝ) < σ ^ 2 := by positivity
    rw [← hvv, h] at h0; simp at h0
  have h := le_cam (ρ := ρ) hv hm hm' N (Real.exp_nonneg _) (affinity hv hm hm' hg N) hE
  rw [hvv] at h
  set s := (law ρ (σ ^ 2).toNNReal m N).real E + (law ρ (σ ^ 2).toNNReal m' N).real Eᶜ
  have hs : s ≤ 2 * β := by linarith
  have h3 : Real.exp (-(N * g ^ 2) / (8 * σ ^ 2)) ^ 2 ≤ 4 * β := by nlinarith [sq_nonneg s]
  rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (by positivity)] at h3
  rw [div_le_iff₀ (by positivity), one_div, Real.log_inv]
  have e : ((2 : ℕ) : ℝ) * (-(N * g ^ 2) / (8 * σ ^ 2)) = -(N * g ^ 2) / (4 * σ ^ 2) := by
    push_cast; field_simp; ring
  rw [e, div_le_iff₀ (by positivity)] at h3
  linarith

end V77Seq

namespace V77KinkGroups
open Finset BigOperators MeasureTheory ProbabilityTheory V77Quad V77KinkReveals V77KinkCurve V77BaseOrder V77Seq
open scoped NNReal

/-! ## (ii) -/

lemma mean1_cont {K : ℕ} (a κ θ W : ℝ) (ω : Fin K → ℝ) : Continuous (mean1 a κ θ W ω) := by
  unfold mean1 G
  simp only [Multiset.map_map, Function.comp_def]
  show Continuous fun A => a * A + κ * ∑ i, max (W * ω i * A - θ) 0
  fun_prop

/-- **cor:kink_groups (ii).** -/
theorem groups_hard_pair (K : ℕ) (hK : 2 ≤ K) : ∃ c u : ℝ, 0 < c ∧ 0 < u ∧ u ≤ (K : ℝ) ^ 2 ∧
    (K = 2 → c = 1 / 2 ∧ u = 2) ∧ (Nonempty (Gauss K) ∧ Nonempty (Radau K)) ∧
    ∀ (R : Gauss K) (R' : Radau K) (a κ θ W σ β : ℝ), 0 < κ → 0 < θ → 0 < W → 0 < σ → 0 < β →
      -- the weights
      (∃ i, W * R'.w i = W / (K : ℝ) ^ 2) ∧ (∀ i, W / (K : ℝ) ^ 2 < W * R.w i) ∧
      -- the gap at `A = uθ/W` is `κθc`, the largest at any `A`
      |mean1 a κ θ W R.w (u * θ / W) - mean1 a κ θ W R'.w (u * θ / W)| = κ * θ * c ∧
      (∀ A, 0 < A → |mean1 a κ θ W R.w A - mean1 a κ θ W R'.w A| ≤ κ * θ * c) ∧
      -- the midpoint test on `N` first responses at this `A`
      (∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (N : ℕ)
        (ε : Fin N → Ω → ℝ), 0 < N → iIndepFun ε P → (∀ i, Measurable (ε i)) →
        (∀ i, P.map (ε i) = gaussianReal 0 (σ ^ 2).toNNReal) →
        8 * σ ^ 2 * Real.log (1 / (2 * β)) / (κ * θ * c) ^ 2 ≤ N →
        let μ₁ := mean1 a κ θ W R.w (u * θ / W)
        let μ₂ := mean1 a κ θ W R'.w (u * θ / W)
        P.real {ω | 0 ≤ ((∑ n, (μ₁ + ε n ω)) / N - (μ₁ + μ₂) / 2) * (μ₂ - μ₁)} ≤ β ∧
        P.real {ω | ((∑ n, (μ₂ + ε n ω)) / N - (μ₁ + μ₂) / 2) * (μ₂ - μ₁) ≤ 0} ≤ β) ∧
      -- no test on `N` first responses, at adaptively chosen (randomized) positive pulses
      (∀ (U : Type) (_ : MeasurableSpace U) (ρ : Measure U) (_ : IsProbabilityMeasure ρ)
        (A : ∀ n, Hist U n → ℝ), (∀ n, Measurable (A n)) → (∀ n h, 0 < A n h) →
        ∀ (N : ℕ) (E : Set (Hist U N)), MeasurableSet E →
        (law ρ (σ ^ 2).toNNReal (fun n h => mean1 a κ θ W R.w (A n h)) N).real E ≤ β →
        (law ρ (σ ^ 2).toNNReal (fun n h => mean1 a κ θ W R'.w (A n h)) N).real Eᶜ ≤ β →
        4 * σ ^ 2 * Real.log (1 / (4 * β)) / (κ * θ * c) ^ 2 ≤ N ∧
        2 * σ ^ 2 * Real.log (1 / (4 * β)) / (κ * θ * c) ^ 2 ≤ N) := by
  obtain ⟨c, u, hc, hu, huK, h2, hall⟩ := hard_pair K hK
  refine ⟨c, u, hc, hu, huK, h2, rules_exist K hK, ?_⟩
  intro R R' a κ θ W σ β hκ hθ hW hσ hβ
  obtain ⟨⟨i, hi⟩, hG, hcu, hmax⟩ := hall R R'
  have hκθ : 0 < κ * θ := mul_pos hκ hθ
  have hgap : |mean1 a κ θ W R.w (u * θ / W) - mean1 a κ θ W R'.w (u * θ / W)| = κ * θ * c := by
    rw [mean_gap a hκ hθ]
    have : W * (u * θ / W) / θ = u := by field_simp
    rw [this, hcu]
  have hle : ∀ A, 0 < A → |mean1 a κ θ W R.w A - mean1 a κ θ W R'.w A| ≤ κ * θ * c := fun A hA => by
    rw [mean_gap a hκ hθ]
    exact mul_le_mul_of_nonneg_left (hmax _ (by positivity)) hκθ.le
  refine ⟨⟨i, by rw [hi]; ring⟩, fun j => ?_, hgap, hle, ?_, ?_⟩
  · have := mul_lt_mul_of_pos_left (hG j) hW
    rwa [mul_one_div] at this
  · intro Ω _ P _ N ε hN hind hm hlaw hlarge
    refine midpoint hN hσ hβ ?_ hind hm hlaw ?_
    · intro h; rw [h, sub_self, abs_zero] at hgap
      exact (mul_pos hκθ hc).ne hgap
    · rw [← sq_abs (mean1 a κ θ W R.w (u * θ / W) - _), hgap]; exact hlarge
  · intro U _ ρ _ A hA hpos N E hE h1 h3
    have key := adaptive_lower (ρ := ρ) (fun n => (mean1_cont a κ θ W R.w).measurable.comp (hA n))
      (fun n => (mean1_cont a κ θ W R'.w).measurable.comp (hA n)) hσ hβ (mul_pos hκθ hc)
      (fun n h => hle _ (hpos n h)) N hE h1 h3
    refine ⟨key, ?_⟩
    rcases le_total 0 (Real.log (1 / (4 * β))) with hl | hl
    · refine le_trans ?_ key
      gcongr; norm_num
    · refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)) (Nat.cast_nonneg N)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hl

/-! ## Signed sums of Gaussian noise -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma signed_tail {ι : Type*} [DecidableEq ι] {σ : ℝ} (hσ : 0 < σ) {ε : ι → Ω → ℝ}
    (hind : iIndepFun ε P) (hm : ∀ i, Measurable (ε i))
    (hlaw : ∀ i, P.map (ε i) = gaussianReal 0 (σ ^ 2).toNNReal) (sg : ι → Bool) (s : Finset ι)
    (hs : 0 < s.card) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ i ∈ s, (if sg i then 1 else -1) * ε i ω|} ≤
      Real.exp (-t ^ 2 / (2 * (s.card * σ ^ 2))) := by
  set v : ℝ≥0 := (σ ^ 2).toNNReal
  have hv : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hv0 : v ≠ 0 := by
    intro h
    have h0 : (0 : ℝ) < σ ^ 2 := by positivity
    rw [← hv, h] at h0; simp at h0
  have one : ∀ sg : ι → Bool, P.real {ω | t ≤ ∑ i ∈ s, (if sg i then 1 else -1) * ε i ω} ≤
      1 / 2 * Real.exp (-t ^ 2 / (2 * (s.card * σ ^ 2))) := fun sg => by
    have h1 : iIndepFun (fun i ω => (if sg i then (1:ℝ) else -1) * ε i ω) P :=
      hind.comp (fun i x => (if sg i then 1 else -1) * x) fun i => by fun_prop
    have h2 : ∀ i, Measurable fun ω => (if sg i then (1:ℝ) else -1) * ε i ω :=
      fun i => (hm i).const_mul _
    have h3 : ∀ i, P.map (fun ω => (if sg i then (1:ℝ) else -1) * ε i ω) = gaussianReal 0 v := by
      intro i
      cases h : sg i
      · have : (fun ω => (if false = true then (1:ℝ) else -1) * ε i ω) = (fun x => -x) ∘ ε i := by
          funext ω; simp
        rw [this, ← Measure.map_map measurable_neg (hm i), hlaw, gaussianReal_map_neg, neg_zero]
      · simpa using hlaw i
    have hl := sum_law h1 h2 h3 s
    have hset : P.real {ω | t ≤ ∑ i ∈ s, (if sg i then 1 else -1) * ε i ω} =
        (P.map fun ω => ∑ i ∈ s, (if sg i then (1:ℝ) else -1) * ε i ω).real (Set.Ici t) := by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]; rfl
    rw [hset, hl]
    refine (tail (mul_ne_zero (by simp; exact Finset.card_pos.1 hs |>.ne_empty) hv0) ht).trans
      (le_of_eq ?_)
    push_cast [hv]; rfl
  have b1 := one sg
  have b2 := one fun i => !sg i
  have hsub : {ω | t ≤ |∑ i ∈ s, (if sg i then 1 else -1) * ε i ω|} ⊆
      {ω | t ≤ ∑ i ∈ s, (if sg i then 1 else -1) * ε i ω} ∪
        {ω | t ≤ ∑ i ∈ s, (if (!sg i) = true then 1 else -1) * ε i ω} := by
    intro ω hω
    rcases le_abs.1 (show t ≤ |_| from hω) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      show t ≤ _
      refine h.trans (le_of_eq ?_)
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      cases sg i <;> simp
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add b1 b2
    _ = _ := by ring

/-! ## (iii) bisection for the largest weight -/

/-- One bisection run.  `obs j v` is the round-`j` average at midpoint `v`. -/
noncomputable def bis (W g : ℝ) (obs : ℕ → ℝ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, W)
  | j + 1 =>
    let v := ((bis W g obs j).1 + (bis W g obs j).2) / 2
    if g < obs j v then (v, (bis W g obs j).2) else ((bis W g obs j).1, v)

/-- The deterministic part: if every average is within `g` of `G(θ/v)`, bisection works. -/
lemma bis_inv {θ W g ε wm : ℝ} (hθ : 0 < θ) (hW : 0 < W) (hg : g = ε * θ / (4 * W)) (hε : 0 < ε)
    {s : Multiset ℝ} (hmem : wm ∈ s) (hmax : ∀ w ∈ s, w ≤ wm) (hwm : 0 < wm) (hwW : wm ≤ W)
    {obs : ℕ → ℝ → ℝ} {J : ℕ} (hobs : ∀ j < J, ∀ v, 0 < v → |obs j v - G θ s (θ / v)| ≤ g) :
    ∀ j ≤ J, 0 ≤ (bis W g obs j).1 ∧ (bis W g obs j).2 ≤ W ∧
      (bis W g obs j).2 - (bis W g obs j).1 = W / 2 ^ j ∧ (bis W g obs j).1 ≤ wm ∧
      wm ≤ (bis W g obs j).2 + ε / 2 := by
  intro j
  induction j with
  | zero => intro _; simp [bis]; exact ⟨hwm.le, by linarith⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega)
    have hp : (0 : ℝ) < W / 2 ^ j := by positivity
    set lo := (bis W g obs j).1
    set hi := (bis W g obs j).2
    have hv : 0 < (lo + hi) / 2 := by linarith
    have ho := abs_le.1 (hobs j (by omega) _ hv)
    have hhalf : W / 2 ^ (j + 1) = W / 2 ^ j / 2 := by rw [pow_succ]; field_simp
    have hb : bis W g obs (j + 1) = if g < obs j ((lo + hi) / 2) then ((lo + hi) / 2, hi)
      else (lo, (lo + hi) / 2) := rfl
    set v := (lo + hi) / 2
    rw [hb, hhalf]
    split_ifs with hc
    · have hG : 0 < G θ s (θ / v) := by linarith [ho.2]
      have : v < wm := by
        by_contra hcon
        have := G_eq_zero (θ := θ) (a := v) (A := θ / v) (s := s) (by positivity)
          (fun w hw => (hmax w hw).trans (not_lt.1 hcon)) (by rw [mul_div_cancel₀ _ hv.ne'])
        linarith
      refine ⟨hv.le, h2, ?_, this.le, h5⟩
      simp only [v]; linarith
    · have hG : G θ s (θ / v) ≤ 2 * g := by linarith [ho.1, not_lt.1 hc]
      have hterm : wm * (θ / v) - θ ≤ G θ s (θ / v) := by
        obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hmem
        rw [G_cons]
        linarith [le_max_left (wm * (θ / v) - θ) 0, G_nonneg θ t (θ / v)]
      have hvW : v ≤ W := by simp only [v]; linarith
      have : wm ≤ v + ε / 2 := by
        have h6 : wm * (θ / v) ≤ θ + 2 * g := by linarith
        have h7 : wm * θ ≤ (θ + 2 * g) * v := by
          rw [← mul_div_assoc, div_le_iff₀ hv] at h6; exact h6
        have h8 : 2 * g * v ≤ ε / 2 * θ := by
          have : 2 * g * W = ε / 2 * θ := by rw [hg]; field_simp; ring
          rw [← this]
          exact mul_le_mul_of_nonneg_left hvW (by rw [hg]; positivity)
        have h9 : wm * θ ≤ (v + ε / 2) * θ := by linarith
        exact le_of_mul_le_mul_right h9 hθ
      refine ⟨h1, hvW, ?_, h4, this⟩
      simp only [v]; linarith

/-- **cor:kink_groups (iii), the sampling rate.** -/
theorem halt_rate {a κ θ W σ ε β wm : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ)
    (hε : 0 < ε) (hεW : ε ≤ W) (hβ : 0 < β) (hβ1 : β ≤ 1) {s : Multiset ℝ} (hmem : wm ∈ s)
    (hmax : ∀ w ∈ s, w ≤ wm) (hwm : 0 < wm) (hwW : wm ≤ W) :
    let J : ℕ := ⌈Real.logb 2 (2 * W / ε)⌉₊
    let n₀ : ℕ := ⌈32 * σ ^ 2 * W ^ 2 * Real.log (2 * J / β) / (κ * θ * ε) ^ 2⌉₊
    -- `x₁ = aA + κG(A) + noise` for the `n`-th reset in round `j`, pulse `A = θ/v`
    ∀ e : ℕ → Fin n₀ → Ω → ℝ, (∀ j, iIndepFun (e j) P) → (∀ j n, Measurable (e j n)) →
      (∀ j n, P.map (e j n) = gaussianReal 0 (σ ^ 2).toNNReal) →
    let x₁ : Ω → ℕ → Fin n₀ → ℝ → ℝ := fun ω j n v => a * (θ / v) + κ * G θ s (θ / v) + e j n ω
    let obs : Ω → ℕ → ℝ → ℝ := fun ω j v => (∑ n, (x₁ ω j n v - a * (θ / v)) / κ) / n₀
    let what : Ω → ℝ := fun ω => (bis W (ε * θ / (4 * W)) (obs ω) J).1 + ε / 2
    1 - β ≤ P.real {ω | |what ω - wm| ≤ ε / 2} ∧
    -- total number of records, free of `K` and of the memory rates
    ((J * n₀ : ℕ) : ℝ) ≤ (Real.logb 2 (2 * W / ε) + 1) *
      (32 * σ ^ 2 * W ^ 2 * Real.log (2 * (Real.logb 2 (2 * W / ε) + 1) / β) / (κ * θ * ε) ^ 2 + 1) := by
  intro J n₀ e hind hm hlaw x₁ obs what
  have hW : 0 < W := hε.trans_le hεW
  have hl1 : 1 ≤ Real.logb 2 (2 * W / ε) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one, le_div_iff₀ hε]; linarith
  have hJ1 : 1 ≤ J := Nat.one_le_ceil_iff.2 (by linarith)
  have hJ0 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hJle : (J : ℝ) ≤ Real.logb 2 (2 * W / ε) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hlogpos : 0 < Real.log (2 * J / β) := Real.log_pos (by rw [lt_div_iff₀ hβ]; linarith)
  have hr0 : 0 < 32 * σ ^ 2 * W ^ 2 * Real.log (2 * J / β) / (κ * θ * ε) ^ 2 := by positivity
  have hn1 : 0 < n₀ := Nat.ceil_pos.2 hr0
  have hn0 : (0 : ℝ) < n₀ := by exact_mod_cast hn1
  constructor
  · set g := ε * θ / (4 * W) with hg
    have hgpos : 0 < g := by positivity
    have hobs : ∀ ω j v, obs ω j v - G θ s (θ / v) = (∑ n, e j n ω) / (n₀ * κ) := fun ω j v => by
      have : ∀ n, (x₁ ω j n v - a * (θ / v)) / κ = G θ s (θ / v) + e j n ω / κ := fun n => by
        simp only [x₁]; field_simp; ring
      simp only [obs, this]
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div]
      field_simp; ring
    have hbad : ∀ j, P.real {ω | n₀ * κ * g ≤ |∑ n, e j n ω|} ≤ β / (2 * J) := fun j => by
      have h := signed_tail hσ (hind j) (hm j) (hlaw j) (fun _ => true) univ
        (by simpa using hn1) (t := n₀ * κ * g) (by positivity)
      simp only [if_true, one_mul, card_univ, Fintype.card_fin] at h
      refine h.trans ?_
      have h2 : Real.log (2 * J / β) ≤ n₀ * (κ * g) ^ 2 / (2 * σ ^ 2) := by
        have h3 : 32 * σ ^ 2 * W ^ 2 * Real.log (2 * J / β) / (κ * θ * ε) ^ 2 ≤ n₀ := Nat.le_ceil _
        rw [div_le_iff₀ (by positivity)] at h3
        rw [le_div_iff₀ (by positivity)]
        have h4 : (κ * g) ^ 2 * (16 * W ^ 2) = (κ * θ * ε) ^ 2 := by rw [hg]; field_simp; ring
        have h5 : Real.log (2 * J / β) * (2 * σ ^ 2) * (16 * W ^ 2) ≤
            n₀ * (κ * g) ^ 2 * (16 * W ^ 2) := by rw [mul_assoc (n₀ : ℝ), h4]; linarith
        exact le_of_mul_le_mul_right h5 (by positivity)
      have e1 : -(n₀ * κ * g) ^ 2 / (2 * (n₀ * σ ^ 2)) = -(n₀ * (κ * g) ^ 2 / (2 * σ ^ 2)) := by
        field_simp
      rw [e1]
      calc _ ≤ Real.exp (-Real.log (2 * J / β)) := Real.exp_le_exp.2 (neg_le_neg h2)
        _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    set Good := {ω | |what ω - wm| ≤ ε / 2}
    have hsub : Goodᶜ ⊆ ⋃ j ∈ range J, {ω | n₀ * κ * g ≤ |∑ n, e j n ω|} := by
      intro ω hω
      by_contra hcon
      simp only [Set.mem_iUnion, not_exists, mem_range] at hcon
      refine hω ?_
      have hall : ∀ j < J, ∀ v, 0 < v → |obs ω j v - G θ s (θ / v)| ≤ g := fun j hj v _ => by
        rw [hobs, abs_div, abs_of_pos (by positivity : (0:ℝ) < n₀ * κ), div_le_iff₀ (by positivity)]
        have h9 : |∑ n, e j n ω| < n₀ * κ * g := lt_of_not_ge fun h => hcon j hj h
        linarith
      obtain ⟨_, _, h3, h4, h5⟩ := bis_inv hθ hW hg hε hmem hmax hwm hwW hall J le_rfl
      have h6 : W / 2 ^ J ≤ ε / 2 := by
        have : 2 * W / ε ≤ 2 ^ J := by
          rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
          exact Nat.le_ceil _
        rw [div_le_iff₀ hε] at this
        rw [div_le_iff₀ (by positivity)]; linarith
      show |(bis W g (obs ω) J).1 + ε / 2 - wm| ≤ ε / 2
      rw [abs_le]; constructor <;> linarith
    have hc : P.real Goodᶜ ≤ β := by
      calc _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ j ∈ range J, P.real {ω | n₀ * κ * g ≤ |∑ n, e j n ω|} :=
          measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _j ∈ range J, β / (2 * J) := sum_le_sum fun j _ => hbad j
        _ = β / 2 := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
        _ ≤ β := by linarith
    have h1 : (1 : ℝ) ≤ P.real Good + P.real Goodᶜ := by
      rw [← probReal_univ (μ := P), ← Set.union_compl_self Good]; exact measureReal_union_le _ _
    linarith
  · push_cast
    have hn : (n₀ : ℝ) ≤ 32 * σ ^ 2 * W ^ 2 * Real.log (2 * J / β) / (κ * θ * ε) ^ 2 + 1 :=
      (Nat.ceil_lt_add_one hr0.le).le
    refine mul_le_mul hJle (hn.trans ?_) hn0.le (by linarith)
    have : Real.log (2 * J / β) ≤ Real.log (2 * (Real.logb 2 (2 * W / ε) + 1) / β) :=
      Real.log_le_log (by positivity) (by gcongr)
    gcongr

/-! ## (iv) second responses -/

/-- `θ_j = ½(w_j + w_{j+1})(x₁ + r_c A)` for a group followed by another, `0` for the last. -/
noncomputable def θs (K : ℕ) (w : ℕ → ℝ) (rc A x₁ : ℝ) (j : ℕ) : ℝ :=
  if j + 1 < K then (w j + w (j + 1)) / 2 * (x₁ + rc * A) else 0

/-- Second response at buy rate `θ` and sell rate `m`. -/
noncomputable def x2 (K : ℕ) (a κ A θ m : ℝ) (w r : ℕ → ℝ) (x₁ e : ℝ) : ℝ :=
  a * x₁ + κ * ∑ i ∈ range K, resp (w i * (x₁ + r i * A)) θ m + e

/-- First response when the first buy rate is at least the largest flow: nobody trades. -/
theorem first_silent {K : ℕ} (a κ A θ m : ℝ) (hA : 0 < A) (hm : 0 ≤ m) (w : ℕ → ℝ)
    (hw : ∀ i < K, 0 < w i) (hθ : ∀ i < K, w i * A ≤ θ) (e : ℝ) :
    a * A + κ * ∑ i ∈ range K, resp (w i * A) θ m + e = a * A + e := by
  have : ∑ i ∈ range K, resp (w i * A) θ m = 0 := sum_eq_zero fun i hi => by
    have hi := mem_range.1 hi
    have := mul_pos (hw i hi) hA
    unfold resp
    rw [max_eq_right (by linarith [hθ i hi]), max_eq_right (by linarith), sub_zero]
  rw [this]; ring

section second
variable {K : ℕ} {a κ A σ rc Δ m : ℝ} {w r : ℕ → ℝ}

/-- Pathwise: at `θ_j` exactly groups `0..j` trade, their no-fee flow less `θ_j`. -/
lemma second_path (hA : 0 < A) (hΔ : 0 ≤ Δ) (hm : 0 ≤ m)
    (hw : ∀ i < K, w (i + 1) < w i) (hwK : w K = 0) (hr : ∀ i < K, |r i - rc| ≤ Δ)
    (hs : 0 < (a + rc) * A - σ)
    (hsep : ∀ j < K, 2 * w j * Δ * A ≤ (w j - w (j + 1)) * ((a + rc) * A - σ))
    {e₁ : ℝ} (he : |e₁| ≤ σ) {j : ℕ} (hj : j < K) :
    ∀ i < K, resp (w i * ((a * A + e₁) + r i * A)) (θs K w rc A (a * A + e₁) j) m =
      if i ≤ j then w i * ((a * A + e₁) + r i * A) - θs K w rc A (a * A + e₁) j else 0 := by
  set x₁ := a * A + e₁
  set S := x₁ + rc * A
  have hS : (a + rc) * A - σ ≤ S := by
    have := (abs_le.1 he).1; simp only [S, x₁]; linarith
  have hS0 : 0 < S := hs.trans_le hS
  have anti : ∀ i k, i ≤ k → k ≤ K → w k ≤ w i := fun i k hik => by
    induction k, hik using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k _ ih => intro hk; exact (hw k (by omega)).le.trans (ih (by omega))
  have wpos : ∀ i < K, 0 < w i := fun i hi => by
    have := anti (i + 1) K (by omega) le_rfl; rw [hwK] at this; exact this.trans_lt (hw i hi)
  have hsep' : ∀ j < K, 2 * w j * Δ * A ≤ (w j - w (j + 1)) * S := fun j hj =>
    (hsep j hj).trans (mul_le_mul_of_nonneg_left hS (by linarith [hw j hj]))
  have hrA : ∀ i < K, S - Δ * A ≤ x₁ + r i * A ∧ x₁ + r i * A ≤ S + Δ * A := fun i hi => by
    have h := abs_le.1 (hr i hi)
    constructor <;> simp only [S] <;> nlinarith [h.1, h.2]
  have hSΔ : 0 ≤ S - Δ * A := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    have h := hsep' k (by omega)
    rw [hwK, sub_zero] at h
    have h1 := wpos k (by omega)
    have h2 : w k * (2 * (Δ * A)) ≤ w k * S := by linarith
    have := le_of_mul_le_mul_left h2 h1
    have : 0 ≤ Δ * A := mul_nonneg hΔ hA.le
    linarith
  have hΔA : 0 ≤ Δ * A := mul_nonneg hΔ hA.le
  have flow0 : ∀ i < K, 0 ≤ w i * (x₁ + r i * A) := fun i hi =>
    mul_nonneg (wpos i hi).le (hSΔ.trans (hrA i hi).1)
  intro i hi
  have hsell : max (-(w i * (x₁ + r i * A)) - m) 0 = 0 := max_eq_right (by linarith [flow0 i hi])
  unfold resp
  rw [hsell, sub_zero]
  unfold θs
  split_ifs with h1 h2 h2
  · -- active
    refine max_eq_left ?_
    have a1 : w j * (S - Δ * A) ≤ w i * (x₁ + r i * A) :=
      mul_le_mul (anti i j h2 hj.le) (hrA i hi).1 hSΔ (wpos i hi).le
    have a2 := hsep' j hj
    show 0 ≤ _ - (w j + w (j + 1)) / 2 * S
    linarith
  · -- inactive
    refine max_eq_right ?_
    have a1 : w i * (x₁ + r i * A) ≤ w (j + 1) * (S + Δ * A) :=
      mul_le_mul (anti (j + 1) i (by omega) hi.le) (hrA i hi).2 (hSΔ.trans (hrA i hi).1)
        (wpos (j + 1) h1).le
    have a2 := hsep' j hj
    have a3 : w (j + 1) * (Δ * A) ≤ w j * (Δ * A) := mul_le_mul_of_nonneg_right (hw j hj).le hΔA
    show _ - (w j + w (j + 1)) / 2 * S ≤ 0
    linarith
  · rw [sub_zero]; exact max_eq_left (flow0 i hi)
  · omega

/-- **cor:kink_groups (iv) / S-prop:second_response.** -/
theorem second_response {ε β : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hε : 0 < ε) (hβ : 0 < β)
    (hA : 0 < A) (hΔ : 0 ≤ Δ) (hm : 0 ≤ m) (hK : 0 < K)
    (hw : ∀ i < K, w (i + 1) < w i) (hwK : w K = 0) (hr : ∀ i < K, |r i - rc| ≤ Δ)
    (hs : 0 < (a + rc) * A - σ)
    (hsep : ∀ j < K, 2 * w j * Δ * A ≤ (w j - w (j + 1)) * ((a + rc) * A - σ))
    {n₀ : ℕ} (hn : 0 < n₀)
    (hlarge : 4 * σ ^ 2 * Real.log (2 * K / β) / (κ * A * w (K - 1) * ε) ^ 2 ≤ n₀)
    -- kept records: first-period noise in `[-σ, σ]`, second-period noise iid `N(0,σ²)`
    (e₁ : ℕ × Fin n₀ → Ω → ℝ) (he₁ : ∀ i ω, |e₁ i ω| ≤ σ)
    (e₂ : ℕ × Fin n₀ → Ω → ℝ) (hind : iIndepFun e₂ P) (hme : ∀ i, Measurable (e₂ i))
    (hlaw : ∀ i, P.map (e₂ i) = gaussianReal 0 (σ ^ 2).toNNReal) :
    let x₁ : ℕ × Fin n₀ → Ω → ℝ := fun i ω => a * A + e₁ i ω
    let y₂ : ℕ × Fin n₀ → Ω → ℝ := fun i ω =>
      x2 K a κ A (θs K w rc A (x₁ i ω) i.1) m w r (x₁ i ω) (e₂ i ω)
    -- the estimator uses `a, κ, A, w, r_c` and the records only
    let Rhat : ℕ → Ω → ℝ := fun j ω => (∑ n, ((y₂ (j, n) ω - a * x₁ (j, n) ω) / κ +
      (j + 1) * θs K w rc A (x₁ (j, n) ω) j - x₁ (j, n) ω * ∑ i ∈ range (j + 1), w i)) / n₀ / A
    let rhat : ℕ → Ω → ℝ := fun j ω => (Rhat j ω - if j = 0 then 0 else Rhat (j - 1) ω) / w j
    1 - β ≤ P.real {ω | ∀ j < K, |rhat j ω - r j| ≤ ε} := by
  intro x₁ y₂ Rhat rhat
  have hn0 : (0 : ℝ) < n₀ := by exact_mod_cast hn
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have anti : ∀ i k, i ≤ k → k ≤ K → w k ≤ w i := fun i k hik => by
    induction k, hik using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k _ ih => intro hk; exact (hw k (by omega)).le.trans (ih (by omega))
  have wpos : ∀ i < K, 0 < w i := fun i hi => by
    have := anti (i + 1) K (by omega) le_rfl; rw [hwK] at this; exact this.trans_lt (hw i hi)
  have wl := wpos (K - 1) (by omega)
  -- the averages
  have hR : ∀ j < K, ∀ ω, Rhat j ω = ∑ i ∈ range (j + 1), w i * r i +
      (∑ n, e₂ (j, n) ω) / (n₀ * κ * A) := fun j hj ω => by
    have hterm : ∀ n, (y₂ (j, n) ω - a * x₁ (j, n) ω) / κ + (j + 1) * θs K w rc A (x₁ (j, n) ω) j -
        x₁ (j, n) ω * ∑ i ∈ range (j + 1), w i =
        A * ∑ i ∈ range (j + 1), w i * r i + e₂ (j, n) ω / κ := fun n => by
      have hp := second_path hA hΔ hm hw hwK hr hs hsep (he₁ (j, n) ω) hj
      have hsum : ∑ i ∈ range K, resp (w i * (x₁ (j, n) ω + r i * A))
          (θs K w rc A (x₁ (j, n) ω) j) m =
          ∑ i ∈ range (j + 1), (w i * (x₁ (j, n) ω + r i * A) - θs K w rc A (x₁ (j, n) ω) j) := by
        rw [sum_congr rfl fun i hi => hp i (mem_range.1 hi), ← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext i; simp only [mem_filter, mem_range]; omega
      simp only [y₂, x2]
      rw [hsum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      have : ∑ i ∈ range (j + 1), w i * (x₁ (j, n) ω + r i * A) =
          x₁ (j, n) ω * ∑ i ∈ range (j + 1), w i + A * ∑ i ∈ range (j + 1), w i * r i := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [this]; push_cast; field_simp; ring
    simp only [Rhat, hterm]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div]
    field_simp
  -- noise of `r̂_j`
  set Sj : ℕ → Finset (ℕ × Fin n₀) := fun j => (if j = 0 then {0} else {j, j - 1}) ×ˢ univ
  have hdiff : ∀ j < K, ∀ ω, (rhat j ω - r j) * (n₀ * κ * A * w j) =
      ∑ i ∈ Sj j, (if decide (i.1 = j) then 1 else -1) * e₂ i ω := fun j hj ω => by
    have hwj := wpos j hj
    simp only [rhat, Sj]
    rw [sum_product]
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [if_pos rfl, if_pos rfl, sum_singleton, hR 0 hj]
      simp; field_simp; ring
    · rw [if_neg (by omega), if_neg (by omega), sum_pair (by omega), hR j hj, hR (j - 1) (by omega),
        show j - 1 + 1 = j by omega, sum_range_succ]
      have : j - 1 ≠ j := by omega
      simp [this, sum_neg_distrib]; field_simp; ring
  have hcard : ∀ j, 0 < (Sj j).card ∧ ((Sj j).card : ℝ) ≤ 2 * n₀ := fun j => by
    simp only [Sj, card_product, card_univ, Fintype.card_fin]
    split_ifs with h
    · rw [card_singleton]; constructor
      · omega
      · push_cast; linarith
    · rw [card_pair (by omega)]; constructor
      · omega
      · push_cast; linarith
  set t := n₀ * κ * A * w (K - 1) * ε
  have ht : 0 < t := by positivity
  have hbad : ∀ j, P.real {ω | t ≤ |∑ i ∈ Sj j, (if decide (i.1 = j) then 1 else -1) * e₂ i ω|} ≤
      β / (2 * K) := fun j => by
    refine (signed_tail hσ hind hme hlaw (fun i => decide (i.1 = j)) (Sj j) (hcard j).1 ht.le).trans ?_
    have hc0 : (0 : ℝ) < (Sj j).card := by exact_mod_cast (hcard j).1
    have h1 : Real.log (2 * K / β) ≤ t ^ 2 / (2 * ((Sj j).card * σ ^ 2)) := by
      rw [div_le_iff₀ (by positivity)] at hlarge
      have h2 : Real.log (2 * K / β) ≤ t ^ 2 / (2 * (2 * n₀ * σ ^ 2)) := by
        rw [le_div_iff₀ (by positivity)]
        have : t ^ 2 = n₀ * (n₀ * (κ * A * w (K - 1) * ε) ^ 2) := by simp only [t]; ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left hlarge hn0.le]
      refine h2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
      have := mul_le_mul_of_nonneg_right (hcard j).2 (sq_nonneg σ)
      linarith
    rw [neg_div]
    calc _ ≤ Real.exp (-Real.log (2 * K / β)) := Real.exp_le_exp.2 (neg_le_neg h1)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  set Good := {ω | ∀ j < K, |rhat j ω - r j| ≤ ε}
  have hsub : Goodᶜ ⊆ ⋃ j ∈ range K,
      {ω | t ≤ |∑ i ∈ Sj j, (if decide (i.1 = j) then 1 else -1) * e₂ i ω|} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, not_exists, mem_range] at hcon
    refine hω fun j hj => ?_
    have h1 : |∑ i ∈ Sj j, (if decide (i.1 = j) then 1 else -1) * e₂ i ω| < t :=
      lt_of_not_ge fun h => hcon j hj h
    have hwj := wpos j hj
    rw [← hdiff j hj, abs_mul, abs_of_pos (by positivity : 0 < n₀ * κ * A * w j)] at h1
    have h2 : t ≤ ε * (n₀ * κ * A * w j) := by
      have := anti j (K - 1) (by omega) (by omega)
      have h3 : n₀ * κ * A * ε * w (K - 1) ≤ n₀ * κ * A * ε * w j :=
        mul_le_mul_of_nonneg_left this (by positivity)
      simp only [t]; linarith
    exact (lt_of_mul_lt_mul_right (h1.trans_le h2) (by positivity)).le
  have hc : P.real Goodᶜ ≤ β := by
    calc _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ j ∈ range K, P.real
          {ω | t ≤ |∑ i ∈ Sj j, (if decide (i.1 = j) then 1 else -1) * e₂ i ω|} :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ range K, β / (2 * K) := sum_le_sum fun j _ => hbad j
      _ = β / 2 := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
      _ ≤ β := by linarith
  have h1 : (1 : ℝ) ≤ P.real Good + P.real Goodᶜ := by
    rw [← probReal_univ (μ := P), ← Set.union_compl_self Good]; exact measureReal_union_le _ _
  linarith
end second

/-! ## (v) probes of all sizes -/

/-- Noise-free second response to probes `x₀, x₁`; group `i` pays its own deadband `θᵢ` on both
sides. -/
noncomputable def resp2 {n : ℕ} (a κ : ℝ) (r w θ : Fin n → ℝ) (x₀ x₁ : ℝ) : ℝ :=
  a * x₁ + κ * ∑ i, resp (w i * (x₁ + r i * x₀)) (θ i) (θ i)

lemma resp2_eq {n : ℕ} (a κ : ℝ) {r w θ : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 < w i)
    (hθ : ∀ i, 0 < θ i) {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 < x) :
    resp2 a κ r w θ (ρ * (1 / x)) (1 / x) = a * (1 / x) + κ * (1 / x *
      V77Sweep.B (fun i => w i / θ i * (1 + ρ * r i)) (fun i => 1 / θ i) x) := by
  have hterm : ∀ i, resp (w i * (1 / x + r i * (ρ * (1 / x)))) (θ i) (θ i) =
      1 / x * V77Sweep.rateFlow (w i / θ i * (1 + ρ * r i)) (1 / θ i) x := fun i => by
    have h1 := hθ i
    have h2 : 0 ≤ w i * (1 / x + r i * (ρ * (1 / x))) := by
      have := hw i; have := hr i; positivity
    unfold resp V77Sweep.rateFlow
    rw [max_eq_right (by linarith : -(w i * (1 / x + r i * (ρ * (1 / x)))) - θ i ≤ 0), sub_zero]
    have e : w i * (1 / x + r i * (ρ * (1 / x))) - θ i =
        θ i / x * (w i / θ i * (1 + ρ * r i) - x) := by field_simp
    have e0 : (0 : ℝ) = θ i / x * 0 := by ring
    conv_lhs => rw [e, e0]
    rw [← mul_max_of_nonneg _ _ (by positivity : 0 ≤ θ i / x)]
    field_simp
  unfold resp2 V77Sweep.B
  rw [sum_congr rfl fun i _ => hterm i, ← mul_sum]

/-- Total deadband of the groups with memory `r₀` and ratio `w/θ = ϱ`. -/
noncomputable def band {n : ℕ} (r w θ : Fin n → ℝ) (r₀ ϱ : ℝ) : ℝ :=
  ∑ i with (r i = r₀ ∧ w i / θ i = ϱ), θ i

/-- **cor:kink_groups (v).**  If two populations have the same noise-free second response to every
pair of probes `x₀ ≥ 0`, `x₁ > 0`, they have the same total deadband at every pair `(r, w/θ)`. -/
theorem probes_identify {n n' : ℕ} {a κ : ℝ} (hκ : κ ≠ 0) {r w θ : Fin n → ℝ} {r' w' θ' : Fin n' → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 < w i) (hθ : ∀ i, 0 < θ i)
    (hr' : ∀ i, 0 ≤ r' i) (hw' : ∀ i, 0 < w' i) (hθ' : ∀ i, 0 < θ' i)
    (h : ∀ x₀ x₁, 0 ≤ x₀ → 0 < x₁ → resp2 a κ r w θ x₀ x₁ = resp2 a κ r' w' θ' x₀ x₁)
    {r₀ ϱ : ℝ} (hr₀ : 0 ≤ r₀) (hϱ : 0 < ϱ) : band r w θ r₀ ϱ = band r' w' θ' r₀ ϱ := by
  classical
  -- a ratio `ρ` at which no other pair crosses `(r₀, ϱ)`
  set bad : Finset ℝ := (univ.image fun i => (ϱ - w i / θ i) / (w i / θ i * r i - ϱ * r₀)) ∪
    univ.image fun i => (ϱ - w' i / θ' i) / (w' i / θ' i * r' i - ϱ * r₀)
  obtain ⟨ρ, hρ, hρb⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset bad
  have hρ0 : 0 < ρ := hρ
  have sep : ∀ q s : ℝ, ρ ≠ (ϱ - q) / (q * s - ϱ * r₀) → 0 < q →
      (q * (1 + ρ * s) = ϱ * (1 + ρ * r₀) ↔ s = r₀ ∧ q = ϱ) := fun q s hne hq => by
    constructor
    · intro h1
      have h2 : ρ * (q * s - ϱ * r₀) = ϱ - q := by linear_combination h1
      by_cases h3 : q * s - ϱ * r₀ = 0
      · rw [h3, mul_zero] at h2
        have h4 : q = ϱ := by linarith
        refine ⟨?_, h4⟩
        rw [h4] at h3 hq
        have : ϱ * (s - r₀) = 0 := by linear_combination h3
        linarith [(mul_eq_zero.1 this).resolve_left hq.ne']
      · exact absurd (by rw [← h2, mul_div_cancel_right₀ _ h3]) hne
    · rintro ⟨rfl, rfl⟩; rfl
  have hB : ∀ x, 0 < x → V77Sweep.B (fun i => w i / θ i * (1 + ρ * r i)) (fun i => 1 / θ i) x =
      V77Sweep.B (fun i => w' i / θ' i * (1 + ρ * r' i)) (fun i => 1 / θ' i) x := fun x hx => by
    have h1 := h (ρ * (1 / x)) (1 / x) (by positivity) (by positivity)
    rw [resp2_eq a κ hr hw hθ hρ0.le hx, resp2_eq a κ hr' hw' hθ' hρ0.le hx] at h1
    exact mul_left_cancel₀ (one_div_pos.2 hx).ne' (mul_left_cancel₀ hκ (add_left_cancel h1))
  have hJ := V77Sweep.curve_determines_jumps hB (μ := ϱ * (1 + ρ * r₀)) (by positivity)
  unfold V77Sweep.J at hJ
  simp only [one_div_one_div] at hJ
  unfold band
  have f1 : ∀ i, w i / θ i * (1 + ρ * r i) = ϱ * (1 + ρ * r₀) ↔ (r i = r₀ ∧ w i / θ i = ϱ) :=
    fun i => sep _ _ (fun h' => hρb (mem_union_left _ (by rw [h']; exact mem_image_of_mem _ (mem_univ i))))
      (div_pos (hw i) (hθ i))
  have f2 : ∀ i, w' i / θ' i * (1 + ρ * r' i) = ϱ * (1 + ρ * r₀) ↔ (r' i = r₀ ∧ w' i / θ' i = ϱ) :=
    fun i => sep _ _ (fun h' => hρb (mem_union_right _ (by rw [h']; exact mem_image_of_mem _ (mem_univ i))))
      (div_pos (hw' i) (hθ' i))
  simp only [f1, f2] at hJ
  exact hJ

/-- **cor:kink_groups (v), common known deadband**: the pairs `(rᵢ, wᵢ)` agree with
multiplicity. -/
theorem probes_identify_common {n n' : ℕ} {a κ θ : ℝ} (hκ : κ ≠ 0) (hθ : 0 < θ) {r w : Fin n → ℝ}
    {r' w' : Fin n' → ℝ} (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 < w i) (hr' : ∀ i, 0 ≤ r' i)
    (hw' : ∀ i, 0 < w' i) (h : ∀ x₀ x₁, 0 ≤ x₀ → 0 < x₁ →
      resp2 a κ r w (fun _ => θ) x₀ x₁ = resp2 a κ r' w' (fun _ => θ) x₀ x₁) :
    univ.val.map (fun i => (r i, w i)) = univ.val.map fun i => (r' i, w' i) := by
  classical
  ext ⟨r₀, w₀⟩
  rw [Multiset.count_map, Multiset.count_map]
  by_cases hp : 0 ≤ r₀ ∧ 0 < w₀
  · have hb := probes_identify hκ hr hw (fun _ => hθ) hr' hw' (fun _ => hθ) h hp.1
      (div_pos hp.2 hθ)
    unfold band at hb
    simp only [div_left_inj' hθ.ne', sum_const, nsmul_eq_mul] at hb
    have hb := mul_right_cancel₀ hθ.ne' hb
    have hb : (univ.filter fun i => r i = r₀ ∧ w i = w₀).card =
      (univ.filter fun i => r' i = r₀ ∧ w' i = w₀).card := by exact_mod_cast hb
    simp only [Prod.mk.injEq]
    simp only [eq_comm (a := r₀), eq_comm (a := w₀)]
    exact hb
  · have e1 : ∀ i, (r₀, w₀) ≠ (r i, w i) := fun i h => hp (by
      rw [Prod.mk.injEq] at h; rw [h.1, h.2]; exact ⟨hr i, hw i⟩)
    have e2 : ∀ i, (r₀, w₀) ≠ (r' i, w' i) := fun i h => hp (by
      rw [Prod.mk.injEq] at h; rw [h.1, h.2]; exact ⟨hr' i, hw' i⟩)
    rw [Multiset.filter_eq_nil.2 fun i _ => e1 i, Multiset.filter_eq_nil.2 fun i _ => e2 i]
    simp

/-- The slope jump in (i): near `A₀ = θ/w₀` the slope of `G` rises by `m·w₀`, `m` the number of
groups with weight `w₀`.  Stated as an exact second difference. -/
theorem slope_jump {θ w₀ : ℝ} (hθ : 0 < θ) (hw₀ : 0 < w₀) (s : Multiset ℝ) (hs : ∀ w ∈ s, 0 < w) :
    ∃ d, 0 < d ∧ ∀ δ, 0 < δ → δ ≤ d →
      G θ s (θ / w₀ + δ) - 2 * G θ s (θ / w₀) + G θ s (θ / w₀ - δ) = δ * (s.count w₀ * w₀) := by
  classical
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, fun δ _ _ => by simp [G]⟩
  | cons w s ih =>
    obtain ⟨d, hd, h⟩ := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have hw := hs w (Multiset.mem_cons_self _ _)
    by_cases he : w = w₀
    · refine ⟨d, hd, fun δ h0 h1 => ?_⟩
      have := h δ h0 h1
      rw [G_cons, G_cons, G_cons, he, Multiset.count_cons_self]
      have e : w₀ * (θ / w₀) = θ := by field_simp
      have hp : 0 < w₀ * δ := mul_pos hw₀ h0
      rw [mul_add, mul_sub, e, max_eq_left (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith)]
      push_cast; linarith
    · have hne : w * (θ / w₀) - θ ≠ 0 := fun h' => he (by field_simp at h'; nlinarith [mul_pos hθ hw₀])
      set q := w * (θ / w₀) - θ
      refine ⟨min d (|q| / w), lt_min hd (div_pos (abs_pos.2 hne) hw), fun δ h0 h1 => ?_⟩
      have := h δ h0 (h1.trans (min_le_left _ _))
      have hq : w * δ ≤ |q| := by
        have := h1.trans (min_le_right _ _); rwa [le_div_iff₀ hw, mul_comm] at this
      rw [G_cons, G_cons, G_cons, Multiset.count_cons_of_ne (Ne.symm he)]
      have e1 : w * (θ / w₀ + δ) - θ = q + w * δ := by simp only [q]; ring
      have e2 : w * (θ / w₀ - δ) - θ = q - w * δ := by simp only [q]; ring
      have hp := mul_pos hw h0
      rw [e1, e2]
      rcases lt_or_gt_of_ne hne with hq0 | hq0
      · rw [abs_of_neg hq0] at hq
        rw [max_eq_right (by linarith), max_eq_right hq0.le, max_eq_right (by linarith)]; linarith
      · rw [abs_of_pos hq0] at hq
        rw [max_eq_left (by linarith), max_eq_left hq0.le, max_eq_left (by linarith)]; linarith

end V77KinkGroups

