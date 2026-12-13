import PublicationRevision91d
import PublicationRevision53b
import CurrentProofs.Paper1QuantityCapital
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Paper 1, Revision 91e: separation under average power (Theorem S2.3(ii))

One group of activity `q` at rate `η̄` against two groups of activity `q/2` at `η̄ ± δ`, with `T` noisy prices
`x_t + ν_t`, `ν_t` independent `N(0, σ²)`, and a deterministic probe of average power at most `P`.

* `SchurMargin`: every eigenvalue of the transition matrix of the state `(x, y_1, …, y_K)` has modulus at most `1 - μ`.
  This is the uniform Schur stability of the printed family. Weights may have either sign.
* `impulse_l1`: the absolute sum of the impulse response is at most `4κ/m³`, `m = min μ ε`, for one or two groups. It
  bounds `|H|` on the unit circle. `response_gap_l1`: the two impulse responses differ by `C δ²` in absolute sum.
* `separation_average_power`: any test, possibly randomized, with both errors at most `α ∈ (0, 1/4)` needs
  `T ≥ 4σ²(1-2α)²/(C² P δ⁴)`, with `C` fixed before the rates, the spacing, the probe, the horizon and the test.
* `positive_margin`: economies with `a, q_i ≥ 0` and `a + κ ∑ q_i ≤ s < 1` satisfy the margin with `μ = ε(1-s)`.
-/

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped NNReal ENNReal

namespace Paper1Revision91

open CurrentMM

/-! ## Absolute sums of power series -/

section L1

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The partial sums of the absolute coefficients of `f` are at most `A`. -/
def L1Le (f : PowerSeries 𝕜) (A : ℝ) : Prop := ∀ n, ∑ i ∈ range n, ‖PowerSeries.coeff i f‖ ≤ A

theorem L1Le.nonneg {f : PowerSeries 𝕜} {A : ℝ} (h : L1Le f A) : 0 ≤ A := by simpa using h 0

theorem L1Le.mono {f : PowerSeries 𝕜} {A B : ℝ} (h : L1Le f A) (hAB : A ≤ B) : L1Le f B := fun n => (h n).trans hAB

theorem L1Le.mul {f g : PowerSeries 𝕜} {A B : ℝ} (hf : L1Le f A) (hg : L1Le g B) : L1Le (f * g) (A * B) := by
  intro n
  calc ∑ i ∈ range n, ‖PowerSeries.coeff i (f * g)‖
      ≤ ∑ i ∈ range n, ∑ p ∈ antidiagonal i, ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖ := by
        refine sum_le_sum fun i _ => ?_
        rw [PowerSeries.coeff_mul]
        exact (norm_sum_le _ _).trans (sum_le_sum fun p _ => norm_mul_le _ _)
    _ = ∑ p ∈ (range n).biUnion antidiagonal, ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖ := by
        rw [sum_biUnion]
        intro i _ j _ hij
        exact disjoint_left.2 fun p hp hp' => hij ((mem_antidiagonal.1 hp).symm.trans (mem_antidiagonal.1 hp'))
    _ ≤ ∑ p ∈ range n ×ˢ range n, ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖ := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
        obtain ⟨i, hi, hp⟩ := mem_biUnion.1 hp
        rw [mem_range] at hi
        rw [mem_antidiagonal] at hp
        rw [mem_product, mem_range, mem_range]
        omega
    _ = (∑ i ∈ range n, ‖PowerSeries.coeff i f‖) * ∑ j ∈ range n, ‖PowerSeries.coeff j g‖ := by
        rw [sum_product, sum_mul_sum]
    _ ≤ A * B := mul_le_mul (hf n) (hg n) (sum_nonneg fun _ _ => norm_nonneg _) hf.nonneg

theorem L1Le.X_mul {f : PowerSeries 𝕜} {A : ℝ} (hf : L1Le f A) : L1Le (PowerSeries.X * f) A := by
  intro n
  cases n with
  | zero => simpa using hf.nonneg
  | succ n =>
    rw [sum_range_succ']
    simp only [PowerSeries.coeff_succ_X_mul]
    simpa using hf n

theorem l1Le_linear (p : 𝕜) : L1Le (1 - PowerSeries.C p * PowerSeries.X) (1 + ‖p‖) := by
  have hc (i : ℕ) : PowerSeries.coeff i (1 - PowerSeries.C p * PowerSeries.X) =
      if i = 0 then 1 else if i = 1 then -p else 0 := by
    rcases i with _ | _ | i
    · simp
    · simp [PowerSeries.coeff_one]
    · simp [PowerSeries.coeff_one]
  intro n
  rcases n with _ | _ | n
  · simp; positivity
  · simp [hc]
  · rw [sum_range_succ', sum_range_succ', sum_eq_zero fun i _ => by rw [hc]; simp]
    simp [hc, add_comm]

/-- Division by `1 - pX` with `|p| ≤ ρ < 1` multiplies the absolute sum by at most `1/(1-ρ)`. -/
theorem L1Le.div_linear {f g : PowerSeries 𝕜} {G ρ : ℝ} {p : 𝕜} (hp : ‖p‖ ≤ ρ) (hρ : ρ < 1) (hg : L1Le g G)
    (h : f * (1 - PowerSeries.C p * PowerSeries.X) = g) : L1Le f (G / (1 - ρ)) := by
  have h1 : 0 < 1 - ρ := sub_pos.2 hρ
  have h0 : PowerSeries.coeff 0 f = PowerSeries.coeff 0 g := by rw [← h]; simp
  have hs (n : ℕ) : PowerSeries.coeff (n + 1) f = p * PowerSeries.coeff n f + PowerSeries.coeff (n + 1) g := by
    rw [← h, mul_sub, mul_one, show f * (PowerSeries.C p * PowerSeries.X) = PowerSeries.C p * (f * PowerSeries.X) by
      ring, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X]
    ring
  intro n
  induction n with
  | zero => simpa using div_nonneg hg.nonneg h1.le
  | succ n ih =>
    rw [sum_range_succ', h0]
    have e : ∑ i ∈ range n, ‖PowerSeries.coeff (i + 1) f‖ ≤
        ρ * (G / (1 - ρ)) + ∑ i ∈ range n, ‖PowerSeries.coeff (i + 1) g‖ := by
      calc ∑ i ∈ range n, ‖PowerSeries.coeff (i + 1) f‖
          ≤ ∑ i ∈ range n, (ρ * ‖PowerSeries.coeff i f‖ + ‖PowerSeries.coeff (i + 1) g‖) := by
            refine sum_le_sum fun i _ => ?_
            rw [hs]
            refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
        _ ≤ _ := by
            rw [sum_add_distrib, ← mul_sum]
            exact add_le_add_left (mul_le_mul_of_nonneg_left ih ((norm_nonneg _).trans hp)) _
    have hG := hg (n + 1)
    rw [sum_range_succ'] at hG
    have hfin : ρ * (G / (1 - ρ)) + G = G / (1 - ρ) := by field_simp; ring
    linarith

theorem L1Le.div_prod {ρ : ℝ} (hρ : ρ < 1) (s : Multiset 𝕜) (hs : ∀ p ∈ s, ‖p‖ ≤ ρ) :
    ∀ {f g : PowerSeries 𝕜} {G : ℝ}, L1Le g G →
      f * (s.map fun p => 1 - PowerSeries.C p * PowerSeries.X).prod = g → L1Le f (G / (1 - ρ) ^ s.card) := by
  induction s using Multiset.induction_on with
  | empty => intro f g G hg h; simpa [← h] using hg
  | cons p s ih =>
    intro f g G hg h
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (1 - PowerSeries.C p * PowerSeries.X), ← mul_assoc] at h
    have h1 := L1Le.div_linear (hs p (Multiset.mem_cons_self p s)) hρ hg h
    have h2 := ih (fun p' hp' => hs p' (Multiset.mem_cons_of_mem hp')) h1 rfl
    rwa [Multiset.card_cons, pow_succ', ← div_div]

theorem l1Le_one : L1Le (1 : PowerSeries 𝕜) 1 := by
  intro n
  cases n with
  | zero => simp
  | succ n => rw [sum_range_succ', sum_eq_zero fun i _ => by simp [PowerSeries.coeff_one]]; simp

theorem l1Le_prod {n : ℕ} (r : Fin n → 𝕜) (hr : ∀ i, ‖r i‖ ≤ 1) :
    L1Le (∏ i, (1 - PowerSeries.C (r i) * PowerSeries.X)) (2 ^ n) := by
  induction n with
  | zero => simpa using l1Le_one
  | succ n ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact ((l1Le_linear (r 0)).mono (by linarith [hr 0])).mul (ih _ fun i => hr i.succ)

end L1

/-! ## Uniform Schur stability and the impulse response -/

/-- Schur stability with margin `μ`: every eigenvalue of the transition matrix of the state `(x, y_1, …, y_K)` has
modulus at most `1 - μ`. -/
def SchurMargin {K : ℕ} (a κ : ℝ) (q η : Fin K → ℝ) (μ : ℝ) : Prop :=
  ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ cohortTransC a κ q η z = ζ • z) → ‖ζ‖ ≤ 1 - μ

/-- Economies with `a ≥ 0`, `q_i ≥ 0` and `a + κ ∑ q_i ≤ s < 1` have the margin `μ = ε(1-s)` when `η_i ∈ [ε,1]`. -/
theorem positive_margin {K : ℕ} (a κ s ε : ℝ) (q η : Fin K → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hq : ∀ i, 0 ≤ q i)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : ∀ i, η i ∈ Set.Icc ε 1) (hs : a + κ * ∑ i, q i ≤ s) (hs1 : s < 1) :
    SchurMargin a κ q η (ε * (1 - s)) := by
  rintro ζ ⟨z, hz, hE⟩
  obtain ⟨i₀, -, hi₀⟩ := exists_max_image univ (fun i => ‖z i‖) univ_nonempty
  set B := ‖z i₀‖
  have hB (i) : ‖z i‖ ≤ B := hi₀ i (mem_univ i)
  have hB0 : 0 < B := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    exact (norm_pos_iff.2 hi).trans_le (hB i)
  have hp : ‖(a : ℂ) * z none + κ * ∑ j, (q j : ℂ) * z (some j)‖ ≤ s * B := by
    calc ‖(a : ℂ) * z none + κ * ∑ j, (q j : ℂ) * z (some j)‖
        ≤ a * B + κ * ∑ j, q j * B := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
            exact mul_le_mul_of_nonneg_left (hB _) ha
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ]
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)) hκ
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq j)]
            exact mul_le_mul_of_nonneg_left (hB _) (hq j)
      _ = (a + κ * ∑ j, q j) * B := by rw [← sum_mul]; ring
      _ ≤ s * B := mul_le_mul_of_nonneg_right hs hB0.le
  have hs0 : 0 ≤ s := (add_nonneg ha (mul_nonneg hκ (sum_nonneg fun i _ => hq i))).trans hs
  have key : ‖ζ‖ * B ≤ (1 - ε * (1 - s)) * B := by
    rw [← norm_smul, ← Pi.smul_apply, ← hE]
    cases i₀ with
    | none =>
      refine hp.trans (mul_le_mul_of_nonneg_right ?_ hB0.le)
      nlinarith
    | some j =>
      obtain ⟨h1, h2⟩ := hη j
      have e : (1 - (η j : ℂ)) = ((1 - η j : ℝ) : ℂ) := by push_cast; ring
      calc ‖(1 - (η j : ℂ)) * z (some j) + η j * ((a : ℂ) * z none + κ * ∑ k, (q k : ℂ) * z (some k))‖
          ≤ (1 - η j) * B + η j * (s * B) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
              exact mul_le_mul_of_nonneg_left hp (by linarith)
        _ = (1 - η j * (1 - s)) * B := by ring
        _ ≤ (1 - ε * (1 - s)) * B := by
            refine mul_le_mul_of_nonneg_right ?_ hB0.le
            nlinarith
  exact le_of_mul_le_mul_right key hB0

open Polynomial in
/-- Roots of the denominator of `H` have modulus at most `1 - min μ ε`. -/
theorem bottom_root_le {K : ℕ} (a κ μ ε : ℝ) (q η : Fin K → ℝ) (hε : 0 < ε) (hη : ∀ i, η i ∈ Set.Icc ε (1 - ε))
    (hS : SchurMargin a κ q η μ) (ζ : ℂ)
    (hζ : ((tfBottom a κ (fun i => q i * η i) (fun i => 1 - η i)).map (algebraMap ℝ ℂ)).eval ζ = 0) :
    ‖ζ‖ ≤ 1 - min μ ε := by
  by_cases hne : ∃ j, ζ = 1 - (η j : ℂ)
  · obtain ⟨j, rfl⟩ := hne
    have e : (1 - (η j : ℂ)) = ((1 - η j : ℝ) : ℂ) := by push_cast; ring
    obtain ⟨h1, h2⟩ := hη j
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith [min_le_right μ ε]
  · push Not at hne
    have hD : (∏ j, (ζ - (1 - (η j : ℂ)))) ≠ 0 := prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hne j)
    rw [p1_bottom_factor a κ q η ζ hne] at hζ
    have hbr := (mul_eq_zero.1 hζ).resolve_left hD
    have hP : (a : ℂ) * 1 + κ * ∑ j, (q j : ℂ) * ((η j : ℂ) * ζ / (ζ - (1 - η j))) = ζ := by
      have hs : ∑ j, (q j : ℂ) * ((η j : ℂ) * ζ / (ζ - (1 - η j))) = ∑ j, (q j : ℂ) * η j * ζ / (ζ - (1 - η j)) :=
        sum_congr rfl fun j _ => by ring
      rw [hs]; linear_combination -hbr
    refine (hS ζ ⟨fun i => i.elim 1 (fun j => (η j : ℂ) * ζ / (ζ - (1 - η j))), ?_, ?_⟩).trans
      (by linarith [min_le_left μ ε])
    · intro h
      simpa using congrFun h none
    · funext i
      cases i with
      | none =>
        show (a : ℂ) * 1 + κ * ∑ j, (q j : ℂ) * ((η j : ℂ) * ζ / (ζ - (1 - η j))) = ζ * 1
        rw [hP, mul_one]
      | some j =>
        show (1 - (η j : ℂ)) * ((η j : ℂ) * ζ / (ζ - (1 - η j))) +
            η j * ((a : ℂ) * 1 + κ * ∑ k, (q k : ℂ) * ((η k : ℂ) * ζ / (ζ - (1 - η k)))) =
          ζ * ((η j : ℂ) * ζ / (ζ - (1 - η j)))
        rw [hP]
        have hu : (η j : ℂ) * ζ / (ζ - (1 - η j)) * (ζ - (1 - (η j : ℂ))) = η j * ζ :=
          div_mul_cancel₀ _ (sub_ne_zero.2 (hne j))
        linear_combination -hu

open Polynomial in
/-- The denominator in the delay variable is the product of `1 - pX` over the roots `p` of the denominator of `H`. -/
theorem bottomRev_factor {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) :
    (tfBottomRev a κ w r).map (algebraMap ℝ ℂ) =
      (((tfBottom a κ w r).map (algebraMap ℝ ℂ)).roots.map fun p => 1 - C p * X).prod := by
  obtain ⟨hm, hd⟩ := p1_tfBottom_monic_natDegree a κ w r
  set B := (tfBottom a κ w r).map (algebraMap ℝ ℂ)
  have hB : B.Monic := hm.map _
  have hs : B.Splits := IsAlgClosed.splits B
  have hcard : B.roots.card = K + 1 := by rw [← hs.natDegree_eq_card_roots, hm.natDegree_map, hd]
  have hprod : B = (B.roots.map fun p => X - C p).prod := hs.eq_prod_roots_of_monic hB
  refine Polynomial.eq_of_infinite_eval_eq _ _
    (Set.Infinite.mono (s := {0}ᶜ) ?_ (Set.finite_singleton 0).infinite_compl)
  intro x hx
  have hx0 : x ≠ 0 := hx
  show eval x _ = eval x _
  have hrefl (s : Multiset ℂ) :
      x ^ s.card * (s.map fun p => x⁻¹ - p).prod = (s.map fun p => 1 - p * x).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons p s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ← ih,
        pow_succ]
      have : x * (x⁻¹ - p) = 1 - p * x := by rw [mul_sub, mul_inv_cancel₀ hx0, mul_comm x p]
      rw [← this]; ring
  rw [p1_tfBottomRev_eval a κ w r x hx0]
  show x ^ (K + 1) * eval x⁻¹ B = _
  conv_lhs => rw [hprod]
  rw [eval_multiset_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map, ← hcard]
  simpa using hrefl B.roots

/-- The impulse response of an economy with margin `μ` and rates in `[ε, 1-ε]` has absolute sum at most
`κ 2^K / (min μ ε)^(K+1)`. -/
theorem impulse_l1 {K : ℕ} (a κ μ ε : ℝ) (q η : Fin K → ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hμ0 : 0 < μ)
    (hη : ∀ i, η i ∈ Set.Icc ε (1 - ε)) (hS : SchurMargin a κ q η μ) :
    L1Le (PowerSeries.mk (actualCohortImpulse a κ q η)) (κ * 2 ^ K / (min μ ε) ^ (K + 1)) := by
  set φ := PowerSeries.map (algebraMap ℝ ℂ)
  set w : Fin K → ℝ := fun i => q i * η i
  set r : Fin K → ℝ := fun i => 1 - η i
  set R := ((tfBottom a κ w r).map (algebraMap ℝ ℂ)).roots
  have hgen := congrArg φ (p1_impulse_generating a κ q η)
  rw [map_mul] at hgen
  have hmap (p : Polynomial ℝ) : φ (p : PowerSeries ℝ) = ((p.map (algebraMap ℝ ℂ) : Polynomial ℂ) : PowerSeries ℂ) := by
    ext i; simp [φ]
  rw [hmap, hmap, bottomRev_factor] at hgen
  have hR : (((R.map fun p => 1 - Polynomial.C p * Polynomial.X).prod : Polynomial ℂ) : PowerSeries ℂ) =
      (R.map fun p => 1 - PowerSeries.C p * PowerSeries.X).prod := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun p _ => ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hR] at hgen
  have hmin : 0 < min μ ε := lt_min hμ0 hε
  have hcard : R.card = K + 1 := by
    obtain ⟨hm, hd⟩ := p1_tfBottom_monic_natDegree a κ w r
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, hm.natDegree_map, hd]
  have htop : L1Le (((tfTopRev κ r).map (algebraMap ℝ ℂ) : Polynomial ℂ) : PowerSeries ℂ) (κ * 2 ^ K) := by
    have e : (((tfTopRev κ r).map (algebraMap ℝ ℂ) : Polynomial ℂ) : PowerSeries ℂ) =
        PowerSeries.C (κ : ℂ) * ∏ i, (1 - PowerSeries.C ((r i : ℝ) : ℂ) * PowerSeries.X) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      simp only [tfTopRev, tfDenRev, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one,
        Polynomial.map_C, Polynomial.map_X, map_mul, map_prod, map_sub, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X, Complex.coe_algebraMap]
    have hp := l1Le_prod (fun i => ((r i : ℝ) : ℂ)) fun i => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by simp only [r]; linarith [(hη i).2])]
      simp only [r]; linarith [(hη i).1]
    rw [e]
    intro n
    simp only [PowerSeries.coeff_C_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hp n) hκ
  have hroots : ∀ p ∈ R, ‖p‖ ≤ 1 - min μ ε := fun p hp =>
    bottom_root_le a κ μ ε q η hε hη hS p (Polynomial.isRoot_of_mem_roots hp)
  have := L1Le.div_prod (by linarith) R hroots htop hgen
  rw [hcard, sub_sub_cancel] at this
  intro n
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (this n)
  simp [φ]

/-! ## The gap between the two impulse responses -/

/-- The closed-loop recursion as an identity of power series. -/
theorem impulse_series {K : ℕ} (a κ : ℝ) (q η : Fin K → ℝ) :
    PowerSeries.mk (actualCohortImpulse a κ q η) =
      PowerSeries.C κ + PowerSeries.X * (PowerSeries.C a * PowerSeries.mk (actualCohortImpulse a κ q η) +
        PowerSeries.C κ * (PowerSeries.mk (cohortKernel q η) * PowerSeries.mk (actualCohortImpulse a κ q η))) := by
  ext m
  rcases m with _ | m
  · simp [p1_impulse_zero]
  · simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [PowerSeries.coeff_mk]
    rw [p1_impulse_closed_loop_recursion a κ q η m]
    simp

/-- `H_δ - H_0 = z⁻¹ H_δ H_0 (G_δ - G_0)`, for any two economies with the same `a` and `κ ≠ 0`. -/
theorem resolvent_identity {K K' : ℕ} (a κ : ℝ) (hκ : κ ≠ 0) (q η : Fin K → ℝ) (q' η' : Fin K' → ℝ) :
    PowerSeries.mk (actualCohortImpulse a κ q η) - PowerSeries.mk (actualCohortImpulse a κ q' η') =
      PowerSeries.X * ((PowerSeries.mk (cohortKernel q η) - PowerSeries.mk (cohortKernel q' η')) *
        (PowerSeries.mk (actualCohortImpulse a κ q η) * PowerSeries.mk (actualCohortImpulse a κ q' η'))) := by
  have hC : (PowerSeries.C κ : PowerSeries ℝ) ≠ 0 := fun h => hκ (by simpa using congrArg (PowerSeries.coeff 0) h)
  refine mul_left_cancel₀ hC ?_
  linear_combination (PowerSeries.mk (actualCohortImpulse a κ q' η')) * impulse_series a κ q η -
    (PowerSeries.mk (actualCohortImpulse a κ q η)) * impulse_series a κ q' η'

/-- The kernels of the pair differ by at most `2|q|δ²/ε³` in absolute sum. -/
theorem pair_kernel_gap (q ηbar δ ε : ℝ) (hε : 0 < ε) (hδ : 0 ≤ δ) (hlo : ε ≤ ηbar - δ) (hhi : ηbar + δ ≤ 1 - ε) :
    L1Le (PowerSeries.mk (cohortKernel ![q / 2, q / 2] ![ηbar - δ, ηbar + δ]) -
      PowerSeries.mk (cohortKernel ![q] ![ηbar])) (2 * |q| * δ ^ 2 / ε ^ 3) := by
  intro n
  have h := p1_split_kernel_gap |q| ηbar δ ε (abs_nonneg q) hε hδ hlo hhi n
  refine le_trans (le_of_eq (sum_congr rfl fun m _ => ?_)) h
  have e1 : cohortKernel ![q / 2, q / 2] ![ηbar - δ, ηbar + δ] m - cohortKernel ![q] ![ηbar] m =
      q * ((ηbar - δ) / 2 * (1 - (ηbar - δ)) ^ m + (ηbar + δ) / 2 * (1 - (ηbar + δ)) ^ m - ηbar * (1 - ηbar) ^ m) := by
    simp only [cohortKernel, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have e2 : |q| / 2 * (ηbar - δ) * (1 - (ηbar - δ)) ^ m + |q| / 2 * (ηbar + δ) * (1 - (ηbar + δ)) ^ m -
      |q| * ηbar * (1 - ηbar) ^ m =
      |q| * ((ηbar - δ) / 2 * (1 - (ηbar - δ)) ^ m + (ηbar + δ) / 2 * (1 - (ηbar + δ)) ^ m -
        ηbar * (1 - ηbar) ^ m) := by ring
  rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, e1, e2, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs]

/-- The constant of the separation bound. It depends on the bounds `κ̄`, `Q`, `ε` and `μ` of the family only. -/
noncomputable def familyConstant (κmax Q ε μ : ℝ) : ℝ :=
  2 * (Q + 1) * (κmax * 2 ^ 2 / (min μ ε) ^ 3 * (κmax * 2 ^ 1 / (min μ ε) ^ 2)) / ε ^ 3

/-- The two impulse responses differ by at most `C δ²` in absolute sum. -/
theorem response_gap_l1 {κmax Q ε μ a κ q ηbar δ : ℝ} (hκ : 0 < κ) (hκm : κ ≤ κmax) (hq : |q| ≤ Q) (hε : 0 < ε)
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (hlo : ε ≤ ηbar - δ) (hhi : ηbar + δ ≤ 1 - ε) (h1 : SchurMargin a κ ![q] ![ηbar] μ)
    (h2 : SchurMargin a κ ![q / 2, q / 2] ![ηbar - δ, ηbar + δ] μ) (n : ℕ) :
    ∑ t ∈ range n, |actualCohortImpulse a κ ![q / 2, q / 2] ![ηbar - δ, ηbar + δ] t -
      actualCohortImpulse a κ ![q] ![ηbar] t| ≤ familyConstant κmax Q ε μ * δ ^ 2 := by
  have hm : 0 < min μ ε := lt_min hμ hε
  have l2 := impulse_l1 a κ μ ε ![q / 2, q / 2] ![ηbar - δ, ηbar + δ] hκ.le hε hμ (fun i => by
    fin_cases i
    · exact ⟨hlo, by show ηbar - δ ≤ 1 - ε; linarith⟩
    · exact ⟨by show ε ≤ ηbar + δ; linarith, hhi⟩) h2
  have l1 := impulse_l1 a κ μ ε ![q] ![ηbar] hκ.le hε hμ (fun i => by
    fin_cases i
    exact ⟨by show ε ≤ ηbar; linarith, by show ηbar ≤ 1 - ε; linarith⟩) h1
  have hg := ((pair_kernel_gap q ηbar δ ε hε hδ hlo hhi).mul (l2.mul l1)).X_mul
  rw [← resolvent_identity a κ hκ.ne'] at hg
  refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) ((hg n).trans ?_)
  · rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Real.norm_eq_abs]
  · have hκ0 : 0 ≤ κmax := hκ.le.trans hκm
    unfold familyConstant
    have e : 2 * (Q + 1) * (κmax * 2 ^ 2 / min μ ε ^ 3 * (κmax * 2 ^ 1 / min μ ε ^ 2)) / ε ^ 3 * δ ^ 2 =
        2 * (Q + 1) * δ ^ 2 / ε ^ 3 * (κmax * 2 ^ 2 / min μ ε ^ 3 * (κmax * 2 ^ 1 / min μ ε ^ 2)) := by ring
    rw [e]
    have hQ0 : 0 ≤ Q := (abs_nonneg q).trans hq
    gcongr
    linarith

/-! ## Records and tests -/

/-- The law of `T` noisy prices `x_t + ν_t` with independent noise `ν_t ∼ N(0, σ²)`. -/
noncomputable def noisyRecord (T : ℕ) (x : ℕ → ℝ) (σ2 : ℝ≥0) : Measure (Fin T → ℝ) :=
  Measure.pi fun t => gaussianReal (x t) σ2

instance (T : ℕ) (x : ℕ → ℝ) (σ2 : ℝ≥0) : IsProbabilityMeasure (noisyRecord T x σ2) := by
  unfold noisyRecord; infer_instance

/-- The nested record of `CurrentMM.gaussianRecordLaw` as a vector. -/
def recordVec : (T : ℕ) → ObservationRecord T → Fin T → ℝ
  | 0, _ => fun t => t.elim0
  | T + 1, a => Fin.cons a.1 (recordVec T a.2)

theorem measurable_recordVec (T : ℕ) : Measurable (recordVec T) := by
  induction T with
  | zero => exact Measurable.of_eval fun t => t.elim0
  | succ T ih =>
    refine Measurable.of_eval fun t => ?_
    refine Fin.cases ?_ (fun t => ?_) t
    · exact measurable_fst
    · exact (measurable_pi_apply t).comp (ih.comp measurable_snd)

theorem map_recordVec (T : ℕ) (m : Fin T → ℝ) (σ2 : ℝ≥0) :
    (gaussianRecordLaw T m σ2).map (recordVec T) = Measure.pi fun t => gaussianReal (m t) σ2 := by
  induction T with
  | zero =>
    rw [gaussianRecordLaw, Measure.map_dirac' (measurable_recordVec 0), Measure.pi_of_empty _ (recordVec 0 ())]
  | succ T ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun t => gaussianReal (m t) σ2) 0).symm
    have e : recordVec (T + 1) = (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm ∘
        Prod.map id (recordVec T) := by
      funext a
      simp [recordVec, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    rw [e, ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_id.prodMap (measurable_recordVec T))]
    show Measure.map _ (Measure.map _ ((gaussianReal (m 0) σ2).prod (gaussianRecordLaw T (fun i => m i.succ) σ2))) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_recordVec T), Measure.map_id, ih]
    exact hmp.map_eq

/-- The price response is the price of the state recursion. -/
theorem response_eq_run {K : ℕ} (a κ : ℝ) (q η : Fin K → ℝ) (v x : ℕ → ℝ) (hx : IsResponse a κ q η v x) (t : ℕ) :
    x t = (controlledCohortRun a κ q η v (t + 1)).price := by
  have hp (t : ℕ) : prev (fun t => (controlledCohortRun a κ q η v (t + 1)).price) t =
      (controlledCohortRun a κ q η v t).price := by cases t <;> rfl
  have hy (i : Fin K) (t : ℕ) : prev (fun t => (controlledCohortRun a κ q η v (t + 1)).memory i) t =
      (controlledCohortRun a κ q η v t).memory i := by cases t <;> rfl
  have h : IsResponse a κ q η v fun t => (controlledCohortRun a κ q η v (t + 1)).price := by
    refine ⟨fun i t => (controlledCohortRun a κ q η v (t + 1)).memory i, fun t => ?_, fun i t => ?_⟩
    · simp only [hp, hy]; rfl
    · rw [hy]; rfl
  exact congrFun ((exists_unique_response a κ q η v).unique hx h) t

/-- **Separation under average power (Theorem S2.3(ii)).** Fix bounds `κ ≤ κ̄`, `|q| ≤ Q`, rates in `[ε, 1-ε]` and a
common Schur margin `μ`. There is `C > 0`, fixed by these bounds, such that for every pair in this family (one group
of activity `q` at rate `η̄`; two groups of activity `q/2` at `η̄ ± δ`), every horizon `T`, every deterministic
probe of average power at most `P`, every noise variance and every test, possibly randomized, whose two error
probabilities are at most `α ∈ (0, 1/4)`: `T ≥ 4σ²(1-2α)²/(C² P δ⁴)`. -/
theorem separation_average_power (κmax Q ε μ : ℝ) (hκmax : 0 < κmax) (hQ : 0 ≤ Q) (hε : 0 < ε) (hμ : 0 < μ) :
    ∃ C > 0, ∀ a κ q ηbar δ : ℝ, 0 < κ → κ ≤ κmax → |q| ≤ Q → 0 < δ → ε ≤ ηbar - δ → ηbar + δ ≤ 1 - ε →
      SchurMargin a κ ![q] ![ηbar] μ → SchurMargin a κ ![q / 2, q / 2] ![ηbar - δ, ηbar + δ] μ →
      ∀ (T : ℕ) (v x₀ x₁ : ℕ → ℝ) (P : ℝ), (1 / (T : ℝ)) * ∑ t ∈ range T, v t ^ 2 ≤ P →
      IsResponse a κ ![q] ![ηbar] v x₀ → IsResponse a κ ![q / 2, q / 2] ![ηbar - δ, ηbar + δ] v x₁ →
      ∀ σ2 : ℝ≥0, σ2 ≠ 0 → ∀ φ : (Fin T → ℝ) → ℝ, Measurable φ → (∀ o, φ o ∈ Set.Icc (0 : ℝ) 1) →
      ∀ α ∈ Set.Ioo (0 : ℝ) (1 / 4), ∫ o, φ o ∂(noisyRecord T x₀ σ2) ≤ α →
      ∫ o, (1 - φ o) ∂(noisyRecord T x₁ σ2) ≤ α →
      4 * (σ2 : ℝ) * (1 - 2 * α) ^ 2 / (C ^ 2 * P * δ ^ 4) ≤ T := by
  have hm : 0 < min μ ε := lt_min hμ hε
  refine ⟨familyConstant κmax Q ε μ, by unfold familyConstant; positivity, ?_⟩
  set C := familyConstant κmax Q ε μ
  intro a κ q ηbar δ hκ hκm hq hδ hlo hhi hS₀ hS₁ T v x₀ x₁ P hP hx₀ hx₁ σ2 hσ φ hφ hφI α hα he₀ he₁
  have hσ0 : (0 : ℝ) < σ2 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hen := p1_conv_energy (fun t => actualCohortImpulse a κ ![q / 2, q / 2] ![ηbar - δ, ηbar + δ] t -
    actualCohortImpulse a κ ![q] ![ηbar] t) v (C * δ ^ 2)
    (response_gap_l1 hκ hκm hq hε hμ hδ.le hlo hhi hS₀ hS₁) T
  have hdiff (t : ℕ) : x₁ t - x₀ t = ∑ u ∈ range (t + 1), v u *
      (actualCohortImpulse a κ ![q / 2, q / 2] ![ηbar - δ, ηbar + δ] (t - u) -
        actualCohortImpulse a κ ![q] ![ηbar] (t - u)) := by
    rw [response_eq_run _ _ _ _ _ _ hx₀, response_eq_run _ _ _ _ _ _ hx₁, actual_reset_price_convolution,
      actual_reset_price_convolution, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ => by rw [mul_sub]
  simp only [← hdiff] at hen
  have hpow : ∑ t ∈ range T, v t ^ 2 ≤ P * T := by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · have hT0 : (0 : ℝ) < T := Nat.cast_pos.2 hT
      rw [one_div, inv_mul_le_iff₀ hT0] at hP
      linarith
  have hkl : klDiv (gaussianRecordLaw T (fun t => x₀ t) σ2) (gaussianRecordLaw T (fun t => x₁ t) σ2) ≤
      ENNReal.ofReal (C ^ 2 * δ ^ 4 * (P * T) / (2 * (σ2 : ℝ))) := by
    rw [gaussian_record_equal_variance_kl _ _ σ2 hσ, Fin.sum_univ_eq_sum_range (fun t => (x₀ t - x₁ t) ^ 2) T]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
    calc ∑ t ∈ range T, (x₀ t - x₁ t) ^ 2 = ∑ t ∈ range T, (x₁ t - x₀ t) ^ 2 := sum_congr rfl fun t _ => by ring
      _ ≤ (C * δ ^ 2) ^ 2 * ∑ t ∈ range T, v t ^ 2 := hen
      _ ≤ (C * δ ^ 2) ^ 2 * (P * T) := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ = C ^ 2 * δ ^ 4 * (P * T) := by ring
  have hmr := measurable_recordVec T
  have hlaw (x : ℕ → ℝ) : noisyRecord T x σ2 = (gaussianRecordLaw T (fun t => x t) σ2).map (recordVec T) :=
    (map_recordVec T _ σ2).symm
  rw [hlaw, integral_map hmr.aemeasurable hφ.aestronglyMeasurable] at he₀
  have h1φ : Measurable fun o => 1 - φ o := measurable_const.sub hφ
  rw [hlaw, integral_map hmr.aemeasurable h1φ.aestronglyMeasurable] at he₁
  have hlow := (Paper1Revision53b.kl_lower_bound_randomized_test _ _ (φ ∘ recordVec T) (hφ.comp hmr)
    (fun o => (hφI _).1) (fun o => (hφI _).2) α α (by linarith [hα.2]) he₀ he₁).trans hkl
  have hpos : 0 < 2 * (1 - α - α) ^ 2 := by
    have : 0 < 1 - α - α := by linarith [hα.2]
    positivity
  have hfin : 2 * (1 - α - α) ^ 2 ≤ C ^ 2 * δ ^ 4 * (P * T) / (2 * (σ2 : ℝ)) := by
    rcases ENNReal.ofReal_le_ofReal_iff'.1 hlow with h | h
    · exact h
    · exact absurd h (not_le.2 hpos)
  rw [le_div_iff₀ (by positivity)] at hfin
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  rcases le_or_gt (C ^ 2 * P * δ ^ 4) 0 with h | h
  · exact (div_nonpos_of_nonneg_of_nonpos (by positivity) h).trans hT
  · rw [div_le_iff₀ h]
    nlinarith

/-! ## The equal split is needed -/

theorem gaussian_tail_four (m : ℝ) : (gaussianReal m 1).real {x | 4 ≤ |x - m|} ≤ 1 / 16 := by
  have h := meas_ge_le_variance_div_sq (μ := gaussianReal m 1) (X := id) (memLp_id_gaussianReal 2)
    (c := 4) (by norm_num)
  rw [variance_id_gaussianReal] at h
  simp only [id, integral_id_gaussianReal] at h
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (h.trans (ENNReal.ofReal_le_ofReal ?_))
  norm_num

theorem noisyRecord_eval_le (x : ℕ → ℝ) (A : Set ℝ) (hA : MeasurableSet A) (h : A ⊆ {y | 4 ≤ |y - x 1|}) :
    (noisyRecord 2 x 1).real {o | o 1 ∈ A} ≤ 1 / 16 := by
  have hp := measurePreserving_eval (fun t : Fin 2 => gaussianReal (x t) 1) 1
  have e : (noisyRecord 2 x 1).real {o | o 1 ∈ A} = (gaussianReal (x 1) 1).real A := by
    rw [measureReal_def, measureReal_def]
    exact congrArg _ (hp.measure_preimage hA.nullMeasurableSet)
  rw [e]
  exact (measureReal_mono h).trans (gaussian_tail_four (x 1))

/-- **The split must be equal.** The printed text says that the two groups have the same total weight as the single
group. If the total activity `1/4` is split as `1/16` and `3/16`, no constant works: for every `C > 0` there are a
spacing `δ`, a probe of average power `P` and a test on two observations, with both errors at most `1/8` and `σ = 1`,
that violates the bound, in a family with a common Schur margin and rates in `[3/8, 5/8]`. -/
theorem unequal_split_fails (C : ℝ) (hC : 0 < C) : ∃ δ ∈ Set.Ioc (0 : ℝ) (1 / 8),
    SchurMargin 0 1 ![1 / 4] ![1 / 2] (9 / 32) ∧
    SchurMargin 0 1 ![1 / 16, 3 / 16] ![1 / 2 - δ, 1 / 2 + δ] (9 / 32) ∧
    ∃ (v x₀ x₁ : ℕ → ℝ) (P : ℝ) (φ : (Fin 2 → ℝ) → ℝ), (1 / (2 : ℕ) : ℝ) * ∑ t ∈ range 2, v t ^ 2 ≤ P ∧
      IsResponse 0 1 ![1 / 4] ![1 / 2] v x₀ ∧ IsResponse 0 1 ![1 / 16, 3 / 16] ![1 / 2 - δ, 1 / 2 + δ] v x₁ ∧
      Measurable φ ∧ (∀ o, φ o ∈ Set.Icc (0 : ℝ) 1) ∧ ∫ o, φ o ∂(noisyRecord 2 x₀ 1) ≤ 1 / 8 ∧
      ∫ o, (1 - φ o) ∂(noisyRecord 2 x₁ 1) ≤ 1 / 8 ∧
      ¬ 4 * ((1 : ℝ≥0) : ℝ) * (1 - 2 * (1 / 8)) ^ 2 / (C ^ 2 * P * δ ^ 4) ≤ ((2 : ℕ) : ℝ) := by
  set δ : ℝ := min (1 / 8) (1 / (64 * C))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 8 := min_le_left _ _
  have hδC : C * δ ≤ 1 / 64 := by
    have : δ ≤ 1 / (64 * C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨δ, ⟨hδ0, hδ1⟩, ?_, ?_, ?_⟩
  · have := positive_margin 0 1 (1 / 4) (3 / 8) ![1 / 4] ![1 / 2] le_rfl zero_le_one
      (fun i => by fin_cases i; norm_num) (by norm_num) (by norm_num)
      (fun i => by fin_cases i; constructor <;> norm_num) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  · have := positive_margin 0 1 (1 / 4) (3 / 8) ![1 / 16, 3 / 16] ![1 / 2 - δ, 1 / 2 + δ] le_rfl zero_le_one
      (fun i => by fin_cases i <;> norm_num) (by norm_num) (by norm_num)
      (fun i => by
        fin_cases i
        · exact ⟨by show (3 : ℝ) / 8 ≤ 1 / 2 - δ; linarith, by show 1 / 2 - δ ≤ (1 : ℝ); linarith⟩
        · exact ⟨by show (3 : ℝ) / 8 ≤ 1 / 2 + δ; linarith, by show 1 / 2 + δ ≤ (1 : ℝ); linarith⟩)
      (by rw [Fin.sum_univ_two]; norm_num) (by norm_num)
    convert this using 1; norm_num
  set v : ℕ → ℝ := fun t => if t = 0 then 64 / δ else 0
  obtain ⟨x₀, hx₀, -⟩ := exists_unique_response 0 1 ![(1 : ℝ) / 4] ![1 / 2] v
  obtain ⟨x₁, hx₁, -⟩ := exists_unique_response 0 1 ![(1 : ℝ) / 16, 3 / 16] ![1 / 2 - δ, 1 / 2 + δ] v
  have h0 := (isResponse_iff_kernelLoop _ _ _ _ _ _).1 hx₀
  have h1 := (isResponse_iff_kernelLoop _ _ _ _ _ _).1 hx₁
  have e00 : x₀ 0 = 64 / δ := by rw [h0 0]; simp [v, prev]
  have e10 : x₁ 0 = 64 / δ := by rw [h1 0]; simp [v, prev]
  have e01 : x₀ 1 = 8 / δ := by
    rw [h0 1]
    simp only [v, prev, sum_range_one, e00, econKernel, eqKernel, weight, rate, Fin.sum_univ_one,
      Matrix.cons_val_zero, pow_zero, Nat.sub_self]
    norm_num; ring
  have e11 : x₁ 1 = 8 / δ + 8 := by
    rw [h1 1]
    simp only [v, prev, sum_range_one, e10, econKernel, eqKernel, weight, rate, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, Nat.sub_self]
    field_simp; norm_num; ring
  set A : Set ℝ := Set.Ioi (8 / δ + 4)
  have hA : MeasurableSet A := measurableSet_Ioi
  have hev : Measurable fun o : Fin 2 → ℝ => o 1 := measurable_pi_apply 1
  have hAo : MeasurableSet {o : Fin 2 → ℝ | o 1 ∈ A} := hev hA
  refine ⟨v, x₀, x₁, 2048 / δ ^ 2, {o : Fin 2 → ℝ | o 1 ∈ A}.indicator fun _ => 1, ?_, hx₀, hx₁,
    measurable_const.indicator hAo, fun o => ?_, ?_, ?_, ?_⟩
  · refine le_of_eq ?_
    rw [sum_range_succ, sum_range_one]
    simp only [v]
    norm_num
    field_simp; norm_num
  · by_cases h : o ∈ {o : Fin 2 → ℝ | o 1 ∈ A}
    · rw [Set.indicator_of_mem h]; exact ⟨zero_le_one, le_rfl⟩
    · rw [Set.indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩
  · rw [integral_indicator_const _ hAo, smul_eq_mul, mul_one]
    refine (noisyRecord_eval_le x₀ A hA fun y hy => ?_).trans (by norm_num)
    have hy' : 8 / δ + 4 < y := hy
    show 4 ≤ |y - x₀ 1|
    rw [e01]
    exact le_trans (by linarith) (le_abs_self _)
  · have e : (fun o : Fin 2 → ℝ => 1 - {o : Fin 2 → ℝ | o 1 ∈ A}.indicator (fun _ => (1 : ℝ)) o) =
        {o : Fin 2 → ℝ | o 1 ∈ Aᶜ}.indicator fun _ => 1 := by
      funext o
      by_cases h : o 1 ∈ A
      · rw [Set.indicator_of_mem (show o ∈ {o : Fin 2 → ℝ | o 1 ∈ A} from h),
          Set.indicator_of_notMem (show o ∉ {o : Fin 2 → ℝ | o 1 ∈ Aᶜ} from fun h' => h' h), sub_self]
      · rw [Set.indicator_of_notMem (show o ∉ {o : Fin 2 → ℝ | o 1 ∈ A} from h),
          Set.indicator_of_mem (show o ∈ {o : Fin 2 → ℝ | o 1 ∈ Aᶜ} from h), sub_zero]
    have hAc : MeasurableSet {o : Fin 2 → ℝ | o 1 ∈ Aᶜ} := hev hA.compl
    rw [e, integral_indicator_const _ hAc, smul_eq_mul, mul_one]
    refine (noisyRecord_eval_le x₁ Aᶜ hA.compl fun y hy => ?_).trans (by norm_num)
    have hy' : y ≤ 8 / δ + 4 := not_lt.1 hy
    show 4 ≤ |y - x₁ 1|
    rw [e11]
    exact le_trans (by linarith) (neg_le_abs _)
  · have e : C ^ 2 * (2048 / δ ^ 2) * δ ^ 4 = 2048 * (C * δ) ^ 2 := by field_simp
    have hCδ : 0 < C * δ := mul_pos hC hδ0
    rw [e, not_le, lt_div_iff₀ (by positivity)]
    have : (C * δ) ^ 2 ≤ (1 / 64) ^ 2 := pow_le_pow_left₀ hCδ.le hδC 2
    push_cast
    nlinarith

end Paper1Revision91
