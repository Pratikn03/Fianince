import PublicationRevision41j
import CurrentProofs.Paper1OpenResolved2
import Mathlib.Analysis.Real.Pi.Wallis

/-!
# Paper 1, Revision 95a2: Gauss and Gauss-Radau rules, Legendre polynomials and the moment gap

* `ExactOn`, `GaussRule`, `RadauRule`: the rules of Supplement Theorem S4.1 and Appendix Section T2, for the uniform
  probability on `[-1, 1]`; `exactOn_integral` writes the integral of the definition as the usual one; `gauss_exists`,
  `radau_exists`; `GaussRule.eq`, `RadauRule.eq`: each rule is unique.
* `leg`: the Legendre polynomials, by their recurrence, with the facts the appendix quotes.
* `appendix_T2_1_gap`, `appendix_T2_1_bounds`: Proposition T2.1.
-/

open Polynomial Finset
open scoped BigOperators

namespace Paper1Revision95A

open CurrentMM

/-- The rule with nodes `s` and weights `ω` integrates every polynomial of degree at most `n` exactly against the
uniform probability on `[-1, 1]`. `polyDefInt p` is the integral of `p` over `[-1, 1]` (`exactOn_integral`). -/
def ExactOn {K : ℕ} (n : ℕ) (s ω : Fin K → ℝ) : Prop :=
  ∀ p : ℝ[X], p.natDegree ≤ n → ∑ i, ω i*p.eval (s i) = polyDefInt p/2

theorem polyDefInt_integral (p : ℝ[X]) : polyDefInt p = ∫ x in (-1:ℝ)..1, p.eval x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (polyAnti p).eval x)
    (fun x _ => by simpa [polyAnti_derivative] using p1_poly_hasDerivAt (polyAnti p) x)
    (p.continuous.intervalIntegrable _ _)]
  rfl

theorem exactOn_integral {K : ℕ} (n : ℕ) (s ω : Fin K → ℝ) :
    ExactOn n s ω ↔ ∀ p : ℝ[X], p.natDegree ≤ n → ∑ i, ω i*p.eval (s i) = 1/2*∫ x in (-1:ℝ)..1, p.eval x := by
  unfold ExactOn
  simp only [polyDefInt_integral, div_eq_inv_mul, mul_one]

/-- The `K`-point Gauss rule: increasing nodes in `[-1, 1]`, exact through degree `2K - 1`. -/
structure GaussRule (K : ℕ) (s ω : Fin K → ℝ) : Prop where
  mono : StrictMono s
  exact : ExactOn (2*K-1) s ω

/-- The `K`-point Gauss-Radau rule with the fixed node `-1`: increasing nodes, exact through degree `2K - 2`. -/
structure RadauRule (K : ℕ) (s ω : Fin K → ℝ) : Prop where
  mono : StrictMono s
  node : ∃ i, s i = -1
  exact : ExactOn (2*K-2) s ω

section Legendre

/-- Legendre polynomials. -/
noncomputable def leg : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n+2 => C (1/((n:ℝ)+2))*((2*(n:ℝ[X])+3)*X*leg (n+1)-((n:ℝ[X])+1)*leg n)

theorem leg_rec (n : ℕ) : ((n:ℝ[X])+2)*leg (n+2) = (2*(n:ℝ[X])+3)*X*leg (n+1)-((n:ℝ[X])+1)*leg n := by
  have h1 : ((n:ℝ[X])+2)*C (1/((n:ℝ)+2)) = 1 := by
    have h2 : ((n:ℝ[X])+2) = C ((n:ℝ)+2) := by simp [map_ofNat]
    rw [h2, ← C_mul, mul_one_div, div_self (by positivity), C_1]
  rw [leg, ← mul_assoc, h1, one_mul]

theorem cast_add_ne (n k : ℕ) (hk : 0 < k) : ((n:ℝ[X])+(k:ℝ[X])) ≠ 0 := by
  rw [← Nat.cast_add]; exact Nat.cast_ne_zero.mpr (by omega)

/-- The two first-order relations between consecutive Legendre polynomials. -/
theorem leg_deriv (n : ℕ) :
    (1-X^2)*(leg (n+1)).derivative = ((n:ℝ[X])+1)*(leg n-X*leg (n+1)) ∧
    (1-X^2)*(leg n).derivative = ((n:ℝ[X])+1)*(X*leg n-leg (n+1)) := by
  induction n with
  | zero =>
    constructor
    · simp [leg]; ring
    · simp [leg]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hr := leg_rec n
    have hne : ((n:ℝ[X])+2) ≠ 0 := by simpa using cast_add_ne n 2 (by norm_num)
    have hd := congrArg derivative hr
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_natCast, derivative_ofNat, derivative_one,
      derivative_X, zero_mul, mul_zero, zero_add, add_zero, mul_one] at hd
    refine ⟨mul_left_cancel₀ hne ?_, ?_⟩
    · push_cast
      linear_combination (1-X^2)*hd+(2*(n:ℝ[X])+3)*X*h1-((n:ℝ[X])+1)*h2+((n:ℝ[X])+2)*X*hr
    · push_cast
      linear_combination h1+hr

/-- Legendre's equation. -/
theorem leg_ode (n : ℕ) : ((1-X^2)*(leg n).derivative).derivative = -((n:ℝ[X])*((n:ℝ[X])+1))*leg n := by
  cases n with
  | zero => simp [leg]
  | succ n =>
    obtain ⟨h1, h2⟩ := leg_deriv n
    have hne : (1-X^2 : ℝ[X]) ≠ 0 := by
      intro h; have := congrArg (eval 0) h; simp at this
    have h3 : (leg n).derivative-X*(leg (n+1)).derivative = -((n:ℝ[X])+1)*leg (n+1) := by
      apply mul_left_cancel₀ hne
      linear_combination h2-X*h1
    rw [h1]
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_natCast, derivative_one, derivative_X]
    push_cast
    linear_combination ((n:ℝ[X])+1)*h3

/-- The leading coefficient of `leg n`. -/
noncomputable def legLead : ℕ → ℝ
  | 0 => 1
  | n+1 => (2*n+1)/(n+1)*legLead n

theorem legLead_pos (n : ℕ) : 0 < legLead n := by
  induction n with
  | zero => simp [legLead]
  | succ n ih => rw [legLead]; positivity

theorem leg_degree (n : ℕ) : (leg n).natDegree = n ∧ (leg n).leadingCoeff = legLead n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [leg, legLead]
  | one => simp [leg, legLead]
  | more n ih0 ih1 =>
    have hx : ((2*(n:ℝ[X])+3)*X*leg (n+1)) = C (2*(n:ℝ)+3)*(X*leg (n+1)) := by
      simp [mul_assoc, map_ofNat]
    have hy : (((n:ℝ[X])+1)*leg n) = C ((n:ℝ)+1)*leg n := by simp
    have hne : leg (n+1) ≠ 0 := by
      intro h; rw [h] at ih1; have := ih1.1; simp at this
    have h1 : (C (2*(n:ℝ)+3)*(X*leg (n+1))).natDegree = n+2 := by
      rw [natDegree_C_mul (by positivity), natDegree_X_mul hne, ih1.1]
    have h2 : (C ((n:ℝ)+1)*leg n).natDegree < (C (2*(n:ℝ)+3)*(X*leg (n+1))).natDegree := by
      rw [h1]; exact (natDegree_C_mul_le _ _).trans_lt (by rw [ih0.1]; omega)
    have h3 : (1/((n:ℝ)+2)) ≠ 0 := by positivity
    constructor
    · rw [leg, hx, hy, natDegree_C_mul h3, natDegree_sub_eq_left_of_natDegree_lt h2, h1]
    · rw [leg, hx, hy, leadingCoeff_mul, leadingCoeff_C,
        leadingCoeff_sub_of_degree_lt (degree_lt_degree h2), leadingCoeff_mul, leadingCoeff_C,
        leadingCoeff_mul, leadingCoeff_X, ih1.2, legLead.eq_2 (n+1)]
      push_cast; field_simp; ring

theorem leg_ne_zero (n : ℕ) : leg n ≠ 0 := by
  intro h; have h1 := (leg_degree n).2; rw [h, leadingCoeff_zero] at h1; exact (legLead_pos n).ne h1

theorem leg_eval_one (n : ℕ) : (leg n).eval 1 = 1 ∧ (leg n).eval (-1) = (-1)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [leg]
  | one => simp [leg]
  | more n ih0 ih1 =>
    have h2 : (n:ℝ)+2 ≠ 0 := by positivity
    constructor
    · have h := congrArg (eval 1) (leg_rec n)
      simp only [eval_mul, eval_add, eval_sub, eval_natCast, eval_ofNat, eval_one, eval_X, ih0.1, ih1.1] at h
      apply mul_left_cancel₀ h2; linarith
    · have h := congrArg (eval (-1)) (leg_rec n)
      simp only [eval_mul, eval_add, eval_sub, eval_natCast, eval_ofNat, eval_one, eval_X, ih0.2, ih1.2] at h
      apply mul_left_cancel₀ h2; rw [h]; ring

theorem legLead_eq (n : ℕ) : legLead n = (Nat.centralBinom n:ℝ)/2^n := by
  induction n with
  | zero => simp [legLead]
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have h' : ((n:ℝ)+1)*(Nat.centralBinom (n+1):ℝ) = 2*(2*n+1)*Nat.centralBinom n := by exact_mod_cast h
    rw [legLead, ih, pow_succ]
    have : (Nat.centralBinom (n+1):ℝ) = 2*(2*n+1)*Nat.centralBinom n/((n:ℝ)+1) := by
      rw [eq_div_iff (by positivity)]; linarith
    rw [this]; field_simp

/-- The Legendre operator is symmetric. -/
theorem legOp_symm (p q : ℝ[X]) : polyDefInt (((1-X^2)*p.derivative).derivative*q) =
    polyDefInt (p*((1-X^2)*q.derivative).derivative) := by
  have h1 := polyDefInt_parts q ((1-X^2)*p.derivative)
  have h2 := polyDefInt_parts p ((1-X^2)*q.derivative)
  simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, one_pow, sub_self, zero_mul, mul_zero, even_two,
    Even.neg_pow, zero_sub] at h1 h2
  rw [mul_comm _ q, h1, h2]
  congr 2; ring

theorem leg_orth_pow (n : ℕ) : ∀ k < n, polyDefInt (leg n*X^k) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hs := legOp_symm (leg n) (X^k)
    rw [leg_ode, show -((n:ℝ[X])*((n:ℝ[X])+1))*leg n*X^k = C (-((n:ℝ)*(n+1)))*(leg n*X^k) by simp; ring,
      polyDefInt_C_mul] at hs
    rcases k with _ | _ | k
    · simp only [pow_zero, derivative_one, mul_zero, derivative_zero] at hs ⊢
      rw [show polyDefInt 0 = 0 by simpa using polyDefInt_C_mul 0 0] at hs
      have : (0:ℝ) < n := by exact_mod_cast hk
      exact (mul_eq_zero.mp hs).resolve_left (by nlinarith)
    · have e : leg n*((1-X^2)*(X^(0+1) : ℝ[X]).derivative).derivative = C (-2)*(leg n*X^(0+1)) := by
        simp only [zero_add, pow_one, derivative_X, mul_one, derivative_sub, derivative_one, derivative_X_pow,
          Nat.cast_ofNat, Nat.add_one_sub_one, C_neg, map_ofNat]
        ring
      rw [e, polyDefInt_C_mul] at hs
      have : (2:ℝ) ≤ n := by exact_mod_cast hk
      have h3 : ((n:ℝ)*(n+1)-2)*polyDefInt (leg n*X^(0+1)) = 0 := by linarith
      exact (mul_eq_zero.mp h3).resolve_left (by nlinarith)
    · have e : leg n*((1-X^2)*(X^(k+1+1) : ℝ[X]).derivative).derivative =
          C (((k:ℝ)+2)*(k+1))*(leg n*X^k)-C (((k:ℝ)+2)*(k+3))*(leg n*X^(k+1+1)) := by
        simp only [derivative_X_pow, derivative_mul, derivative_sub, derivative_one, derivative_natCast,
          Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one, C_mul, C_add, C_1, map_ofNat, map_natCast,
          Nat.cast_ofNat, derivative_add]
        ring
      rw [e, polyDefInt_sub, polyDefInt_C_mul, polyDefInt_C_mul, ih k (by omega) (by omega)] at hs
      have h3 : (k:ℝ)+3 ≤ n := by exact_mod_cast hk
      have h4 : ((n:ℝ)*(n+1)-(k+2)*(k+3))*polyDefInt (leg n*X^(k+1+1)) = 0 := by linarith
      exact (mul_eq_zero.mp h4).resolve_left (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; nlinarith)

theorem leg_orth (n : ℕ) (q : ℝ[X]) (hq : q.degree < n) : polyDefInt (leg n*q) = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simpa using polyDefInt_C_mul 0 0
  have hd : q.natDegree < n := by rwa [natDegree_lt_iff_degree_lt hq0]
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow, Finset.mul_sum, polyDefInt_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [show leg n*(C (q.coeff k)*X^k) = C (q.coeff k)*(leg n*X^k) by ring, polyDefInt_C_mul,
    leg_orth_pow n k (by rw [Finset.mem_range] at hk; omega), mul_zero]

theorem leg_deg (n : ℕ) : (leg n).degree = n := by
  rw [degree_eq_natDegree (leg_ne_zero n), (leg_degree n).1]

theorem leg_norm (n : ℕ) : polyDefInt (leg n*leg n) = 2/(2*n+1) := by
  induction n with
  | zero => simp [leg, polyDefInt_one]
  | succ n ih =>
    have h1 : 0 = (2*(n:ℝ)+3)*polyDefInt (X*leg n*leg (n+1))-((n:ℝ)+1)*polyDefInt (leg n*leg n) := by
      have h : polyDefInt (((n:ℝ[X])+2)*leg (n+2)*leg n) =
          polyDefInt (((2*(n:ℝ[X])+3)*X*leg (n+1)-((n:ℝ[X])+1)*leg n)*leg n) := by rw [leg_rec n]
      rw [show ((n:ℝ[X])+2)*leg (n+2)*leg n = C ((n:ℝ)+2)*(leg (n+2)*leg n) by simp [map_ofNat]; ring,
        show ((2*(n:ℝ[X])+3)*X*leg (n+1)-((n:ℝ[X])+1)*leg n)*leg n =
          C (2*(n:ℝ)+3)*(X*leg n*leg (n+1))-C ((n:ℝ)+1)*(leg n*leg n) by simp [map_ofNat]; ring,
        polyDefInt_sub, polyDefInt_C_mul, polyDefInt_C_mul, polyDefInt_C_mul,
        leg_orth (n+2) (leg n) (by rw [leg_deg]; exact_mod_cast (by omega : n < n+2)), mul_zero] at h
      exact h
    have h2 : ((n:ℝ)+1)*polyDefInt (leg (n+1)*leg (n+1)) = (2*n+1)*polyDefInt (X*leg n*leg (n+1)) := by
      cases n with
      | zero => simp [leg]
      | succ k =>
        have h : polyDefInt (((k:ℝ[X])+2)*leg (k+2)*leg (k+2)) =
            polyDefInt (((2*(k:ℝ[X])+3)*X*leg (k+1)-((k:ℝ[X])+1)*leg k)*leg (k+2)) := by rw [leg_rec k]
        rw [show ((k:ℝ[X])+2)*leg (k+2)*leg (k+2) = C ((k:ℝ)+2)*(leg (k+2)*leg (k+2)) by simp [map_ofNat]; ring,
          show ((2*(k:ℝ[X])+3)*X*leg (k+1)-((k:ℝ[X])+1)*leg k)*leg (k+2) =
            C (2*(k:ℝ)+3)*(X*leg (k+1)*leg (k+2))-C ((k:ℝ)+1)*(leg (k+2)*leg k) by simp [map_ofNat]; ring,
          polyDefInt_sub, polyDefInt_C_mul, polyDefInt_C_mul, polyDefInt_C_mul,
          leg_orth (k+2) (leg k) (by rw [leg_deg]; exact_mod_cast (by omega : k < k+2)), mul_zero, sub_zero] at h
        push_cast
        rw [show (k:ℝ)+1+1 = k+2 by ring, show 2*((k:ℝ)+1)+1 = 2*k+3 by ring]; exact h
    rw [ih] at h1
    have h3 : polyDefInt (X*leg n*leg (n+1)) = ((n:ℝ)+1)*(2/(2*n+1))/(2*n+3) := by
      rw [eq_div_iff (by positivity)]; linarith
    rw [h3] at h2
    have h4 : (n:ℝ)+1 ≠ 0 := by positivity
    apply mul_left_cancel₀ h4; rw [h2]; push_cast; field_simp; ring

end Legendre

section Rules

variable {K : ℕ}

/-- The monic polynomial with the nodes as roots. -/
noncomputable def nodePoly (s : Fin K → ℝ) : ℝ[X] := ∏ i, (X-C (s i))

theorem nodePoly_monic (s : Fin K → ℝ) : (nodePoly s).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (s i)

theorem nodePoly_natDegree (s : Fin K → ℝ) : (nodePoly s).natDegree = K := by
  rw [nodePoly, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (s i)]; simp

theorem nodePoly_eval (s : Fin K → ℝ) (x : ℝ) : (nodePoly s).eval x = 0 ↔ ∃ i, s i = x := by
  rw [nodePoly, eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero]
  exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩

/-- The node polynomial of an exact rule is orthogonal to the low degrees. -/
theorem nodePoly_orth {n : ℕ} {s ω : Fin K → ℝ} (h : ExactOn n s ω) (q : ℝ[X]) (hq : K+q.natDegree ≤ n) :
    polyDefInt (nodePoly s*q) = 0 := by
  have h1 := h (nodePoly s*q) (natDegree_mul_le.trans (by rw [nodePoly_natDegree]; exact hq))
  rw [Finset.sum_eq_zero fun i _ => by rw [eval_mul, (nodePoly_eval s _).mpr ⟨i, rfl⟩, zero_mul, mul_zero]] at h1
  linarith

theorem orth_self_zero (e : ℝ[X]) (h : polyDefInt (e*e) = 0) : e = 0 := by
  by_contra hne
  have := polyDefInt_sq_pos e hne
  rw [pow_two, h] at this; exact lt_irrefl _ this

theorem lead_cancel (s : Fin K → ℝ) : (leg K-C (legLead K)*nodePoly s).degree < K := by
  have h1 : (C (legLead K)*nodePoly s).degree = K := by
    rw [degree_C_mul (legLead_pos K).ne', degree_eq_natDegree (nodePoly_monic s).ne_zero, nodePoly_natDegree]
  have := degree_sub_lt_left ((leg_deg K).trans h1.symm) (leg_ne_zero K) (by
    rw [(leg_degree K).2, leadingCoeff_mul, leadingCoeff_C, (nodePoly_monic s).leadingCoeff, mul_one])
  rwa [leg_deg] at this

/-- The nodes of the Gauss rule are the zeros of the Legendre polynomial. -/
theorem GaussRule.node_poly (hK : 1 ≤ K) {s ω : Fin K → ℝ} (h : GaussRule K s ω) : leg K = C (legLead K)*nodePoly s :=
    by
  set e := leg K-C (legLead K)*nodePoly s with he
  have hd := lead_cancel s
  rw [← he] at hd
  suffices e = 0 from sub_eq_zero.mp this
  rcases eq_or_ne e 0 with h0 | h0
  · exact h0
  have hd' : e.natDegree < K := by rwa [natDegree_lt_iff_degree_lt h0]
  apply orth_self_zero
  have h1 : e*e = leg K*e-C (legLead K)*(nodePoly s*e) := by rw [he]; ring
  rw [h1, polyDefInt_sub, polyDefInt_C_mul, leg_orth K e hd, nodePoly_orth h.exact e (by omega)]; ring

/-- The nodes of the Gauss-Radau rule are the zeros of the sum of two consecutive Legendre polynomials. -/
theorem RadauRule.node_poly {k : ℕ} {s ω : Fin (k+1) → ℝ} (h : RadauRule (k+1) s ω) :
    leg (k+1)+leg k = C (legLead (k+1))*nodePoly s := by
  set e := leg (k+1)-C (legLead (k+1))*nodePoly s with he
  have hd : e.degree < (k+1:ℕ) := lead_cancel s
  set c := e.coeff k/legLead k with hc
  set f := e-C c*leg k with hf
  have hfd : f.degree < k := by
    rw [degree_lt_iff_coeff_zero]
    intro n hn
    rcases hn.eq_or_lt with rfl | hn
    · have h1 : (leg k).coeff k = legLead k := by rw [← (leg_degree k).2, leadingCoeff, (leg_degree k).1]
      rw [hf, coeff_sub, coeff_C_mul, h1, hc, div_mul_cancel₀ _ (legLead_pos k).ne', sub_self]
    · rw [hf, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := leg k) (by rw [(leg_degree k).1]; exact hn),
        mul_zero, sub_zero]
      exact (degree_lt_iff_coeff_zero _ _).mp hd n (by exact_mod_cast hn)
  have h0 : f = 0 := by
    rcases eq_or_ne f 0 with h0 | h0
    · exact h0
    have hd' : f.natDegree < k := by rwa [natDegree_lt_iff_degree_lt h0]
    apply orth_self_zero
    have h1 : f*f = leg (k+1)*f-C (legLead (k+1))*(nodePoly s*f)-C c*(leg k*f) := by rw [hf, he]; ring
    rw [h1, polyDefInt_sub, polyDefInt_sub, polyDefInt_C_mul, polyDefInt_C_mul, leg_orth (k+1) f (hfd.trans (by
      exact_mod_cast Nat.lt_succ_self k)), leg_orth k f hfd, nodePoly_orth h.exact f (by omega)]
    ring
  have h2 : leg (k+1)-C c*leg k = C (legLead (k+1))*nodePoly s := by
    rw [hf, he] at h0; linear_combination h0
  have h3 := congrArg (eval (-1)) h2
  rw [eval_sub, eval_mul, eval_C, eval_mul, (nodePoly_eval s (-1)).mpr h.node, mul_zero, (leg_eval_one _).2,
    (leg_eval_one _).2, pow_succ] at h3
  have h4 : c = -1 := by
    have : ((-1:ℝ))^k ≠ 0 := by positivity
    apply mul_right_cancel₀ this; linarith
  rw [← h2, h4]; simp

/-- Each rule is determined by its node polynomial. -/
theorem rule_unique {n : ℕ} (hn : K-1 ≤ n) {s ω s' ω' : Fin K → ℝ} (hs : StrictMono s) (hs' : StrictMono s')
    (h : ExactOn n s ω) (h' : ExactOn n s' ω') (hp : nodePoly s = nodePoly s') : s = s' ∧ ω = ω' := by
  have hmem (x : ℝ) : x ∈ Set.range s ↔ x ∈ Set.range s' := by
    simp only [Set.mem_range, ← nodePoly_eval, hp]
  have hss : s = s' := (StrictMono.range_inj_of_wellFoundedLT hs hs').mp (Set.ext hmem)
  subst hss
  refine ⟨rfl, funext fun i => ?_⟩
  have hi := i.pos
  have hd := (lagrangeBasis_natDegree_le (by omega) s i).trans hn
  have e (v : Fin K → ℝ) : ∑ j, v j*(lagrangeBasis s i).eval (s j) = v i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [lagrangeBasis_eval_other s i j hj, mul_zero]) (by simp),
      lagrangeBasis_eval_same s hs.injective i, mul_one]
  rw [← e ω, ← e ω', h _ hd, h' _ hd]

/-- The Gauss rule is unique. -/
theorem GaussRule.eq (hK : 1 ≤ K) {s ω s' ω' : Fin K → ℝ} (h : GaussRule K s ω) (h' : GaussRule K s' ω') :
    s = s' ∧ ω = ω' := by
  have hp := (h.node_poly hK).symm.trans (h'.node_poly hK)
  exact rule_unique (by omega) h.mono h'.mono h.exact h'.exact
    (mul_left_cancel₀ (by simpa using (legLead_pos K).ne') hp)

/-- The Gauss-Radau rule is unique. -/
theorem RadauRule.eq {s ω s' ω' : Fin K → ℝ} (hK : 1 ≤ K) (h : RadauRule K s ω) (h' : RadauRule K s' ω') :
    s = s' ∧ ω = ω' := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k+1 := ⟨K-1, by omega⟩
  have hp := h.node_poly.symm.trans h'.node_poly
  exact rule_unique (by omega) h.mono h'.mono h.exact h'.exact
    (mul_left_cancel₀ (by simpa using (legLead_pos (k+1)).ne') hp)

/-- The Gauss rule exists; its nodes lie in `(-1, 1)` and its weights are positive with sum one. -/
theorem gauss_exists (K : ℕ) (hK : 2 ≤ K) :
    ∃ s ω : Fin K → ℝ, GaussRule K s ω ∧ (∀ i, -1 < s i ∧ s i < 1) ∧ (∀ i, 0 < ω i) ∧ ∑ i, ω i = 1 := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := Paper1Revision41.gauss_rule K hK
  exact ⟨s, _, ⟨h1, h3⟩, h2, h5, h4⟩

/-- The Gauss-Radau rule exists; its nodes lie in `[-1, 1)`, its weights are positive with sum one, and the endpoint
weight is `1/K²`. -/
theorem radau_exists (K : ℕ) (hK : 2 ≤ K) :
    ∃ s ω : Fin K → ℝ, RadauRule K s ω ∧ s ⟨0, by omega⟩ = -1 ∧ (∀ i, |s i| ≤ 1) ∧ (∀ i, s i < 1) ∧ (∀ i, 0 < ω i) ∧
      ∑ i, ω i = 1 ∧ ω ⟨0, by omega⟩ = 1/(K:ℝ)^2 := by
  obtain ⟨s, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Paper1Revision41.radau_rule K hK
  exact ⟨s, _, ⟨h1, ⟨_, h2⟩, h5⟩, h2, h3, h4, h7, h6, h8⟩

/-- Everything else about the Gauss rule follows from exactness. -/
theorem GaussRule.facts (hK : 2 ≤ K) {s ω : Fin K → ℝ} (h : GaussRule K s ω) :
    (∀ i, -1 < s i ∧ s i < 1) ∧ (∀ i, |s i| ≤ 1) ∧ (∀ i, 0 < ω i) ∧ ∑ i, ω i = 1 := by
  obtain ⟨s', ω', h', h1, h2, h3⟩ := gauss_exists K hK
  obtain ⟨rfl, rfl⟩ := h.eq (by omega) h'
  exact ⟨h1, fun i => abs_le.mpr ⟨(h1 i).1.le, (h1 i).2.le⟩, h2, h3⟩

theorem RadauRule.facts (hK : 2 ≤ K) {s ω : Fin K → ℝ} (h : RadauRule K s ω) :
    s ⟨0, by omega⟩ = -1 ∧ (∀ i, |s i| ≤ 1) ∧ (∀ i, s i < 1) ∧ (∀ i, 0 < ω i) ∧ ∑ i, ω i = 1 ∧
      ω ⟨0, by omega⟩ = 1/(K:ℝ)^2 := by
  obtain ⟨s', ω', h', h1⟩ := radau_exists K hK
  obtain ⟨rfl, rfl⟩ := h.eq (by omega) h'
  exact h1

/-- Two rules exact through degree `n` have equal moments up to order `n`. -/
theorem exact_moments {n : ℕ} {s ω s' ω' : Fin K → ℝ} (h : ExactOn n s ω) (h' : ExactOn n s' ω') (j : ℕ) (hj : j ≤ n) :
    ∑ i, ω i*s i^j = ∑ i, ω' i*s' i^j := by
  have h1 := h (X^j) (by rw [natDegree_X_pow]; exact hj)
  have h2 := h' (X^j) (by rw [natDegree_X_pow]; exact hj)
  simp only [eval_pow, eval_X] at h1 h2
  exact h1.trans h2.symm

/-- The moment gap `g_K` of Proposition T2.1. -/
noncomputable def momentGap (K : ℕ) : ℝ := 4^K/(K*(Nat.centralBinom K:ℝ)^2)

theorem momentGap_pos (hK : 1 ≤ K) : 0 < momentGap K := by
  have h1 : (0:ℝ) < Nat.centralBinom K := by exact_mod_cast Nat.centralBinom_pos K
  have h2 : (0:ℝ) < K := by exact_mod_cast hK
  unfold momentGap; positivity

/-- **Proposition T2.1, the gap.** The moments of the two rules agree up to order `2K - 2`, and those of order `2K - 1`
differ by exactly `g_K = 4^K/(K·binom(2K,K)²)`. -/
theorem appendix_T2_1_gap (hK : 1 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR) :
    (∀ j ≤ 2*K-2, ∑ i, ωG i*sG i^j = ∑ i, ωR i*sR i^j) ∧
    ∑ i, ωG i*sG i^(2*K-1)-∑ i, ωR i*sR i^(2*K-1) = momentGap K := by
  have hG' : ExactOn (2*K-2) sG ωG := fun p hp => hG.exact p (by omega)
  refine ⟨fun j hj => exact_moments hG' hR.exact j hj, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, K = k+1 := ⟨K-1, by omega⟩
  set M : ℝ[X] := C (1/legLead k)*leg k with hM
  have hMm : M.Monic := by
    rw [Monic, hM, leadingCoeff_mul, leadingCoeff_C, (leg_degree k).2, one_div_mul_cancel (legLead_pos k).ne']
  have hMd : M.natDegree = k := by rw [hM, natDegree_C_mul (one_div_ne_zero (legLead_pos k).ne'), (leg_degree k).1]
  have hNM : (nodePoly sR*M).Monic := (nodePoly_monic sR).mul hMm
  have hNd : (nodePoly sR*M).natDegree = 2*(k+1)-1 := by
    rw [(nodePoly_monic sR).natDegree_mul hMm, nodePoly_natDegree, hMd]; omega
  set p : ℝ[X] := X^(2*(k+1)-1)-nodePoly sR*M with hp
  have hpd : p.natDegree ≤ 2*(k+1)-2 := by
    have h1 : p.degree < ((2*(k+1)-1 : ℕ) : WithBot ℕ) := by
      have h2 := degree_sub_lt_left (p := X^(2*(k+1)-1)) (q := nodePoly sR*M)
        (by rw [degree_X_pow, degree_eq_natDegree hNM.ne_zero, hNd]) (pow_ne_zero _ X_ne_zero)
        (by rw [leadingCoeff_X_pow, hNM.leadingCoeff])
      rwa [degree_X_pow] at h2
    rcases eq_or_ne p 0 with h0 | h0
    · rw [h0]; simp
    · rw [← natDegree_lt_iff_degree_lt h0] at h1; omega
  have e1 : ∑ i, ωG i*sG i^(2*(k+1)-1) = ∑ i, ωG i*p.eval (sG i)+∑ i, ωG i*(nodePoly sR*M).eval (sG i) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hp, eval_sub, eval_pow, eval_X]; ring
  have e2 : ∑ i, ωR i*sR i^(2*(k+1)-1) = ∑ i, ωR i*p.eval (sR i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hp, eval_sub, eval_pow, eval_X, eval_mul, (nodePoly_eval sR _).mpr ⟨i, rfl⟩]; ring
  rw [e1, e2, hG' p hpd, hR.exact p hpd, hG.exact _ hNd.le]
  have h3 : nodePoly sR*M = C (1/legLead (k+1)*(1/legLead k))*(leg (k+1)*leg k+leg k*leg k) := by
    have h4 : nodePoly sR = C (1/legLead (k+1))*(leg (k+1)+leg k) := by
      rw [hR.node_poly, ← mul_assoc, ← C_mul, one_div_mul_cancel (legLead_pos (k+1)).ne', C_1, one_mul]
    rw [h4, hM, C_mul]; ring
  rw [h3, polyDefInt_C_mul, polyDefInt_add, leg_orth (k+1) (leg k) (by rw [leg_deg]; exact_mod_cast Nat.lt_succ_self k),
    leg_norm]
  have h5 : legLead (k+1) = (2*k+1)/(k+1)*legLead k := rfl
  have h6 := legLead_eq (k+1)
  have h7 : (Nat.centralBinom (k+1):ℝ) = legLead (k+1)*2^(k+1) := by rw [h6]; field_simp
  have h8 := (legLead_pos k).ne'
  unfold momentGap
  rw [h7, h5, show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
  push_cast
  field_simp
  ring

end Rules

section Wallis

open Filter Topology

/-- `β_m = binom(2m,m)/4^m`. -/
noncomputable def cbeta (m : ℕ) : ℝ := (Nat.centralBinom m:ℝ)/4^m

theorem cbeta_pos (m : ℕ) : 0 < cbeta m := by
  have h1 : (0:ℝ) < Nat.centralBinom m := by exact_mod_cast Nat.centralBinom_pos m
  unfold cbeta; positivity

theorem cbeta_succ (m : ℕ) : cbeta (m+1) = (2*m+1)/(2*m+2)*cbeta m := by
  have h := Nat.succ_mul_centralBinom_succ m
  have h' : ((m:ℝ)+1)*(Nat.centralBinom (m+1):ℝ) = 2*(2*m+1)*Nat.centralBinom m := by exact_mod_cast h
  have : (Nat.centralBinom (m+1):ℝ) = 2*(2*m+1)*Nat.centralBinom m/((m:ℝ)+1) := by
    rw [eq_div_iff (by positivity)]; linarith
  unfold cbeta
  rw [this, pow_succ]; field_simp; ring

theorem cbeta_wallis (m : ℕ) : cbeta m^2*(2*m+1)*Real.Wallis.W m = 1 := by
  induction m with
  | zero => simp [cbeta, Real.Wallis.W]
  | succ m ih =>
    rw [cbeta_succ, Real.Wallis.W_succ]
    push_cast
    calc _ = cbeta m^2*(2*m+1)*Real.Wallis.W m := by field_simp; ring
      _ = 1 := ih

theorem cbeta_limit : Tendsto (fun m : ℕ => cbeta m^2*(2*m+1)) atTop (𝓝 (2/Real.pi)) := by
  have h := Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity)
  rw [inv_div] at h
  refine h.congr fun m => ?_
  rw [inv_eq_one_div, div_eq_iff (Real.Wallis.W_pos m).ne']; exact (cbeta_wallis m).symm

/-- A strictly increasing sequence stays strictly below its limit. -/
theorem lt_of_strict {u : ℕ → ℝ} {N : ℕ} {l : ℝ} (h : ∀ m ≥ N, u m < u (m+1)) (hl : Tendsto u atTop (𝓝 l)) (m : ℕ)
    (hm : N ≤ m) : u m < l := by
  refine (h m hm).trans_le ?_
  have hmono : Monotone fun i => u (m+1+i) := monotone_nat_of_le_succ fun i => (h (m+1+i) (by omega)).le
  have h2 : Tendsto (fun i => u (m+1+i)) atTop (𝓝 l) := hl.comp (tendsto_add_atTop_nat (m+1) |>.congr fun i => by omega)
  simpa using hmono.ge_of_tendsto h2 0

theorem shifted_limit (c d : ℝ) : Tendsto (fun m : ℕ => cbeta m^2*(m+c+d/m)) atTop (𝓝 (1/Real.pi)) := by
  have h1 : Tendsto (fun m : ℕ => (1:ℝ)/m) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun m : ℕ => (1+c*((1:ℝ)/m)+d*((1:ℝ)/m)*((1:ℝ)/m))/(2+(1:ℝ)/m)) atTop
      (𝓝 ((1+c*0+d*0*0)/(2+0))) :=
    ((tendsto_const_nhds.add (h1.const_mul c)).add ((h1.const_mul d).mul h1)).div (tendsto_const_nhds.add h1)
        (by norm_num)
  have h3 := cbeta_limit.mul h2
  rw [show 2/Real.pi*((1+c*0+d*0*0)/(2+0)) = 1/Real.pi by field_simp; ring] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  field_simp

theorem cbeta_lower (m : ℕ) : 1/(Real.pi*(m+1/2)) < cbeta m^2 := by
  have h1 : Real.Wallis.W m < Real.pi/2 := lt_of_strict (N := 0) (fun k _ => by
    rw [Real.Wallis.W_succ]
    have : (1:ℝ) < (2*k+2)/(2*k+1)*((2*k+2)/(2*k+3)) := by
      rw [div_mul_div_comm, lt_div_iff₀ (by positivity)]; nlinarith
    nlinarith [Real.Wallis.W_pos k]) Real.Wallis.tendsto_W_nhds_pi_div_two m (Nat.zero_le _)
  have h2 := cbeta_wallis m
  have h3 : 0 < cbeta m^2*(2*m+1) := by have := cbeta_pos m; positivity
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left h1 h3]

theorem cbeta_upper (m : ℕ) : cbeta m^2 < 1/(Real.pi*(m+1/4)) := by
  have h1 : cbeta m^2*(m+1/4) < 1/Real.pi := lt_of_strict (u := fun m : ℕ => cbeta m^2*(m+1/4)) (N := 0) (fun k _ => by
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have h := p1_centralbinom_q_step k hk
    have hb := pow_pos (cbeta_pos k) 2
    rw [cbeta_succ]; push_cast
    rw [mul_pow, div_pow, show ((2*(k:ℝ)+1)^2/(2*k+2)^2*cbeta k^2)*((k:ℝ)+1+1/4) =
      cbeta k^2*((2*k+1)^2*(4*k+5)/(4*(2*k+2)^2)) by field_simp; ring]
    refine mul_lt_mul_of_pos_left ?_ hb
    rw [lt_div_iff₀ (by positivity)]; linarith) (by simpa using shifted_limit (1/4) 0) m (Nat.zero_le _)
  rw [lt_div_iff₀ (by positivity)]
  have := mul_lt_mul_of_pos_left h1 Real.pi_pos
  rw [mul_one_div, div_self Real.pi_pos.ne'] at this
  linarith

theorem cbeta_lower_fine (m : ℕ) (hm : 1 ≤ m) : 1/(Real.pi*(m+1/4+1/(32*m))) < cbeta m^2 := by
  have h1 : -(cbeta m^2*(m+1/4+1/32/m)) < -(1/Real.pi) :=
    lt_of_strict (u := fun m : ℕ => -(cbeta m^2*(m+1/4+1/32/m))) (N := 1) (fun k hk => by
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      have h := p1_centralbinom_r_step k hk'
      have hb := pow_pos (cbeta_pos k) 2
      rw [cbeta_succ]; push_cast
      rw [neg_lt_neg_iff, mul_pow, div_pow, show ((2*(k:ℝ)+1)^2/(2*k+2)^2*cbeta k^2)*((k:ℝ)+1+1/4+1/32/(k+1)) =
        cbeta k^2*((2*k+1)^2*((k+5/4)*(32*(k+1))+1)/((2*k+2)^2*(32*(k+1)))) by field_simp; ring]
      refine mul_lt_mul_of_pos_left ?_ hb
      rw [show (k:ℝ)+1/4+1/32/k = ((k+1/4)*(32*k)+1)/(32*k) by field_simp, div_lt_div_iff₀ (by positivity)
          (by positivity)]
      nlinarith) (shifted_limit (1/4) (1/32)).neg m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_lt_iff₀ (by positivity)]
  have := mul_lt_mul_of_pos_left (neg_lt_neg_iff.mp h1) Real.pi_pos
  rw [mul_one_div, div_self Real.pi_pos.ne', show (1:ℝ)/32/m = 1/(32*m) by rw [div_div]] at this
  linarith

/-- **Proposition T2.1, the bounds.** -/
theorem appendix_T2_1_bounds (K : ℕ) (hK : 1 ≤ K) :
    Real.pi/4^K*(1+1/(4*K)) < momentGap K ∧ momentGap K < Real.pi/4^K*(1+1/(2*K)) := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have h1 := cbeta_lower K
  have h2 := cbeta_upper K
  have hb := pow_pos (cbeta_pos K) 2
  have hpi := Real.pi_pos
  have e : momentGap K = 1/(4^K*(K*cbeta K^2)) := by
    have h1 : (0:ℝ) < Nat.centralBinom K := by exact_mod_cast Nat.centralBinom_pos K
    unfold momentGap cbeta
    field_simp
  rw [div_lt_iff₀ (by positivity)] at h1
  rw [lt_div_iff₀ (by positivity)] at h2
  rw [e]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    calc _ = cbeta K^2*(Real.pi*(K+1/4)) := by field_simp
      _ < 1 := h2
  · rw [div_lt_iff₀ (by positivity)]
    calc _ < cbeta K^2*(Real.pi*(K+1/2)) := h1
      _ = _ := by field_simp

end Wallis

end Paper1Revision95A
