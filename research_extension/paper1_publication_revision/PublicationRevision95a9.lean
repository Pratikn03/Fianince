import PublicationRevision95a7
import PublicationRevision95a8

/-!
# Paper 1, Revision 95a9: Proposition T2.2, Supplement Theorem S4.1 and the minimax rate of Theorem S4.2
-/

open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95A

open Paper1Revision40 Paper1Revision41 Paper1Revision48 CurrentMM

section MaxWeight

variable {K : ℕ}

/-- The largest weight of a rule. -/
noncomputable def largest (hK : 2 ≤ K) (ω : Fin K → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ ω

theorem le_largest (hK : 2 ≤ K) (ω : Fin K → ℝ) (i : Fin K) : ω i ≤ largest hK ω := Finset.le_sup' ω (Finset.mem_univ i)

theorem largest_mem (hK : 2 ≤ K) (ω : Fin K → ℝ) : ∃ i, largest hK ω = ω i := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      : (Finset.univ : Finset (Fin K)).Nonempty) ω
  exact ⟨i, h⟩

theorem largest_le (hK : 2 ≤ K) {ω : Fin K → ℝ} {c : ℝ} (h : ∀ i, ω i ≤ c) : largest hK ω ≤ c :=
  Finset.sup'_le _ _ fun i _ => h i

theorem largest_ge_mean (hK : 2 ≤ K) {ω : Fin K → ℝ} (h : ∑ i, ω i = 1) : 1 ≤ K*largest hK ω := by
  calc (1:ℝ) = ∑ i, ω i := h.symm
    _ ≤ ∑ _i : Fin K, largest hK ω := Finset.sum_le_sum fun i _ => le_largest hK ω i
    _ = K*largest hK ω := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The largest Gauss-Radau weight sits at an interior node. -/
theorem largest_radau_interior (hK : 2 ≤ K) {s ω : Fin K → ℝ} (h : RadauRule K s ω) :
    ∃ i, largest hK ω = ω i ∧ s i ∈ Ioo (-1:ℝ) 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h.facts hK
  obtain ⟨i, hi⟩ := largest_mem hK ω
  refine ⟨i, hi, lt_of_le_of_ne (abs_le.mp (h1 i)).1 fun hc => ?_, h2 i⟩
  have hi0 : i = ⟨0, by omega⟩ := h.mono.injective (by rw [h0, ← hc])
  have hm := largest_ge_mean hK h4
  rw [hi, hi0, h5] at hm
  have hK' : (2:ℝ) ≤ K := by exact_mod_cast hK
  rw [mul_one_div, le_div_iff₀ (by positivity)] at hm
  nlinarith

/-- **Proposition T2.2, the inequality.** For every `K ≥ 2` the largest weight of the `K`-point Gauss-Radau rule exceeds
the largest weight of the `K`-point Gauss rule. No computation for particular `K` is used. -/
theorem appendix_T2_2 (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR) :
    largest hK ωG < largest hK ωR := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k+1 := ⟨K-1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hfl := gaussFloor_pos hk
  have hup : largest hK ωG ≤ 1/gaussFloor k := largest_le hK fun i => gauss_weight_le hk hG i
  have key : ∃ u ∈ Ioo (-1:ℝ) 1, (Polynomial.eval u (leg (k+1)))+(Polynomial.eval u (leg k)) = 0 ∧
      LegSys.S ((k:ℝ)+1) (fun x => Polynomial.eval x (leg (k+1))) (fun x => Polynomial.eval x (leg k))
          u < gaussFloor k := by
    rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
    · obtain ⟨-, -, u, h1, -, h2, h3, -⟩ := odd_nodes m (by omega) hm
      exact ⟨u, h1, h2, h3⟩
    · obtain ⟨h0, ⟨u, h1, h2, h3, h4⟩, -⟩ := even_nodes (k := k) (m+1) (by omega) (by omega)
      refine ⟨u, h1, h3, h4.trans_lt ?_⟩
      rw [h0]
      have hb := pow_pos (cbeta_pos (m+1)) 2
      set K : ℝ := (k:ℝ)+1 with hKd
      have hK2 : 2 ≤ K := by have : (1:ℝ) ≤ k := by exact_mod_cast hk
                             linarith
      have hy := LegSys.y_pos h1
      rw [div_lt_iff₀ hy]
      have hz : 1/(2*K) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hexp : Real.exp (1/(2*K)) ≤ 1+1/(2*K)+(1/(2*K))^2 := by
        have h5 := Real.abs_exp_sub_one_sub_id_le (x := 1/(2*K)) (by rw [abs_of_nonneg (by positivity)]; exact hz)
        have := (abs_le.mp h5).2; linarith
      have hpi : Real.pi^2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      have hu2 : u^2 ≤ 10/(16*K^2) := h2.trans (by
        rw [div_pow, show (4*K)^2 = 16*K^2 by ring]; exact div_le_div_of_nonneg_right hpi.le (by positivity))
      have h6 : K^2*(1+1/(2*K)+(1/(2*K))^2) < (K^2+K+1/2)*(1-10/(16*K^2)) := by
        have e1 : K^2*(1+1/(2*K)+(1/(2*K))^2) = K^2+K/2+1/4 := by field_simp; ring
        have e2 : (K^2+K+1/2)*(1-10/(16*K^2)) = K^2+K+1/2-5/8-5/(8*K)-5/(16*K^2) := by field_simp; ring
        have h7 : 5/(8*K) ≤ 5/16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h8 : 5/(16*K^2) ≤ 5/64 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        rw [e1, e2]; linarith
      calc K^2*cbeta (m+1)^2*Real.exp (1/(2*K)) ≤ K^2*cbeta (m+1)^2*(1+1/(2*K)+(1/(2*K))^2) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = cbeta (m+1)^2*(K^2*(1+1/(2*K)+(1/(2*K))^2)) := by ring
        _ < cbeta (m+1)^2*((K^2+K+1/2)*(1-10/(16*K^2))) := mul_lt_mul_of_pos_left h6 hb
        _ ≤ cbeta (m+1)^2*((K^2+K+1/2)*(1-u^2)) := by gcongr
        _ = _ := by ring
  obtain ⟨u, h1, h2, h3⟩ := key
  obtain ⟨i, rfl⟩ := (radau_node_iff hR u).mp h2
  refine hup.trans_lt (lt_of_lt_of_le ?_ (le_largest hK ωR i))
  rw [weight_eq hR.exact i h1]
  have hS : 0 < LegSys.S ((k:ℝ)+1) (fun x => Polynomial.eval x (leg (k+1))) (fun x => Polynomial.eval x (leg k)) (sR i)
      := by
    have := (hR.facts hK).2.2.2.1 i
    rw [weight_eq hR.exact i h1] at this
    exact one_div_pos.mp this
  exact one_div_lt_one_div_of_lt hS h3

theorem inv_ge_of_le {S M : ℝ} (hS : 0 < S) (h : S ≤ M) : 1/M ≤ 1/S := one_div_le_one_div_of_le hS h

theorem pi_sq_lt : Real.pi^2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- From estimates with a common scale `M ≈ π/(2K)` to the difference `π/(4K²)`. -/
theorem asymptotic_core {K M DR DG : ℝ} (hK : 2 ≤ K) (hb : |K*M-Real.pi/2| ≤ Real.pi/2*(1/K))
    (h1 : M*(1/K/2-32*(1/K)^2) ≤ DR-DG) (h2 : DR-DG ≤ M*(1/K/2+32*(1/K)^2)) :
    |DR-DG-Real.pi/(4*K^2)| ≤ 100/K^3 := by
  have hpi0 := Real.pi_pos
  have hpi1 := Real.pi_lt_d2
  have hz1 : 1/K ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hK
  have hz0 : 0 < 1/K := by positivity
  have eK : K = 1/(1/K) := by field_simp
  have e1 : Real.pi/(4*K^2) = Real.pi/4*(1/K)^2 := by field_simp
  have e2 : 100/K^3 = 100*(1/K)^3 := by field_simp
  have eM : M = K*M*(1/K) := by field_simp
  rw [e1, e2]
  rw [eM] at h1 h2
  generalize K*M = b at *
  generalize 1/K = z at *
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  have hz2 : 0 < z^2 := by positivity
  have hz3 : 0 < z^3 := by positivity
  have hbu : b ≤ 3 := by
    have : Real.pi/2*z ≤ Real.pi/2*(1/2) := mul_le_mul_of_nonneg_left hz1 (by positivity)
    linarith
  have p1 : b*z^3 ≤ 3*z^3 := mul_le_mul_of_nonneg_right hbu hz3.le
  have p2 : (b-Real.pi/2)*z^2 ≤ Real.pi/2*z*z^2 := mul_le_mul_of_nonneg_right b2 hz2.le
  have p3 : -(Real.pi/2*z)*z^2 ≤ (b-Real.pi/2)*z^2 := mul_le_mul_of_nonneg_right b1 hz2.le
  have p4 : Real.pi/2*z*z^2 ≤ 2*z^3 := by
    calc Real.pi/2*z*z^2 = Real.pi/2*z^3 := by ring
      _ ≤ 2*z^3 := mul_le_mul_of_nonneg_right (by linarith) hz3.le
  have q1 : b*z*(z/2-32*z^2) = (b-Real.pi/2)*z^2/2+Real.pi/4*z^2-32*(b*z^3) := by ring
  have q2 : b*z*(z/2+32*z^2) = (b-Real.pi/2)*z^2/2+Real.pi/4*z^2+32*(b*z^3) := by ring
  rw [q1] at h1
  rw [q2] at h2
  rw [abs_le]; constructor <;> linarith

/-- The scale `M = 1/(K² β²)` for odd `K = 2m + 1`. -/
theorem odd_scale (m : ℕ) (K : ℝ) (hK : 2 ≤ K) (hKm : K = 2*m+1) :
    |K*(1/(K^2*cbeta m^2))-Real.pi/2| ≤ Real.pi/2*(1/K) := by
  have hpi0 := Real.pi_pos
  have hb := pow_pos (cbeta_pos m) 2
  have h5 := cbeta_lower m
  have h6 := cbeta_upper m
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have e : K*(1/(K^2*cbeta m^2)) = 1/(K*cbeta m^2) := by field_simp
  rw [div_lt_iff₀ (by positivity)] at h5
  rw [lt_div_iff₀ (by positivity)] at h6
  have hz : 0 ≤ Real.pi/2*(1/K) := by positivity
  have u1 : 1/(K*cbeta m^2) ≤ Real.pi/2 := by
    rw [div_le_iff₀ (by positivity), hKm]; linarith
  have u2 : Real.pi/2-Real.pi/2*(1/K) ≤ 1/(K*cbeta m^2) := by
    rw [le_div_iff₀ (by positivity)]
    have e3 : (Real.pi/2-Real.pi/2*(1/K))*(K*cbeta m^2) = cbeta m^2*(Real.pi/2*(K-1)) := by field_simp
    rw [e3, hKm]; nlinarith [mul_pos hb hpi0]
  rw [e, abs_le]; constructor <;> linarith

/-- The scale for even `K = 2m`. -/
theorem even_scale (m : ℕ) (K : ℝ) (hK : 2 ≤ K) (hKm : K = 2*m) :
    |K*(1/(K^2*cbeta m^2))-Real.pi/2| ≤ Real.pi/2*(1/K) := by
  have hpi0 := Real.pi_pos
  have hb := pow_pos (cbeta_pos m) 2
  have h5 := cbeta_lower m
  have h6 := cbeta_upper m
  have e : K*(1/(K^2*cbeta m^2)) = 1/(K*cbeta m^2) := by field_simp
  rw [div_lt_iff₀ (by positivity)] at h5
  rw [lt_div_iff₀ (by positivity)] at h6
  have hz : 0 ≤ Real.pi/2*(1/K) := by positivity
  have u1 : 1/(K*cbeta m^2) ≤ Real.pi/2+Real.pi/2*(1/K) := by
    rw [div_le_iff₀ (by positivity)]
    have e3 : (Real.pi/2+Real.pi/2*(1/K))*(K*cbeta m^2) = cbeta m^2*(Real.pi/2*(K+1)) := by field_simp
    rw [e3, hKm]; linarith
  have u2 : Real.pi/2 ≤ 1/(K*cbeta m^2) := by
    rw [le_div_iff₀ (by positivity), hKm]; nlinarith [mul_pos hb hpi0]
  rw [e, abs_le]; constructor <;> linarith

/-- The size of `1/S` at the Radau node near zero, odd `K`. -/
theorem odd_lower {F K u : ℝ} (hF : 0 < F) (hK : 2 ≤ K) (hu : u^2 ≤ (Real.pi/(2*K))^2) (hy : 0 < 1-u^2) :
    1/F*(1+1/K/2-32*(1/K)^2) ≤ (1-u^2)/(F*Real.exp (-(1/(2*K))+14*(Real.pi/(2*K))^3)) := by
  have hpi0 := Real.pi_pos
  have hpi1 := Real.pi_lt_d2
  have hpi := pi_sq_lt
  have hz1 : 1/K ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hK
  have hz0 : 0 < 1/K := by positivity
  set d := 14*(Real.pi/(2*K))^3 with hd
  have e : (1-u^2)/(F*Real.exp (-(1/(2*K))+d)) = 1/F*((1-u^2)*Real.exp (1/K/2-d)) := by
    rw [show 1/K/2-d = -(-(1/(2*K))+d) by field_simp; ring, Real.exp_neg (-(1/(2*K))+d)]; field_simp
  have e2 : (Real.pi/(2*K))^2 = Real.pi^2/4*(1/K)^2 := by field_simp; norm_num
  have e3 : d = 14/8*(Real.pi^2*Real.pi)*(1/K*(1/K)^2) := by rw [hd]; field_simp; norm_num
  rw [e]
  rw [e2] at hu
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  generalize 1/K = z at *
  have hz2 : 0 ≤ z^2 := sq_nonneg z
  have hd3 : d ≤ 28*z^2 := by
    have h5 : Real.pi^2*Real.pi ≤ 32 := by nlinarith
    have h6 : z*z^2 ≤ 1/2*z^2 := mul_le_mul_of_nonneg_right hz1 hz2
    rw [e3]
    calc 14/8*(Real.pi^2*Real.pi)*(z*z^2) ≤ 14/8*32*(1/2*z^2) :=
          mul_le_mul (by linarith) h6 (by positivity) (by norm_num)
      _ = 28*z^2 := by ring
  have h5 := Real.add_one_le_exp (z/2-d)
  have h6 : 1+z/2-28*z^2 ≤ Real.exp (z/2-d) := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h6 hy.le)
  have h7 : u^2 ≤ 5/2*z^2 := hu.trans (mul_le_mul_of_nonneg_right (by linarith) hz2)
  have h8 : u^2*(1+z/2) ≤ 5/2*z^2*(5/4) := mul_le_mul h7 (by linarith) (by linarith) (by positivity)
  have h9 : 0 ≤ u^2*(28*z^2) := by positivity
  have e4 : (1-u^2)*(1+z/2-28*z^2) = 1+z/2-28*z^2-u^2*(1+z/2)+u^2*(28*z^2) := by ring
  rw [e4]; linarith

/-- The size of `1/S` at the nodes near zero, even `K`: `x = u²` at distance at most `√c z` from zero, exponent `e`. -/
theorem even_lower {F x e : ℝ} (hF : 0 < F) (hx : 0 ≤ 1-x) : 1/F*((1-x)*(1-e)) ≤ (1-x)/(F*Real.exp e) := by
  have h : (1-x)/(F*Real.exp e) = 1/F*((1-x)*Real.exp (-e)) := by rw [Real.exp_neg]; field_simp
  rw [h]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg e) hx) (by positivity)

theorem even_polynomials {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1/2) :
    1/(1+z+z^2/2) ≤ 1-z+z^2 ∧ (1+z/2+z^2)*(1-z+z^2) ≤ 1-z/2+2*z^2 := by
  have h2 : 0 < z^2 := by positivity
  have h3 : 0 < z^3 := by positivity
  have h4 : 0 < z^4 := by positivity
  have h5 : z*z^2 ≤ 1/2*z^2 := mul_le_mul_of_nonneg_right hz1 h2.le
  have h6 : z*z^3 ≤ 1/2*z^3 := mul_le_mul_of_nonneg_right hz1 h3.le
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have : (1-z+z^2)*(1+z+z^2/2) = 1+z^2/2+z^3/2+z^4/2 := by ring
    linarith
  · have : (1+z/2+z^2)*(1-z+z^2) = 1-z/2+3/2*z^2-z^3/2+z^4 := by ring
    have e1 : z^4 = z*z^3 := by ring
    linarith

/-- **Proposition T2.2, the asymptotic difference**, with an explicit constant: for every `K ≥ 2` the largest weights
differ by `π/(4K²)` up to `100/K³`. -/
theorem appendix_T2_2_asymptotic (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG)
    (hR : RadauRule K sR ωR) : |largest hK ωR-largest hK ωG-Real.pi/(4*(K:ℝ)^2)| ≤ 100/(K:ℝ)^3 := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k+1 := ⟨K-1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hfl := gaussFloor_pos hk
  have hGup : largest hK ωG ≤ 1/gaussFloor k := largest_le hK fun i => gauss_weight_le hk hG i
  have hRup : largest hK ωR ≤ (2*((k:ℝ)+1)^2+((k:ℝ)+1)+2)/(2*((k:ℝ)+1)^2)*(1/gaussFloor k) := by
    obtain ⟨i, h1, h2⟩ := largest_radau_interior hK hR
    rw [h1]; exact radau_weight_le hk hR i h2
  have hSpos {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
      0 < LegSys.S ((k:ℝ)+1) (fun x => Polynomial.eval x (leg (k+1))) (fun x => Polynomial.eval x (leg k)) x := by
    have h1 := (leg_sys k hk).pos x hx
    have h2 := LegSys.y_pos hx
    unfold LegSys.S; positivity
  have hRlow {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) (h0 : Polynomial.eval u (leg (k+1))+Polynomial.eval u (leg k) = 0) {M : ℝ}
      (hM : LegSys.S ((k:ℝ)+1) (fun x => Polynomial.eval x (leg (k+1))) (fun x => Polynomial.eval x (leg k)) u ≤ M) :
      1/M ≤ largest hK ωR := by
    obtain ⟨i, rfl⟩ := (radau_node_iff hR u).mp h0
    exact (inv_ge_of_le (hSpos hu) hM).trans (by rw [← weight_eq hR.exact i hu]; exact le_largest hK ωR i)
  have hGlow {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) (h0 : Polynomial.eval u (leg (k+1)) = 0) {M : ℝ}
      (hM : LegSys.S ((k:ℝ)+1) (fun x => Polynomial.eval x (leg (k+1))) (fun x => Polynomial.eval x (leg k)) u ≤ M) :
      1/M ≤ largest hK ωG := by
    obtain ⟨i, rfl⟩ := (gauss_node_iff hk hG u).mp h0
    refine (inv_ge_of_le (hSpos hu) hM).trans ?_
    rw [← weight_eq (fun p hp => hG.exact p (by omega)) i hu]; exact le_largest hK ωG i
  set DR := largest hK ωR
  set DG := largest hK ωG
  push_cast
  set K : ℝ := (k:ℝ)+1 with hKd
  have hK2 : 2 ≤ K := by linarith
  have hKp : 0 < K := by linarith
  have hz1 : 1/K ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hK2
  have hz0 : 0 < 1/K := by positivity
  have hratio : (2*K^2+K+2)/(2*K^2) = 1+1/K/2+(1/K)^2 := by field_simp
  rw [hratio] at hRup
  rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
  · -- `K = 2m + 1`
    obtain ⟨h0, hf, u, hu, hu2, hu0, -, hS⟩ := odd_nodes m (by omega) hm
    have hKm : K = 2*m+1 := by rw [hKd, hm]; push_cast; ring
    have hGM : 1/gaussFloor k ≤ DG := hGlow (by norm_num : (0:ℝ) ∈ Ioo (-1:ℝ) 1) h0 (by
      unfold LegSys.S; simp only [h0]; rw [hf]
      have hz := (leg_zero m).1
      rw [← hm] at hz
      rw [hz]; apply le_of_eq; ring)
    have hRM := hRlow hu hu0 hS
    rw [one_div_div] at hRM
    have hlow := (odd_lower hfl hK2 hu2 (LegSys.y_pos hu)).trans hRM
    have hsc := odd_scale m K hK2 hKm
    rw [← hf] at hsc
    have hM : 0 < 1/gaussFloor k := by positivity
    generalize 1/gaussFloor k = M at *
    have hMz : 0 < M*(1/K)^2 := by positivity
    refine asymptotic_core hK2 hsc ?_ ?_ <;> linarith
  · -- `K = 2(m + 1)`
    obtain ⟨hf, ⟨u, hu, hu2, hu0, hS⟩, t, ht, ht2, ht0, hSt⟩ := even_nodes (k := k) (m+1) (by omega) (by omega)
    have hKm : K = 2*((m+1:ℕ):ℝ) := by rw [hKd, hm]; push_cast; ring
    have hb := pow_pos (cbeta_pos (m+1)) 2
    have hRM := hRlow hu hu0 hS
    have hGM := hGlow ht ht0 hSt
    rw [one_div_div] at hRM hGM
    have hF : 0 < K^2*cbeta (m+1)^2 := by positivity
    have lR := (even_lower (e := 1/(2*K)) hF (LegSys.y_pos hu).le).trans hRM
    have lG := (even_lower (e := 1/K) hF (LegSys.y_pos ht).le).trans hGM
    have hfM : 1/gaussFloor k = 1/(K^2*cbeta (m+1)^2)*(1/(1+1/K+(1/K)^2/2)) := by
      rw [hf, ← hKd]; field_simp
    have hsc := even_scale (m+1) K hK2 hKm
    have hM : 0 < 1/(K^2*cbeta (m+1)^2) := by positivity
    have e1 : 1/(2*K) = 1/K/2 := by field_simp
    have hu3 : u^2 ≤ (1/K)^2 := hu2.trans (by
      have : (Real.pi/(4*K))^2 = Real.pi^2/16*(1/K)^2 := by field_simp; norm_num
      rw [this]; exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [pi_sq_lt]))
    have ht3 : t^2 ≤ 5/2*(1/K)^2 := ht2.trans (by
      have : (Real.pi/(2*K))^2 = Real.pi^2/4*(1/K)^2 := by field_simp; norm_num
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith [pi_sq_lt]) (sq_nonneg _))
    rw [hfM] at hRup hGup
    rw [e1] at lR
    obtain ⟨p1, p2⟩ := even_polynomials hz0 hz1
    generalize 1/(K^2*cbeta (m+1)^2) = M at *
    refine asymptotic_core hK2 hsc ?_ ?_
    · have g1 : DG ≤ M*(1-1/K+(1/K)^2) := hGup.trans (mul_le_mul_of_nonneg_left p1 hM.le)
      have g2 : M*(1-1/K/2-(1/K)^2) ≤ DR := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hM.le) lR
        have h9 : 0 ≤ u^2*(1/K/2) := by positivity
        have : (1-u^2)*(1-1/K/2) = 1-1/K/2-u^2+u^2*(1/K/2) := by ring
        linarith
      have hMz : 0 < M*(1/K)^2 := by positivity
      linarith [show M*(1/K/2-32*(1/K)^2) = M*(1-1/K/2-(1/K)^2)-M*(1-1/K+(1/K)^2)-30*(M*(1/K)^2) by ring]
    · have g1 : M*(1-1/K-5/2*(1/K)^2) ≤ DG := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hM.le) lG
        have h9 : 0 ≤ t^2*(1/K) := by positivity
        have : (1-t^2)*(1-1/K) = 1-1/K-t^2+t^2*(1/K) := by ring
        linarith
      have g2 : DR ≤ M*(1-1/K/2+2*(1/K)^2) := by
        refine hRup.trans ?_
        calc (1+1/K/2+(1/K)^2)*(M*(1/(1+1/K+(1/K)^2/2))) ≤ (1+1/K/2+(1/K)^2)*(M*(1-1/K+(1/K)^2)) := by gcongr
          _ = M*((1+1/K/2+(1/K)^2)*(1-1/K+(1/K)^2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left p2 hM.le
      have hMz : 0 < M*(1/K)^2 := by positivity
      linarith [show M*(1/K/2+32*(1/K)^2) = M*(1-1/K/2+2*(1/K)^2)-M*(1-1/K-5/2*(1/K)^2)+55/2*(M*(1/K)^2) by ring]

end MaxWeight

end Paper1Revision95A
