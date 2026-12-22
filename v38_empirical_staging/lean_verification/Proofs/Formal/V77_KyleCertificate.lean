import Mathlib

/-!
# Verification inequality for the `N`-trader Gaussian Kyle game, `N ≤ 18`

`certificate_nat` is the pointwise inequality `𝓕 ≥ 0` (with its equality case) of the certificate lemma,
for all `1 ≤ N ≤ 18`, `x > 0`, `y > 0`, `v ≠ 0`.  `certificate_deriv` states it with the actual partial
derivatives of `G`.  `box_pos` is the former computer step: an interval subdivision in integer
fixed-point arithmetic, evaluated by the kernel (`decide +kernel`, no compiled code).

What is not here: the reduction of equilibrium uniqueness to this inequality (Bayes' rule, the
integration by parts for functions of bounded variation, the behaviour at infinity).
-/

namespace V77KyleCertificate

/-! ### Integer checker and its soundness -/

@[reducible] def fN (n : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n
/-- signed case split: `k s m` with `s = true` iff `p ≥ q`, `m = |p - q|` -/
@[reducible] def sg (p q : ℕ) (k : Bool → ℕ → Bool) : Bool :=
  Bool.rec (fN (Nat.sub q p) (k false)) (fN (Nat.sub p q) (k true)) (Nat.ble q p)
/-- discriminant test; `c0,al>0`, `c1=±a1`, `c2=±a2` -/
def disc (c0 al : ℕ) (s1 : Bool) (a1 : ℕ) (s2 : Bool) (a2 : ℕ) : Bool :=
  fN (Nat.mul al c0) fun ac => fN (Nat.mul a1 a2) fun a12 =>
  fN (Nat.mul 18 (Nat.mul ac a12)) fun t1 =>
  fN (Nat.mul (Nat.mul 4 c0) (Nat.mul a2 (Nat.mul a2 a2))) fun t2 =>
  fN (Nat.mul (Nat.mul 4 al) (Nat.mul a1 (Nat.mul a1 a1))) fun t4 =>
  fN (Nat.mul 27 (Nat.mul ac ac)) fun t5 =>
  match s1, s2 with
  | true, true => true
  | true, false => Nat.blt (Nat.add t2 (Nat.mul a12 a12)) (Nat.add t1 (Nat.add t4 t5))
  | false, true => Nat.blt (Nat.add (Nat.mul a12 a12) t4) (Nat.add t1 (Nat.add t2 t5))
  | false, false => Nat.blt (Nat.add t1 (Nat.add t2 (Nat.add (Nat.mul a12 a12) t4))) t5
def test (S r0 r1 h0 h1 : ℕ) : Bool :=
  fN (Nat.mul S S) fun SS =>
  fN (Nat.div (Nat.pow r0 18) (Nat.pow S 17)) fun X0 =>
  fN (Nat.succ (Nat.div (Nat.pow r1 18) (Nat.pow S 17))) fun X1 =>
  fN (Nat.div (Nat.pow r0 19) (Nat.pow S 18)) fun U0 =>
  fN (Nat.succ (Nat.div (Nat.pow r1 19) (Nat.pow S 18))) fun U1 =>
  fN (Nat.div SS X1) fun ix =>
  fN (Nat.mul 19 S) fun S19 =>
  fN (Nat.add S h0) fun w0 => fN (Nat.add S h1) fun w1 =>
  fN (Nat.div (Nat.mul X0 (Nat.add w0 (Nat.div (Nat.mul (Nat.div (Nat.sub (Nat.add (Nat.mul 18 (Nat.div SS r1)) (Nat.pred X1)) S19) 19)
     (Nat.add (Nat.div SS h1) (Nat.add (Nat.add S S) h0))) S))) S) fun gx =>
  -- upper bound of -C
  fN (Nat.succ (Nat.div (Nat.mul 18 (cond (Nat.ble (Nat.add U1 U1) S) (Nat.mul U1 (Nat.sub S U1))
     (cond (Nat.ble S (Nat.add U0 U0)) (Nat.mul U0 (Nat.sub S U0)) (Nat.succ (Nat.div SS 4))))) S19)) fun C =>
  fN (Nat.succ (Nat.div (Nat.mul 18 (Nat.mul U1 (Nat.sub S (Nat.pred U1)))) S19)) fun C' =>
  fN (Nat.sub ix (Nat.add C' S)) fun c0 =>
  fN (Nat.div (Nat.mul (Nat.add w0 w0) gx) S) fun al =>
  fN (Nat.div (Nat.mul (Nat.div (Nat.mul h0 S) w0) ix) S) fun e =>
  and (Nat.blt 0 c0) (and (Nat.blt 0 al)
   (sg gx S fun s z =>
    sg (Nat.add e (cond s (Nat.div (Nat.mul (Nat.add w0 w0) z) S) 0))
       (Nat.add (Nat.add (Nat.add C C) (Nat.add h1 h1)) (cond s 0 (Nat.succ (Nat.div (Nat.mul (Nat.add w1 w1) z) S)))) fun s1 a1 =>
    sg (Nat.add gx gx) S fun s z =>
    sg (cond s (Nat.div (Nat.mul (Nat.add w0 w0) z) S) 0)
       (Nat.add C (cond s 0 (Nat.succ (Nat.div (Nat.mul (Nat.add w1 w1) z) S)))) fun s2 a2 =>
    disc c0 al s1 a1 s2 a2))
def chk (S : ℕ) (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ _ => false) (fun _ ih r0 r1 h0 h1 =>
    or (test S r0 r1 h0 h1)
     (cond (Nat.blt (Nat.div (Nat.mul (Nat.sub h1 h0) S) (Nat.add h0 (Nat.div S 14))) (Nat.mul (Nat.sub r1 r0) 27))
      (fN (Nat.div (Nat.add r0 r1) 2) fun m => and (ih r0 m h0 h1) (ih m r1 h0 h1))
      (fN (Nat.div (Nat.add h0 h1) 2) fun m => and (ih r0 r1 h0 m) (ih r0 r1 m h1)))) n

/-- `C` at `x = r^18`, `N = 18` -/
noncomputable def cc (r : ℝ) : ℝ := 18 * ((r^19)^2 - r^19) / 19
/-- `s/x - 1` at `x = r^18` -/
noncomputable def ps (r : ℝ) : ℝ := (18 / r + r^18 - 19) / 19
noncomputable def gg (r h : ℝ) : ℝ := r^18 * ((1+h) + ps r * (1/h + 2 + h))
noncomputable def k0 (r : ℝ) : ℝ := cc r + 1/r^18 - 1
noncomputable def k1 (r h : ℝ) : ℝ := 2*((1+h)*(gg r h - 1)) + 2 * cc r - 2*h + h/(1+h)*(1/r^18)
noncomputable def k2 (r h : ℝ) : ℝ := 2*((1+h)*(2*gg r h - 1)) + cc r
noncomputable def k3 (r h : ℝ) : ℝ := 2*(1+h)*gg r h

theorem cubic_pos {a b c d : ℝ} (hd : 0 < d) (ha : 0 < a)
    (H : (0 ≤ c ∧ 0 ≤ b) ∨
      18*a*b*c*d - 4*(b*b*b)*d + b*b*(c*c) - 4*a*(c*c*c) - 27*(a*a)*(d*d) < 0)
    {T : ℝ} (hT : 0 ≤ T) : 0 < d + c*T + b*T^2 + a*T^3 := by
  rcases H with ⟨hc, hb⟩ | H
  · positivity
  by_contra hneg
  push Not at hneg
  have hcont : ContinuousOn (fun t : ℝ => d + c*t + b*t^2 + a*t^3) (Set.Icc 0 T) := by fun_prop
  have hmem : (0:ℝ) ∈ Set.Icc (d + c*T + b*T^2 + a*T^3) (d + c*0 + b*0^2 + a*0^3) :=
    ⟨hneg, by simpa using hd.le⟩
  obtain ⟨t, ⟨ht0, _⟩, ht⟩ := intermediate_value_Icc' hT hcont hmem
  simp only at ht
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · subst h; simp at ht; linarith
  set p := b + a*t with hp
  set q := c + b*t + a*t^2 with hq
  have hqt : d = -(q*t) := by rw [hq]; linarith
  have hq0 : q < 0 := by nlinarith
  have key : 18*a*b*c*d - 4*(b*b*b)*d + b*b*(c*c) - 4*a*(c*c*c) - 27*(a*a)*(d*d)
      = (p^2 - 4*a*q) * (a*t^2 + p*t + q)^2 := by
    rw [hqt, hp, hq]; ring
  have : 0 ≤ p^2 - 4*a*q := by nlinarith [sq_nonneg p, mul_pos ha (neg_pos.2 hq0)]
  rw [key] at H
  exact absurd H (not_lt.2 (mul_nonneg this (sq_nonneg _)))

theorem nat_div_le (a : ℕ) {b : ℕ} : ((a / b : ℕ) : ℝ) ≤ (a:ℝ) / b := Nat.cast_div_le
theorem lt_nat_div (a : ℕ) {b : ℕ} (hb : 0 < b) : (a:ℝ) / b < ((a / b : ℕ) : ℝ) + 1 := by
  rw [div_lt_iff₀ (by exact_mod_cast hb)]
  have := Nat.lt_mul_div_succ a hb
  have h : (a:ℝ) < (b:ℝ) * ((a/b:ℕ) + 1) := by exact_mod_cast this
  linarith
theorem int_div_le (a : ℤ) {b : ℤ} (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a:ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

/-- Bernoulli: `s ≥ x` -/
theorem ps_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ ps r := by
  have h := one_add_mul_le_pow (a := r - 1) (by linarith) 19
  have h2 : 19 * r ≤ 18 + r^19 := by
    have : (1 + (r-1))^19 = r^19 := by ring
    rw [this] at h; push_cast at h; linarith
  unfold ps
  have : 18 / r + r^18 - 19 = (18 + r^19 - 19*r) / r := by field_simp
  rw [this]
  have : 0 ≤ 18 + r^19 - 19*r := by linarith
  positivity

theorem pow_sub_le {r ρ : ℝ} (hr : 0 < r) (h : r ≤ ρ) (h1 : ρ ≤ 1) (n : ℕ) :
    ρ^n - r^n ≤ n * (ρ - r) := by
  have hρ : 0 < ρ := hr.trans_le h
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ρ^(n+1) - r^(n+1) = ρ * (ρ^n - r^n) + r^n * (ρ - r) := by ring
    have a1 : r^n ≤ ρ^n := by gcongr
    have a2 : r^n ≤ 1 := pow_le_one₀ hr.le (h.trans h1)
    rw [e]; push_cast
    nlinarith [sub_nonneg.2 h, sub_nonneg.2 a1]

theorem ps_anti {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') (h1 : r' ≤ 1) : ps r' ≤ ps r := by
  have hr' : 0 < r' := hr.trans_le h
  have h2 : 18 / r - 18 / r' ≥ 18 * (r' - r) := by
    have : 18 / r - 18 / r' = 18 * (r' - r) / (r * r') := by field_simp
    rw [this, ge_iff_le, le_div_iff₀ (by positivity)]
    have : r * r' ≤ 1 := by nlinarith
    nlinarith [sub_nonneg.2 h]
  have h3 := pow_sub_le hr h h1 18
  push_cast at h3
  unfold ps; linarith

theorem k0_anti {r ρ : ℝ} (hr : 0 < r) (h : r ≤ ρ) (h1 : ρ ≤ 1) : k0 ρ ≤ k0 r := by
  have hρ : 0 < ρ := hr.trans_le h
  have hδ : 0 ≤ ρ - r := sub_nonneg.2 h
  have hu : r^19 ≤ ρ^19 := by gcongr
  have hu1 : ρ^19 ≤ 1 := pow_le_one₀ hρ.le h1
  have hu0 : 0 < r^19 := by positivity
  have q1 : (ρ^19)^2 - ρ^19 - ((r^19)^2 - r^19) ≤ ρ^19 - r^19 := by
    generalize ρ^19 = a at *
    generalize r^19 = b at *
    nlinarith
  have q2 := pow_sub_le hr h h1 19
  push_cast at q2
  have b0 : 1/ρ + (ρ - r) ≤ 1/r := by
    have e : 1/r - 1/ρ = (ρ - r)/(r*ρ) := by field_simp
    have h4 : ρ - r ≤ (ρ - r)/(r*ρ) := by
      rw [le_div_iff₀ (by positivity)]
      have : r * ρ ≤ 1 := by nlinarith
      nlinarith
    linarith
  have b1 : 1 ≤ 1/ρ := by rw [le_div_iff₀ hρ]; linarith
  have b2 : ∀ (y δ : ℝ) (n : ℕ), 1 ≤ y → 0 ≤ δ → y^n + n*δ ≤ (y + δ)^n := by
    intro y δ n hy hd
    induction n with
    | zero => simp
    | succ n ih =>
      have a1 : 1 ≤ y^n := one_le_pow₀ hy
      have a2 : 0 ≤ (n:ℝ)*δ := by positivity
      push_cast
      calc y^(n+1) + (n+1)*δ ≤ (y^n + n*δ) * (y + δ) := by
            rw [pow_succ]; nlinarith [mul_nonneg a2 hd, mul_nonneg a2 (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 a1) hd]
        _ ≤ (y+δ)^n * (y+δ) := by gcongr
        _ = _ := by rw [pow_succ]
  have b3 := b2 (1/ρ) (ρ - r) 18 b1 hδ
  have b4 : (1/ρ + (ρ-r))^18 ≤ (1/r)^18 := by gcongr
  rw [one_div_pow] at b3 b4
  push_cast at b3
  unfold k0 cc
  linarith

theorem fN_eq (n : ℕ) (k : ℕ → Bool) : fN n k = k n := by cases n <;> rfl

/-- value of a sign-magnitude pair -/
def val (s : Bool) (m : ℕ) : ℝ := if s then (m:ℝ) else -(m:ℝ)

theorem sg_spec {p q : ℕ} {k : Bool → ℕ → Bool} (h : sg p q k = true) :
    ∃ s m, k s m = true ∧ val s m = (p:ℝ) - q := by
  unfold sg at h
  rcases hb : Nat.ble q p with _ | _
  · rw [hb] at h
    have h' : k false (q - p) = true := by simpa [fN_eq] using h
    refine ⟨false, q - p, h', ?_⟩
    have : p ≤ q := by
      have : ¬ q ≤ p := fun hc => by simp [Nat.ble_eq_true_of_le hc] at hb
      omega
    simp [val, Nat.cast_sub this]
  · rw [hb] at h
    have h' : k true (p - q) = true := by simpa [fN_eq] using h
    exact ⟨true, p - q, h', by simp [val, Nat.cast_sub (Nat.le_of_ble_eq_true hb)]⟩

theorem disc_sound {c0 al a1 a2 : ℕ} {s1 s2 : Bool} (h : disc c0 al s1 a1 s2 a2 = true) :
    (0 ≤ val s1 a1 ∧ 0 ≤ val s2 a2) ∨
      18*(al:ℝ)*(val s2 a2)*(val s1 a1)*c0 - 4*(val s2 a2*val s2 a2*val s2 a2)*c0
        + val s2 a2*val s2 a2*(val s1 a1*val s1 a1) - 4*al*(val s1 a1*val s1 a1*val s1 a1)
        - 27*((al:ℝ)*al)*((c0:ℝ)*c0) < 0 := by
  simp only [disc, fN_eq] at h
  cases s1 <;> cases s2
  all_goals simp only [val, ite_true, ite_false, Bool.false_eq_true, Nat.blt_eq] at h ⊢
  · right
    have h' := (Nat.cast_lt (α := ℝ)).2 h
    simp only [Nat.mul_eq, Nat.add_eq] at h'
    push_cast at h'
    nlinarith
  · right
    have h' := (Nat.cast_lt (α := ℝ)).2 h
    simp only [Nat.mul_eq, Nat.add_eq] at h'
    push_cast at h'
    nlinarith
  · right
    have h' := (Nat.cast_lt (α := ℝ)).2 h
    simp only [Nat.mul_eq, Nat.add_eq] at h'
    push_cast at h'
    nlinarith
  · left; exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩

theorem test_spec {S r0 r1 h0 h1 : ℕ} (h : test S r0 r1 h0 h1 = true) :
    ∃ X0, X0 = r0^18 / S^17 ∧ ∃ X1, X1 = r1^18 / S^17 + 1 ∧ ∃ U0, U0 = r0^19 / S^18 ∧
    ∃ U1, U1 = r1^19 / S^18 + 1 ∧ ∃ ix, ix = S*S / X1 ∧
    ∃ psi, psi = (18 * (S*S/r1) + (X1 - 1) - 19*S) / 19 ∧
    ∃ gx, gx = X0 * (S + h0 + psi * (S*S/h1 + (S + S + h0)) / S) / S ∧
    ∃ C, C = 18 * (cond (Nat.ble (U1+U1) S) (U1*(S-U1)) (cond (Nat.ble S (U0+U0)) (U0*(S-U0)) (S*S/4+1))) / (19*S) + 1 ∧
    ∃ C', C' = 18 * (U1 * (S - (U1 - 1))) / (19*S) + 1 ∧
    ∃ c0, c0 = ix - (C' + S) ∧ ∃ al, al = (S + h0 + (S + h0)) * gx / S ∧
    ∃ e, e = h0 * S / (S + h0) * ix / S ∧ 0 < c0 ∧ 0 < al ∧
    ∃ s z, val s z = (gx:ℝ) - S ∧
    ∃ s1 a1, val s1 a1 = ((e + cond s ((S+h0+(S+h0))*z/S) 0 : ℕ):ℝ)
        - ((C + C + (h1 + h1) + cond s 0 ((S+h1+(S+h1))*z/S + 1) : ℕ) : ℝ) ∧
    ∃ s' z', val s' z' = ((gx + gx : ℕ):ℝ) - S ∧
    ∃ s2 a2, val s2 a2 = ((cond s' ((S+h0+(S+h0))*z'/S) 0 : ℕ):ℝ)
        - ((C + cond s' 0 ((S+h1+(S+h1))*z'/S + 1) : ℕ) : ℝ) ∧
    disc c0 al s1 a1 s2 a2 = true := by
  simp only [test, fN_eq, Bool.and_eq_true] at h
  obtain ⟨t0, t3, h⟩ := h
  obtain ⟨s, z, h, hz⟩ := sg_spec h
  obtain ⟨s1, a1, h, hc1⟩ := sg_spec h
  obtain ⟨s', z', h, hz'⟩ := sg_spec h
  obtain ⟨s2, a2, h, hc2⟩ := sg_spec h
  rw [Nat.blt_eq] at t0 t3
  exact ⟨_, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl,
    t0, t3, s, z, hz, s1, a1, hc1, s', z', hz', s2, a2, hc2, h⟩

/-- `2 w Z` bounded below through the sign-magnitude representation -/
theorem w_bound {S h0 h1 z : ℕ} {s : Bool} {h Z : ℝ} (hS : (0:ℝ) < S) (hh : 0 < h)
    (hh0 : (h0:ℝ) ≤ S*h) (hh1 : S*h ≤ (h1:ℝ)) (hz : val s z ≤ S * Z) :
    ((cond s ((S+h0+(S+h0))*z/S) 0 : ℕ):ℝ) - ((cond s 0 ((S+h1+(S+h1))*z/S + 1) : ℕ):ℝ)
      ≤ S * (2*((1+h)*Z)) := by
  have hz0 : (0:ℝ) ≤ z := Nat.cast_nonneg _
  cases s
  · simp only [val, Bool.cond_false, Bool.false_eq_true, ite_false] at hz ⊢
    have a := lt_nat_div ((S+h1+(S+h1))*z) (b := S) (by exact_mod_cast hS)
    rw [div_lt_iff₀ hS] at a
    push_cast at a ⊢
    have b : (S*(1+h)) * (z:ℝ) ≤ (S + h1) * z := by gcongr; linarith
    have c : S * (1+h) * (-(z:ℝ)) ≤ S*(1+h) * (S*Z) := by gcongr
    have d : S * (-(((S+h1+(S+h1))*z/S : ℕ):ℝ) - 1) ≤ S * (S * (2*((1+h)*Z))) := by
      push_cast; nlinarith
    have := le_of_mul_le_mul_left d hS
    push_cast at this; linarith
  · simp only [val, Bool.cond_true, ite_true] at hz ⊢
    have a := nat_div_le ((S+h0+(S+h0))*z) (b := S)
    rw [le_div_iff₀ hS] at a
    push_cast at a ⊢
    have b : ((S:ℝ) + h0) * z ≤ (S*(1+h)) * z := by gcongr; linarith
    have c : S * (1+h) * (z:ℝ) ≤ S*(1+h) * (S*Z) := by gcongr
    have d : S * (((S+h0+(S+h0))*z/S : ℕ):ℝ) ≤ S * (S * (2*((1+h)*Z))) := by
      push_cast; nlinarith
    have := le_of_mul_le_mul_left d hS
    push_cast at this; linarith

theorem kap_bound {S h0 : ℕ} {h : ℝ} (hS : (0:ℝ) < S) (hh : 0 < h) (hh0 : (h0:ℝ) ≤ S*h) :
    ((h0*S/(S+h0) : ℕ):ℝ) ≤ S * (h/(1+h)) := by
  refine (nat_div_le _).trans ?_
  have p1 : (0:ℝ) < S + h0 := by positivity
  have p2 : (0:ℝ) < 1 + h := by linarith
  push_cast
  rw [← mul_div_assoc, div_le_div_iff₀ p1 p2]
  have := mul_le_mul_of_nonneg_left hh0 hS.le
  linarith

set_option maxHeartbeats 1000000 in
theorem test_sound {S r0 r1 h0 h1 : ℕ} (hSn : 0 < S) (hr0 : 0 < r0) (hr1 : r1 < S)
    (ht : test S r0 r1 h0 h1 = true)
    {r h T : ℝ} (h1r : (r0:ℝ)/S ≤ r) (h2r : r ≤ (r1:ℝ)/S) (hh : 0 < h) (h1h : (h0:ℝ)/S ≤ h)
    (h2h : h ≤ (h1:ℝ)/S) (hT : 0 ≤ T) :
    0 < k0 r + k1 r h * T + k2 r h * T^2 + k3 r h * T^3 := by
  have hS : (0:ℝ) < S := by exact_mod_cast hSn
  have hr0' : (0:ℝ) < r0 := by exact_mod_cast hr0
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h1r
  have hρ : 0 < (r1:ℝ)/S := hr.trans_le h2r
  have hr1' : (0:ℝ) < r1 := by
    have := mul_pos hρ hS
    rwa [div_mul_cancel₀ _ hS.ne'] at this
  have hr1S : (r1:ℝ) < S := by exact_mod_cast hr1
  have hh0S : (h0:ℝ) ≤ S * h := by rw [div_le_iff₀ hS] at h1h; linarith
  have hh1S : S * h ≤ (h1:ℝ) := by rw [le_div_iff₀ hS] at h2h; linarith
  have hh1' : (0:ℝ) < h1 := lt_of_lt_of_le (by positivity) hh1S
  have hr1le : (r1:ℝ)/S ≤ 1 := by rw [div_le_one hS]; exact hr1S.le
  have hrle : r ≤ 1 := h2r.trans hr1le
  obtain ⟨X0, eX0, X1, eX1, U0, eU0, U1, eU1, ix, eix, psi, epsi, gx, egx, C, eC, C', eC', c0, ec0,
    al, eal, e, ee, t0, t3, s, z, hz, s1, a1, hc1, s', z', hz', s2, a2, hc2, hd⟩ := test_spec ht
  have pdn : ∀ (a n : ℕ), ((a^(n+1) / S^n : ℕ) : ℝ) ≤ S * ((a:ℝ)/S)^(n+1) := by
    intro a n
    refine (nat_div_le _).trans (le_of_eq ?_)
    push_cast; rw [div_pow, pow_succ (S:ℝ)]; field_simp
  have pup : ∀ (a n : ℕ), S * ((a:ℝ)/S)^(n+1) < ((a^(n+1) / S^n : ℕ) : ℝ) + 1 := by
    intro a n
    refine lt_of_eq_of_lt ?_ (lt_nat_div _ (pow_pos hSn n))
    push_cast; rw [div_pow, pow_succ (S:ℝ)]; field_simp
  have hX0 : (X0:ℝ) ≤ S * r^18 := by rw [eX0]; exact (pdn r0 17).trans (by gcongr)
  have hX1' : ((X1 - 1 : ℕ):ℝ) ≤ S * ((r1:ℝ)/S)^18 := by rw [eX1]; exact pdn r1 17
  have hX1 : S * ((r1:ℝ)/S)^18 < (X1:ℝ) := by rw [eX1]; push_cast; exact_mod_cast pup r1 17
  have hU0 : (U0:ℝ) ≤ S * r^19 := by rw [eU0]; exact (pdn r0 18).trans (by gcongr)
  have hU1' : ((U1 - 1 : ℕ):ℝ) ≤ S * ((r1:ℝ)/S)^19 := by rw [eU1]; exact pdn r1 18
  have hU1 : S * ((r1:ℝ)/S)^19 < (U1:ℝ) := by rw [eU1]; push_cast; exact_mod_cast pup r1 18
  have hUr : S * r^19 < (U1:ℝ) := lt_of_le_of_lt (by gcongr) hU1
  have hu1 : r^19 ≤ 1 := pow_le_one₀ hr.le hrle
  have hu0 : 0 < r^19 := by positivity
  have hv1 : ((r1:ℝ)/S)^19 ≤ 1 := pow_le_one₀ (by positivity) hr1le
  have hv0 : 0 < ((r1:ℝ)/S)^19 := by positivity
  have hpsr := ps_nonneg hr
  have hpsi : (psi:ℝ) ≤ S * ps r := by
    have hmono := ps_anti hr h2r hr1le
    have hn := ps_nonneg hρ
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmono hS.le)
    have h3 : ((S*S/r1 : ℕ):ℝ) ≤ (S:ℝ)*S/r1 := by simpa using nat_div_le (S*S) (b := r1)
    have h4 : ((18 * (S*S/r1) + (X1 - 1) - 19*S : ℕ) : ℝ) ≤ 19 * (S * ps ((r1:ℝ)/S)) := by
      rcases le_total (19*S) (18 * (S*S/r1) + (X1 - 1)) with hle | hle
      · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
        have : 19 * (S * ps ((r1:ℝ)/S)) = 18 * ((S:ℝ)*S/r1) + S * ((r1:ℝ)/S)^18 - 19*S := by
          unfold ps; field_simp
        rw [this]; push_cast at h3 ⊢; linarith
      · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; positivity
    rw [epsi]
    refine (nat_div_le _).trans ?_
    rw [div_le_iff₀ (by norm_num)]; push_cast at h4 ⊢; linarith
  have hgx : (gx:ℝ) ≤ S * gg r h := by
    have a1 : ((S*S/h1 + (S + S + h0) : ℕ):ℝ) ≤ S * (1/h + 2 + h) := by
      have b1 : ((S*S/h1 : ℕ):ℝ) ≤ (S:ℝ)*S/h1 := by simpa using nat_div_le (S*S) (b := h1)
      have b2 : (S:ℝ)*S/h1 ≤ S * (1/h) := by
        rw [div_le_iff₀ hh1']
        have : S * (1/h) * (S*h) = (S:ℝ)*S := by field_simp
        rw [← this]; gcongr
      rw [Nat.cast_add]; push_cast at b1 ⊢; linarith
    have a2 : ((psi * (S*S/h1 + (S + S + h0)) / S : ℕ):ℝ) ≤ S * (ps r * (1/h+2+h)) := by
      refine (nat_div_le _).trans ?_
      rw [div_le_iff₀ hS, Nat.cast_mul]
      calc (psi:ℝ) * ((S*S/h1 + (S + S + h0) : ℕ):ℝ) ≤ (S * ps r) * (S * (1/h + 2 + h)) := by gcongr
        _ = _ := by ring
    rw [egx]
    refine (nat_div_le _).trans ?_
    rw [div_le_iff₀ hS, Nat.cast_mul]
    calc (X0:ℝ) * ((S + h0 + psi * (S*S/h1 + (S + S + h0)) / S : ℕ):ℝ)
        ≤ (S * r^18) * (S * ((1+h) + ps r * (1/h+2+h))) := by
          gcongr
          rw [Nat.cast_add, Nat.cast_add]; linarith
      _ = _ := by unfold gg; ring
  have h19 : 0 < 19*S := by positivity
  have hC : -(C:ℝ) ≤ S * cc r := by
    have key : S * (S * (r^19 - (r^19)^2)) ≤
        ((cond (Nat.ble (U1+U1) S) (U1*(S-U1)) (cond (Nat.ble S (U0+U0)) (U0*(S-U0)) (S*S/4+1)) : ℕ):ℝ) := by
      generalize r^19 = u at *
      rcases g1 : Nat.ble (U1+U1) S with _ | _
      · rcases g2 : Nat.ble S (U0+U0) with _ | _
        · simp only [Bool.cond_false]
          have := lt_nat_div (S*S) (b := 4) (by norm_num)
          push_cast at this ⊢
          nlinarith [mul_nonneg (mul_pos hS hS).le (sq_nonneg (u - 1/2))]
        · simp only [Bool.cond_false, Bool.cond_true]
          have g2' : (S:ℝ) ≤ U0 + U0 := by exact_mod_cast Nat.le_of_ble_eq_true g2
          have hle : U0 ≤ S := by
            have : (U0:ℝ) ≤ S := by nlinarith
            exact_mod_cast this
          rw [Nat.cast_mul, Nat.cast_sub hle]
          nlinarith
      · simp only [Bool.cond_true]
        have g1n := Nat.le_of_ble_eq_true g1
        have g1' : (U1:ℝ) + U1 ≤ S := by exact_mod_cast g1n
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]
        nlinarith
    have a := lt_nat_div (18 * (cond (Nat.ble (U1+U1) S) (U1*(S-U1)) (cond (Nat.ble S (U0+U0)) (U0*(S-U0)) (S*S/4+1)))) h19
    rw [div_lt_iff₀ (by exact_mod_cast h19)] at a
    have a' : 18 * (S * (S * (r^19 - (r^19)^2))) < (C:ℝ) * (19 * S) := by
      rw [eC]; rw [Nat.cast_mul] at a; push_cast at a key ⊢; linarith
    have e2 : S * cc r * (19*S) = -(18 * (S * (S * (r^19 - (r^19)^2)))) := by unfold cc; ring
    have : -(C:ℝ) * (19*S) ≤ S * cc r * (19*S) := by rw [e2]; linarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hX1p : (0:ℝ) < X1 := lt_trans (by positivity) hX1
  have hix' : (ix:ℝ) ≤ S * (1 / ((r1:ℝ)/S)^18) := by
    rw [eix]
    refine (nat_div_le _).trans ?_
    push_cast
    rw [div_le_iff₀ hX1p]
    have e : S * (1 / ((r1:ℝ)/S)^18) * (S * ((r1:ℝ)/S)^18) = (S:ℝ)*S := by
      have : ((r1:ℝ)/S)^18 ≠ 0 := by positivity
      field_simp
    calc (S:ℝ)*S = S * (1 / ((r1:ℝ)/S)^18) * (S * ((r1:ℝ)/S)^18) := e.symm
      _ ≤ _ := by gcongr
  have hix : (ix:ℝ) ≤ S * (1 / r^18) := hix'.trans (by gcongr)
  have hc0 : (c0:ℝ) ≤ S * k0 r := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (k0_anti hr h2r hr1le) hS.le)
    have hU1S : U1 - 1 ≤ S := by
      have : ((U1 - 1 : ℕ):ℝ) ≤ S := hU1'.trans (by nlinarith)
      exact_mod_cast this
    have hC' : -(C':ℝ) ≤ S * cc ((r1:ℝ)/S) := by
      have hv : S * (S * (((r1:ℝ)/S)^19 - (((r1:ℝ)/S)^19)^2)) ≤ ((U1*(S-(U1-1)) : ℕ):ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hU1S]
        generalize ((r1:ℝ)/S)^19 = v at *
        have : S * (S * (v - v^2)) = (S*v) * (S - S*v) := by ring
        rw [this]
        exact mul_le_mul hU1.le (sub_le_sub_left hU1' _)
          (sub_nonneg.2 (mul_le_of_le_one_right hS.le hv1)) (Nat.cast_nonneg _)
      have a := lt_nat_div (18 * (U1*(S-(U1-1)))) h19
      rw [div_lt_iff₀ (by exact_mod_cast h19)] at a
      have a' : 18 * (S * (S * (((r1:ℝ)/S)^19 - (((r1:ℝ)/S)^19)^2))) < (C':ℝ) * (19 * S) := by
        rw [eC']; rw [Nat.cast_mul 18] at a; push_cast at a hv ⊢; linarith
      have e2 : S * cc ((r1:ℝ)/S) * (19*S)
          = -(18 * (S * (S * (((r1:ℝ)/S)^19 - (((r1:ℝ)/S)^19)^2)))) := by unfold cc; ring
      have : -(C':ℝ) * (19*S) ≤ S * cc ((r1:ℝ)/S) * (19*S) := by rw [e2]; linarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hle : C' + S ≤ ix := by omega
    rw [ec0, Nat.cast_sub hle]
    have : S * k0 ((r1:ℝ)/S) = S * cc ((r1:ℝ)/S) + S * (1 / ((r1:ℝ)/S)^18) - S := by unfold k0; ring
    rw [this]; push_cast; linarith
  have hcc1 : val s1 a1 ≤ S * k1 r h := by
    have e1 := w_bound (Z := gg r h - 1) hS hh hh0S hh1S (by rw [hz]; linarith)
    have e2 : (e:ℝ) ≤ S * (h/(1+h)*(1/r^18)) := by
      have g1 := kap_bound hS hh hh0S
      rw [ee]
      refine (nat_div_le _).trans ?_
      rw [div_le_iff₀ hS, Nat.cast_mul]
      calc ((h0*S/(S+h0) : ℕ):ℝ) * ix ≤ (S * (h/(1+h))) * (S * (1/r^18)) := by gcongr
        _ = _ := by ring
    rw [hc1, Nat.cast_add, Nat.cast_add _ (cond s 0 _)]
    push_cast at e1 e2 ⊢
    unfold k1
    linarith
  have hcc2 : val s2 a2 ≤ S * k2 r h := by
    have e1 := w_bound (Z := 2*gg r h - 1) hS hh hh0S hh1S (by rw [hz']; push_cast; linarith)
    rw [hc2, Nat.cast_add]
    push_cast at e1 ⊢
    unfold k2
    linarith
  have hal : (al:ℝ) ≤ S * k3 r h := by
    rw [eal]
    refine (nat_div_le _).trans ?_
    rw [div_le_iff₀ hS]
    push_cast
    unfold k3
    calc ((S:ℝ) + h0 + (S + h0)) * gx ≤ (2 * (S*(1+h))) * (S * gg r h) := by gcongr; linarith
      _ = _ := by ring
  have hcub := cubic_pos (by exact_mod_cast t0 : (0:ℝ) < c0) (by exact_mod_cast t3 : (0:ℝ) < al)
    (disc_sound hd) hT
  have : (c0:ℝ) + val s1 a1*T + val s2 a2*T^2 + al*T^3
      ≤ S * (k0 r + k1 r h * T + k2 r h * T^2 + k3 r h * T^3) := by
    have a1 := mul_le_mul_of_nonneg_right hcc1 hT
    have a2 := mul_le_mul_of_nonneg_right hcc2 (pow_nonneg hT 2)
    have a3 := mul_le_mul_of_nonneg_right hal (pow_nonneg hT 3)
    linarith
  exact (mul_pos_iff_of_pos_left hS).1 (hcub.trans_le this)

theorem chk_sound {S : ℕ} (hSn : 0 < S) (n : ℕ) : ∀ {r0 r1 h0 h1 : ℕ}, 0 < r0 → r1 < S →
    r0 ≤ r1 → chk S n r0 r1 h0 h1 = true →
    ∀ {r h T : ℝ}, (r0:ℝ)/S ≤ r → r ≤ (r1:ℝ)/S → 0 < h → (h0:ℝ)/S ≤ h → h ≤ (h1:ℝ)/S → 0 ≤ T →
    0 < k0 r + k1 r h * T + k2 r h * T^2 + k3 r h * T^3 := by
  induction n with
  | zero => intro r0 r1 h0 h1 _ _ _ hc; exact absurd hc (by simp [chk])
  | succ n ih =>
    intro r0 r1 h0 h1 a b ab hc r h T h1r h2r hh h1h h2h hT
    have hc' : (test S r0 r1 h0 h1 ||
      cond (Nat.blt (Nat.div (Nat.mul (Nat.sub h1 h0) S) (Nat.add h0 (Nat.div S 14))) (Nat.mul (Nat.sub r1 r0) 27))
        (fN (Nat.div (Nat.add r0 r1) 2) fun m => chk S n r0 m h0 h1 && chk S n m r1 h0 h1)
        (fN (Nat.div (Nat.add h0 h1) 2) fun m => chk S n r0 r1 h0 m && chk S n r0 r1 m h1)) = true := hc
    rw [Bool.or_eq_true] at hc'
    rcases hc' with ht | hc'
    · exact test_sound hSn a b ht h1r h2r hh h1h h2h hT
    · simp only [fN_eq] at hc'
      generalize Nat.blt (Nat.div _ _) _ = bb at hc'
      cases bb
      · obtain ⟨g1, g2⟩ := (Bool.and_eq_true _ _).mp hc'
        rcases le_total h ((((h0 + h1)/2 : ℕ):ℝ)/S) with g | g
        · exact ih a b ab g1 h1r h2r hh h1h g hT
        · exact ih a b ab g2 h1r h2r hh g h2h hT
      · obtain ⟨g1, g2⟩ := (Bool.and_eq_true _ _).mp hc'
        have m1 : r0 ≤ (r0 + r1)/2 := by omega
        have m2 : (r0 + r1)/2 ≤ r1 := by omega
        rcases le_total r ((((r0 + r1)/2 : ℕ):ℝ)/S) with g | g
        · exact ih a (lt_of_le_of_lt m2 b) m1 g1 h1r g hh h1h h2h hT
        · exact ih (lt_of_lt_of_le a m1) b m2 g2 g h2r hh h1h h2h hT

/-! ### Hand estimates outside the box -/

/-- `P` as a function of `x`, `s`, `C`, `h`, `T` -/
noncomputable def PP (x s C h T : ℝ) : ℝ :=
  (C + 1/x - 1) + (2*(1+h)^2*((1+h)*s-x)/h - 4*(1+h) + 2 + 2*C + h/((1+h)*x))*T
    + (4*(1+h)^2*((1+h)*s-x)/h - 2*(1+h) + C)*T^2 + 2*(1+h)^2*((1+h)*s-x)/h*T^3

theorem al_eq {x s h : ℝ} (hh : 0 < h) :
    2*(1+h)^2*((1+h)*s-x)/h = 2*(1+h)^2*s + 2*(1+h)^2*((s-x)/h) := by
  field_simp; ring

theorem PP_form {x s C h T : ℝ} (hh : 0 < h) : PP x s C h T =
    (C + 1/x - 1) + ((2*(1+h)^2*s + 2*(1+h)^2*((s-x)/h)) - 4*(1+h) + 2 + 2*C + h/((1+h)*x))*T
    + (2*(2*(1+h)^2*s + 2*(1+h)^2*((s-x)/h)) - 2*(1+h) + C)*T^2
    + (2*(1+h)^2*s + 2*(1+h)^2*((s-x)/h))*T^3 := by
  rw [← al_eq hh]; unfold PP; ring

theorem c0_ge {x C : ℝ} (hx : 0 < x) (hC : x^2 - x ≤ C) : (x-1)^2*(1+1/x) ≤ C + 1/x - 1 := by
  have : (x-1)^2*(1+1/x) = x^2 - x + 1/x - 1 := by field_simp; ring
  linarith

/-- case (a): `x ≥ 1` -/
theorem regA {x s C h T : ℝ} (hx : 1 ≤ x) (hs : x ≤ s) (hC : x^2 - x ≤ C) (hh : 0 < h) (hT : 0 < T) :
    0 < PP x s C h T := by
  have hx0 : 0 < x := by linarith
  rw [PP_form hh]
  have h0 := c0_ge hx0 hC
  have h0' : 0 ≤ (x-1)^2*(1+1/x) := by positivity
  have hd : 0 ≤ 2*(1+h)^2*((s-x)/h) := by have := sub_nonneg.2 hs; positivity
  have hC0 : 0 ≤ C := by nlinarith
  have ha : 2*(1+h)^2 ≤ 2*(1+h)^2*s := by nlinarith [sq_nonneg (1+h)]
  set A := 2*(1+h)^2*s + 2*(1+h)^2*((s-x)/h)
  have hA : 2*(1+h)^2 ≤ A := by linarith
  have e : 0 ≤ h/((1+h)*x) := by positivity
  have c1 : 0 ≤ A - 4*(1+h) + 2 + 2*C + h/((1+h)*x) := by nlinarith [sq_nonneg h]
  have c2 : 0 ≤ 2*A - 2*(1+h) + C := by nlinarith
  have hA0 : 0 < A := by nlinarith
  have : 0 < A*T^3 := by positivity
  have := mul_nonneg c1 hT.le
  have := mul_nonneg c2 (sq_nonneg T)
  linarith

set_option maxHeartbeats 3000000 in
/-- case (b): `0.95 ≤ x < 1` -/
theorem regB {x s C h T : ℝ} (hx : 95/100 ≤ x) (hx1 : x < 1) (hs : x + 25/1000*(1-x)^2 ≤ s)
    (hC : x^2 - x ≤ C) (hh : 0 < h) (hT : 0 < T) : 0 < PP x s C h T := by
  have hx0 : 0 < x := by linarith
  rw [PP_form hh]
  have h0 := c0_ge hx0 hC
  set b := 1 - x with hb
  have hb0 : 0 < b := by linarith
  have hb1 : b ≤ 5/100 := by linarith
  have h0' : 2*b^2 ≤ (x-1)^2*(1+1/x) := by
    have : 1 ≤ 1/x := by rw [le_div_iff₀ hx0]; linarith
    have e : (x-1)^2 = b^2 := by rw [hb]; ring
    rw [e]; nlinarith [sq_nonneg b]
  have hd : 25/1000*b^2/h ≤ (s-x)/h := by gcongr; linarith
  have hd0 : 0 ≤ (s-x)/h := le_trans (by positivity) hd
  have hd2 : 2*((s-x)/h) ≤ 2*(1+h)^2*((s-x)/h) := by nlinarith [mul_nonneg hd0 hh.le, mul_nonneg hd0 (sq_nonneg h)]
  have key : 2/5*b ≤ 8/10*h + 2*(25/1000*b^2/h) := by
    have : 8/10*h + 2*(25/1000*b^2/h) - 2/5*b = 8/10*(h - b/4)^2/h := by field_simp; ring
    have h2 : 0 ≤ 8/10*(h - b/4)^2/h := by positivity
    linarith
  have hsx : 2*(1+h)^2*x ≤ 2*(1+h)^2*s := by
    have : x ≤ s := by nlinarith [sq_nonneg b]
    gcongr
  set A := 2*(1+h)^2*s + 2*(1+h)^2*((s-x)/h)
  have hA : 2*(1+h)^2*x + 2*((s-x)/h) ≤ A := by linarith
  have e : h/(1+h) ≤ h/((1+h)*x) := by
    apply div_le_div_of_nonneg_left hh.le (by positivity)
    nlinarith
  have e2 : h - h^2 ≤ h/(1+h) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [pow_pos hh 3]
  have hCb : -(x*b) ≤ C := by rw [hb]; linarith
  have hxe : x = 1 - b := by rw [hb]; ring
  have c1 : -(36/10*b) ≤ A - 4*(1+h) + 2 + 2*C + h/((1+h)*x) := by
    have : -(4*b) + 8/10*h + 2*((s-x)/h) ≤ A - 4*(1+h) + 2 + 2*C + h/((1+h)*x) := by
      have q : 2*(1+h)^2*x = 2*(1+h)^2 - 2*(1+h)^2*b := by rw [hxe]; ring
      have q2 : x*b ≤ b := by nlinarith
      nlinarith [mul_pos hh hb0, mul_nonneg (sq_nonneg h) (by linarith : 0 ≤ 5/100 - b),
        mul_nonneg hh.le (by linarith : 0 ≤ 5/100 - b), sq_nonneg h]
    linarith
  have c2 : 7/4 ≤ 2*A - 2*(1+h) + C := by nlinarith [sq_nonneg h]
  have hA0 : 0 < A := by nlinarith
  have t3 : 0 < A*T^3 := by positivity
  have t1 := mul_le_mul_of_nonneg_right c1 hT.le
  have t2 := mul_le_mul_of_nonneg_right c2 (sq_nonneg T)
  nlinarith [sq_nonneg (b - 9/10*T), sq_nonneg T]

theorem quad_nonneg {a b c t : ℝ} (ha : 0 < a) (h : b^2 ≤ 4*a*c) : 0 ≤ a*t^2 - b*t + c := by
  have : 0 ≤ (4*a)*(a*t^2 - b*t + c) := by nlinarith [sq_nonneg (2*a*t - b)]
  exact nonneg_of_mul_nonneg_right this (by positivity)

set_option maxHeartbeats 3000000 in
/-- case (c): `w ≥ 3` -/
theorem regC {x s C h T : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hs : x ≤ s)
    (hC : x^2 - x ≤ C) (hh : 2 ≤ h) (hT : 0 < T) : 0 < PP x s C h T := by
  have hh0 : 0 < h := by linarith
  rw [PP_form hh0]
  have hd : 0 ≤ 2*(1+h)^2*((s-x)/h) := by have := sub_nonneg.2 hs; positivity
  have hsx : 2*(1+h)^2*x ≤ 2*(1+h)^2*s := by gcongr
  set A := 2*(1+h)^2*s + 2*(1+h)^2*((s-x)/h)
  have hA : 2*(1+h)^2*x ≤ A := by linarith
  have hw : 0 < 1 + h := by linarith
  have q1 : 0 ≤ (2*(1+h)^2*x)*T^2 - (2*(1+h)+9/10)*T + h/((1+h)*x) := by
    apply quad_nonneg (by positivity)
    have : 4*(2*(1+h)^2*x)*(h/((1+h)*x)) = 8*(1+h)*h := by field_simp; ring
    rw [this]; nlinarith
  have q1' := mul_nonneg q1 hT.le
  set t := 2*(1+h)*x*T with ht
  have ht0 : 0 < t := by positivity
  have q2 : 2*(2*(1+h)^2*x)*T^2 - 4*(1+h)*T + 1/x = (t-1)^2/x := by rw [ht]; field_simp; ring
  have q3 : 3*t ≤ (2*(1+h)^2*x)*T := by rw [ht]; nlinarith [mul_pos (mul_pos hw hx0) hT]
  have hx4 : x - x^2 ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
  have hCT : x^2 - x - 1/2*T - 1/4*T^2 ≤ C*(1+T)^2 := by
    have : (x^2 - x)*(1+T)^2 ≤ C*(1+T)^2 := by gcongr
    nlinarith [mul_nonneg hT.le (sub_nonneg.2 hx4), mul_nonneg (sq_nonneg T) (sub_nonneg.2 hx4)]
  have q4 : (2-x)*(t-1)^2 ≤ (t-1)^2/x := by
    rw [le_div_iff₀ hx0]
    have : (2-x)*x ≤ 1 := by nlinarith [sq_nonneg (x-1)]
    nlinarith [sq_nonneg (t-1)]
  have q5 : 1 + (x - x^2) < (2-x)*(t-1)^2 + 3*t := by
    rcases le_total (1/2) x with g | g
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - x) (sq_nonneg t), mul_nonneg ht0.le (by linarith : 0 ≤ x - 1/2)]
    · nlinarith [sq_nonneg (t - 1 + 3/4), mul_nonneg (by linarith : 0 ≤ 1/2 - x) (sq_nonneg (t-1))]
  have a1 := mul_le_mul_of_nonneg_right hA hT.le
  have a2 := mul_le_mul_of_nonneg_right hA (sq_nonneg T)
  have a3 := mul_le_mul_of_nonneg_right hA (pow_nonneg hT.le 3)
  have hT2 : 0 < T^2 := by positivity
  nlinarith

/-- case (d): `x ≤ 1/100`, `s ≥ 1.8 x` -/
theorem regD {x s C h T : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1/100) (hs : 9/5*x ≤ s)
    (hC : x^2 - x ≤ C) (hh : 0 < h) (hT : 0 < T) : 0 < PP x s C h T := by
  have hw : 0 < 1 + h := by linarith
  have hal := al_eq (x := x) (s := s) hh
  have hlow : 2*(1+h)^2*((9/5*(1+h) - 1)*x)/h ≤ 2*(1+h)^2*((1+h)*s-x)/h := by
    gcongr; nlinarith
  have hA2 : 18/5*(1+h)^2*x ≤ 2*(1+h)^2*((1+h)*s-x)/h := by
    rw [hal]
    have : 0 ≤ 2*(1+h)^2*((s-x)/h) := by
      have : 0 ≤ s - x := by linarith
      positivity
    nlinarith [sq_nonneg (1+h)]
  unfold PP
  have e4 : 4*(1+h)^2*((1+h)*s-x)/h = 2*(2*(1+h)^2*((1+h)*s-x)/h) := by ring
  rw [e4]
  set A := 2*(1+h)^2*((1+h)*s-x)/h
  have hk : 0 < 9/5*(1+h) - 1 := by linarith
  have q1 : 0 ≤ (2*(1+h)^2*((9/5*(1+h) - 1)*x)/h)*T^2 - (2*(1+h))*T + h/((1+h)*x) := by
    apply quad_nonneg (by positivity)
    have : 4*(2*(1+h)^2*((9/5*(1+h) - 1)*x)/h)*(h/((1+h)*x)) = 8*(1+h)*(9/5*(1+h) - 1) := by
      field_simp; ring
    rw [this]; nlinarith
  have q1' := mul_nonneg q1 hT.le
  have q2 : 0 ≤ (5*(1+h)^2*x)*T^2 - (4*(1+h))*T + (8/10)/x := by
    apply quad_nonneg (by positivity)
    have : 4*(5*(1+h)^2*x)*((8/10)/x) = 16*(1+h)^2 := by field_simp; ring
    rw [this]; nlinarith
  have hCT : -(2*x) - 2*x*T^2 ≤ C*(1+T)^2 := by
    have : (x^2 - x)*(1+T)^2 ≤ C*(1+T)^2 := by gcongr
    nlinarith [mul_nonneg hx0.le (sq_nonneg (1-T)), mul_nonneg (sq_nonneg x) (sq_nonneg (1+T))]
  have hx' : 100 ≤ 1/x := by rw [le_div_iff₀ hx0]; linarith
  have hx8 : (8/10)/x = 8/10*(1/x) := by ring
  have a2 := mul_le_mul_of_nonneg_right hA2 (sq_nonneg T)
  have a1 : 0 ≤ A*T := by have : 0 ≤ A := le_trans (by positivity) hA2
                          positivity
  have a3 := mul_le_mul_of_nonneg_right hlow (pow_nonneg hT.le 3)
  have hxT : 2*x*T^2 ≤ 2*(1+h)^2*x*T^2 := by
    have : 1 ≤ (1+h)^2 := by nlinarith
    have h2 : 0 ≤ x*T^2 := by positivity
    nlinarith
  rw [hx8] at q2
  nlinarith

/-! ### The box -/

theorem b0 : chk 1152921504606846976 40 606794117089629631 742504507396901590 0 2305843009213693952 = true := by decide +kernel
theorem b1 : chk 1152921504606846976 40 742504507396901589 793394462610247816 0 2305843009213693952 = true := by decide +kernel
theorem b2 : chk 1152921504606846976 40 793394462610247815 815657376864206031 0 2305843009213693952 = true := by decide +kernel
theorem b3 : chk 1152921504606846976 40 815657376864206030 826091316480897996 0 2305843009213693952 = true := by decide +kernel
theorem b4 : chk 1152921504606846976 40 826091316480897995 836202438076300044 0 2305843009213693952 = true := by decide +kernel
theorem b5 : chk 1152921504606846976 40 836202438076300043 841090825255833075 0 2305843009213693952 = true := by decide +kernel
theorem b6 : chk 1152921504606846976 40 841090825255833074 845910037145089695 0 2305843009213693952 = true := by decide +kernel
theorem b7 : chk 1152921504606846976 40 845910037145089694 848273526229533732 0 2305843009213693952 = true := by decide +kernel
theorem b8 : chk 1152921504606846976 40 848273526229533731 850625486098931699 0 2305843009213693952 = true := by decide +kernel
theorem b9 : chk 1152921504606846976 40 850625486098931698 852954387538237530 0 2305843009213693952 = true := by decide +kernel
theorem b10 : chk 1152921504606846976 40 852954387538237529 855271759762497293 0 2305843009213693952 = true := by decide +kernel
theorem b11 : chk 1152921504606846976 40 855271759762497292 857566073556664918 0 2305843009213693952 = true := by decide +kernel
theorem b12 : chk 1152921504606846976 40 857566073556664917 858695936631179628 0 2305843009213693952 = true := by decide +kernel
theorem b13 : chk 1152921504606846976 40 858695936631179627 859825799705694338 0 2305843009213693952 = true := by decide +kernel
theorem b14 : chk 1152921504606846976 40 859825799705694337 860955662780209048 0 2305843009213693952 = true := by decide +kernel
theorem b15 : chk 1152921504606846976 40 860955662780209047 862073996639677690 0 2305843009213693952 = true := by decide +kernel
theorem b16 : chk 1152921504606846976 40 862073996639677689 863192330499146331 0 2305843009213693952 = true := by decide +kernel
theorem b17 : chk 1152921504606846976 40 863192330499146330 864310664358614973 0 2305843009213693952 = true := by decide +kernel
theorem b18 : chk 1152921504606846976 40 864310664358614972 865417469003037546 0 2305843009213693952 = true := by decide +kernel
theorem b19 : chk 1152921504606846976 40 865417469003037545 866524273647460119 0 2305843009213693952 = true := by decide +kernel
theorem b20 : chk 1152921504606846976 40 866524273647460118 867619549076836624 0 2305843009213693952 = true := by decide +kernel
theorem b21 : chk 1152921504606846976 40 867619549076836623 868714824506213128 0 2305843009213693952 = true := by decide +kernel
theorem b22 : chk 1152921504606846976 40 868714824506213127 869810099935589633 0 2305843009213693952 = true := by decide +kernel
theorem b23 : chk 1152921504606846976 40 869810099935589632 870893846149920069 0 2305843009213693952 = true := by decide +kernel
theorem b24 : chk 1152921504606846976 40 870893846149920068 871977592364250505 0 2305843009213693952 = true := by decide +kernel
theorem b25 : chk 1152921504606846976 40 871977592364250504 873061338578580942 0 2305843009213693952 = true := by decide +kernel
theorem b26 : chk 1152921504606846976 40 873061338578580941 874133555577865309 0 2305843009213693952 = true := by decide +kernel
theorem b27 : chk 1152921504606846976 40 874133555577865308 875205772577149677 0 2305843009213693952 = true := by decide +kernel
theorem b28 : chk 1152921504606846976 40 875205772577149676 876266460361387976 0 2305843009213693952 = true := by decide +kernel
theorem b29 : chk 1152921504606846976 40 876266460361387975 877327148145626275 0 2305843009213693952 = true := by decide +kernel
theorem b30 : chk 1152921504606846976 40 877327148145626274 878387835929864575 0 2305843009213693952 = true := by decide +kernel
theorem b31 : chk 1152921504606846976 40 878387835929864574 879436994499056805 0 2305843009213693952 = true := by decide +kernel
theorem b32 : chk 1152921504606846976 40 879436994499056804 880486153068249036 0 2305843009213693952 = true := by decide +kernel
theorem b33 : chk 1152921504606846976 40 880486153068249035 882584470206633498 0 2305843009213693952 = true := by decide +kernel
theorem b34 : chk 1152921504606846976 40 882584470206633497 884659728914925822 0 2305843009213693952 = true := by decide +kernel
theorem b35 : chk 1152921504606846976 40 884659728914925821 886723458408172078 0 2305843009213693952 = true := by decide +kernel
theorem b36 : chk 1152921504606846976 40 886723458408172077 888775658686372266 0 2305843009213693952 = true := by decide +kernel
theorem b37 : chk 1152921504606846976 40 888775658686372265 890804800534480317 0 2305843009213693952 = true := by decide +kernel
theorem b38 : chk 1152921504606846976 40 890804800534480316 894840025800604281 0 2305843009213693952 = true := by decide +kernel
theorem b39 : chk 1152921504606846976 40 894840025800604280 898817604991497903 0 2305843009213693952 = true := by decide +kernel
theorem b40 : chk 1152921504606846976 40 898817604991497902 906645942007778394 0 2305843009213693952 = true := by decide +kernel
theorem b41 : chk 1152921504606846976 40 906645942007778393 921829918223450569 0 2305843009213693952 = true := by decide +kernel
theorem b42 : chk 1152921504606846976 40 921829918223450568 1035738562878607050 0 2305843009213693952 = true := by decide +kernel
theorem b43 : chk 1152921504606846976 40 1035738562878607049 1149647207533763531 0 2305843009213693952 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- The computer step: `P > 0` on the box `10/19 ≤ r ≤ 0.99716`, `0 < h ≤ 2`, all `T ≥ 0`. -/
theorem box_pos {r h T : ℝ} (h1 : 10/19 ≤ r) (h2 : r ≤ 99716/100000) (hh : 0 < h) (hh2 : h ≤ 2)
    (hT : 0 ≤ T) : 0 < k0 r + k1 r h * T + k2 r h * T^2 + k3 r h * T^3 := by
  have hS : 0 < 1152921504606846976 := by norm_num
  have key : ∀ (a b : ℕ), 0 < a → b < 1152921504606846976 → a ≤ b → chk 1152921504606846976 40 a b 0 2305843009213693952 = true →
      (a:ℝ)/(1152921504606846976:ℕ) ≤ r → r ≤ (b:ℝ)/(1152921504606846976:ℕ) →
      0 < k0 r + k1 r h * T + k2 r h * T^2 + k3 r h * T^3 := by
    intro a b ha hb hab hc g1 g2
    exact chk_sound hS 40 ha hb hab hc g1 g2 hh (by simpa using hh.le) (by norm_num; linarith) hT
  rcases le_total r (64402/100000) with g0 | g0
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b0 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (68816/100000) with g1 | g1
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b1 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (70747/100000) with g2 | g2
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b2 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (71652/100000) with g3 | g3
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b3 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (72529/100000) with g4 | g4
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b4 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (72953/100000) with g5 | g5
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b5 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (73371/100000) with g6 | g6
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b6 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (73576/100000) with g7 | g7
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b7 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (73780/100000) with g8 | g8
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b8 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (73982/100000) with g9 | g9
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b9 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (74183/100000) with g10 | g10
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b10 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (74382/100000) with g11 | g11
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b11 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (74480/100000) with g12 | g12
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b12 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (74578/100000) with g13 | g13
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b13 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (74676/100000) with g14 | g14
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b14 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (74773/100000) with g15 | g15
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b15 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (74870/100000) with g16 | g16
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b16 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (74967/100000) with g17 | g17
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b17 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (75063/100000) with g18 | g18
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b18 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (75159/100000) with g19 | g19
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b19 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (75254/100000) with g20 | g20
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b20 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (75349/100000) with g21 | g21
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b21 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (75444/100000) with g22 | g22
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b22 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (75538/100000) with g23 | g23
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b23 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (75632/100000) with g24 | g24
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b24 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (75726/100000) with g25 | g25
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b25 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (75819/100000) with g26 | g26
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b26 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (75912/100000) with g27 | g27
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b27 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (76004/100000) with g28 | g28
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b28 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (76096/100000) with g29 | g29
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b29 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (76188/100000) with g30 | g30
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b30 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (76279/100000) with g31 | g31
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b31 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (76370/100000) with g32 | g32
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b32 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (76552/100000) with g33 | g33
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b33 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (76732/100000) with g34 | g34
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b34 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (76911/100000) with g35 | g35
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b35 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (77089/100000) with g36 | g36
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b36 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (77265/100000) with g37 | g37
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b37 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (77615/100000) with g38 | g38
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b38 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (77960/100000) with g39 | g39
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b39 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (78639/100000) with g40 | g40
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b40 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (79956/100000) with g41 | g41
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b41 (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total r (89836/100000) with g42 | g42
  · exact key _ _ (by norm_num) (by norm_num) (by norm_num) b42 (by norm_num; linarith) (by norm_num; linarith)
  exact key _ _ (by norm_num) (by norm_num) (by norm_num) b43 (by norm_num; linarith) (by norm_num; linarith)

open Real

/-! ### `s` and `C` for real `ε`, and their monotonicity -/

/-- `s(x) = (x^{1-ε} + ε x²)/(1+ε)` -/
noncomputable def sR (e x : ℝ) : ℝ := (x^(1-e) + e*x^2)/(1+e)
/-- `C(x) = (x^{2k} - x^k)/k`, `k = 1+ε` -/
noncomputable def cR (e x : ℝ) : ℝ := (x^(2*(1+e)) - x^(1+e))/(1+e)

theorem sR_mono {e e' x : ℝ} (h0 : 0 ≤ e) (h : e ≤ e') (hx : 0 < x) : sR e x ≤ sR e' x := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => exp (-(log x) * t)) := by
    have := convexOn_exp.comp_linearMap (LinearMap.lsmul ℝ ℝ (-(log x)))
    simpa [Function.comp_def] using this
  have hs := hconv.secant_mono (a := -1) (x := e) (y := e') (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) (by linarith) (by linarith) h
  have form : ∀ t : ℝ, 0 ≤ t → sR t x = x * (x + (exp (-(log x) * t) - exp (-(log x) * (-1)))/(t - (-1))) := by
    intro t ht
    have e1 : exp (-(log x) * (-1)) = x := by rw [neg_mul_neg, mul_one, exp_log hx]
    have e2 : x^(1-t) = x * exp (-(log x) * t) := by
      rw [rpow_def_of_pos hx]
      nth_rewrite 2 [← exp_log hx]
      rw [← exp_add]; congr 1; ring
    unfold sR; rw [e1, e2]
    have : (1:ℝ) + t ≠ 0 := by linarith
    have h2 : t - (-1) ≠ 0 := by intro h; apply this; linarith
    field_simp; ring
  rw [form e h0, form e' (h0.trans h)]
  gcongr

theorem hH_mono {y y' : ℝ} (hy : y ≠ 0) (hy' : y' ≠ 0) (h : y ≤ y') :
    (exp (2*y) - exp y)/y ≤ (exp (2*y') - exp y')/y' := by
  have hs := convexOn_exp.secant_mono (a := 0) (x := y) (y := y') (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) hy hy' h
  simp only [exp_zero, sub_zero] at hs
  have hp : 0 ≤ (exp y - 1)/y := by
    rcases lt_or_gt_of_ne hy with g | g
    · exact div_nonneg_of_nonpos (by have := exp_le_one_iff.2 g.le; linarith) g.le
    · exact div_nonneg (by have := one_lt_exp_iff.2 g; linarith) g.le
  have f : ∀ z : ℝ, (exp (2*z) - exp z)/z = exp z * ((exp z - 1)/z) := by
    intro z; rw [two_mul, exp_add]; ring
  rw [f, f]
  exact mul_le_mul (exp_le_exp.2 h) hs hp (exp_pos _).le

theorem cR_mono {e e' x : ℝ} (h0 : 0 ≤ e) (h : e ≤ e') (hx : 0 < x) : cR e x ≤ cR e' x := by
  have hk : 0 < 1 + e := by linarith
  have hk' : 0 < 1 + e' := by linarith
  have form : ∀ t : ℝ, 0 < 1 + t → log x ≠ 0 →
      cR t x = log x * ((exp (2*(log x*(1+t))) - exp (log x*(1+t)))/(log x*(1+t))) := by
    intro t ht hl
    unfold cR
    rw [rpow_def_of_pos hx, rpow_def_of_pos hx]
    have : log x * (2*(1+t)) = 2*(log x*(1+t)) := by ring
    rw [this]; field_simp
  by_cases hl : log x = 0
  · have : x = 1 := by
      rcases log_eq_zero.1 hl with h | h | h <;> linarith
    subst this; simp [cR]
  · rw [form e hk hl, form e' hk' hl]
    rcases lt_or_gt_of_ne hl with g | g
    · apply mul_le_mul_of_nonpos_left _ g.le
      exact hH_mono (mul_ne_zero hl hk'.ne') (mul_ne_zero hl hk.ne')
        (mul_le_mul_of_nonpos_left (by linarith) g.le)
    · apply mul_le_mul_of_nonneg_left _ g.le
      exact hH_mono (mul_ne_zero hl hk.ne') (mul_ne_zero hl hk'.ne')
        (mul_le_mul_of_nonneg_left (by linarith) g.le)

theorem sR_zero {x : ℝ} : sR 0 x = x := by simp [sR]
theorem cR_zero {x : ℝ} : cR 0 x = x^2 - x := by
  unfold cR; norm_num

theorem sR_18 {r : ℝ} (hr : 0 < r) : sR (1/18) (r^18) = (18*r^17 + r^36)/19 := by
  unfold sR
  have : ((r^18 : ℝ))^((1:ℝ) - 1/18) = r^17 := by
    rw [← rpow_natCast r 18, ← rpow_mul hr.le, ← rpow_natCast r 17]; congr 1; norm_num
  rw [this]; ring

theorem cR_18 {r : ℝ} (hr : 0 < r) : cR (1/18) (r^18) = cc r := by
  unfold cR cc
  have a : ((r^18 : ℝ))^((1:ℝ) + 1/18) = r^19 := by
    rw [← rpow_natCast r 18, ← rpow_mul hr.le, ← rpow_natCast r 19]; congr 1; norm_num
  have b : ((r^18 : ℝ))^(2*((1:ℝ) + 1/18)) = (r^19)^2 := by
    rw [mul_comm, rpow_mul (by positivity), a]; norm_num
  rw [a, b]; ring

/-! ### `P > 0` for `N = 18` -/

theorem PP_eq_k {r h T : ℝ} (hr : 0 < r) (hh : 0 < h) :
    PP (r^18) ((18*r^17 + r^36)/19) (cc r) h T = k0 r + k1 r h * T + k2 r h * T^2 + k3 r h * T^3 := by
  have hs : (18*r^17 + r^36)/19 = r^18*(1 + ps r) := by unfold ps; field_simp; ring
  rw [hs]
  unfold PP k0 k1 k2 k3 gg
  have hx : 0 < r^18 := by positivity
  generalize r^18 = x at *
  generalize ps r = p
  generalize cc r = c
  have hw : 1 + h ≠ 0 := by linarith
  field_simp
  ring

theorem gap_near_one {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hx : 95/100 ≤ r^18) :
    r^18 + 25/1000*(1 - r^18)^2 ≤ (18*r^17 + r^36)/19 := by
  have h17 : r^18 ≤ r^17 := pow_le_pow_of_le_one hr.le hr1.le (by norm_num)
  have hd : 1 - r^18 ≤ 18*(1-r) := by
    have := pow_sub_le hr hr1.le le_rfl 18
    simpa using this
  have hd0 : 0 ≤ 1 - r^18 := by have := pow_le_one₀ (n := 18) hr.le hr1.le; linarith
  have hsum : 171*r^17 ≤ 18 + 17*r + 16*r^2 + 15*r^3 + 14*r^4 + 13*r^5 + 12*r^6 + 11*r^7 + 10*r^8
      + 9*r^9 + 8*r^10 + 7*r^11 + 6*r^12 + 5*r^13 + 4*r^14 + 3*r^15 + 2*r^16 + r^17 := by
    have p : ∀ n : ℕ, n ≤ 17 → r^17 ≤ r^n := fun n hn => pow_le_pow_of_le_one hr.le hr1.le hn
    have := p 0 (by norm_num); have := p 1 (by norm_num); have := p 2 (by norm_num)
    have := p 3 (by norm_num); have := p 4 (by norm_num); have := p 5 (by norm_num)
    have := p 6 (by norm_num); have := p 7 (by norm_num); have := p 8 (by norm_num)
    have := p 9 (by norm_num); have := p 10 (by norm_num); have := p 11 (by norm_num)
    have := p 12 (by norm_num); have := p 13 (by norm_num); have := p 14 (by norm_num)
    have := p 15 (by norm_num); have := p 16 (by norm_num)
    simp only [pow_zero, pow_one] at *
    linarith
  have hid : 18 + r^19 - 19*r = (1-r)^2*(18 + 17*r + 16*r^2 + 15*r^3 + 14*r^4 + 13*r^5 + 12*r^6
      + 11*r^7 + 10*r^8 + 9*r^9 + 8*r^10 + 7*r^11 + 6*r^12 + 5*r^13 + 4*r^14 + 3*r^15 + 2*r^16 + r^17) := by
    ring
  have h1 : (1-r)^2*(171*(95/100)) ≤ 18 + r^19 - 19*r := by
    rw [hid]; gcongr; linarith
  have h2 : (1 - r^18)^2 ≤ (18*(1-r))^2 := by gcongr
  have h3 : (95/100)*((1-r)^2*(171*(95/100))) ≤ r^17*(18 + r^19 - 19*r) := by
    apply mul_le_mul (by linarith) h1 (by positivity) (by positivity)
  have e : (18*r^17 + r^36)/19 - r^18 = r^17*(18 + r^19 - 19*r)/19 := by ring
  have : 25/1000*(1 - r^18)^2 ≤ (18*r^17 + r^36)/19 - r^18 := by rw [e]; nlinarith [sq_nonneg (1-r)]
  linarith

theorem PP18_pos {r h T : ℝ} (hr : 0 < r) (hh : 0 < h) (hT : 0 < T) :
    0 < PP (r^18) ((18*r^17 + r^36)/19) (cc r) h T := by
  have hx : 0 < r^18 := by positivity
  have hs : r^18 ≤ (18*r^17 + r^36)/19 := by
    rw [← sR_18 hr]
    calc r^18 = sR 0 (r^18) := sR_zero.symm
      _ ≤ _ := sR_mono le_rfl (by norm_num) hx
  have hC : (r^18)^2 - r^18 ≤ cc r := by
    rw [← cR_18 hr, ← cR_zero]
    exact cR_mono le_rfl (by norm_num) hx
  rcases le_or_gt 1 (r^18) with g1 | g1
  · exact regA g1 hs hC hh hT
  have hr1 : r < 1 := by
    by_contra hc
    exact absurd (one_le_pow₀ (n := 18) (not_lt.1 hc)) (not_le.2 g1)
  rcases le_or_gt (95/100) (r^18) with g2 | g2
  · exact regB g2 g1 (gap_near_one hr hr1 g2) hC hh hT
  rcases le_or_gt 2 h with g3 | g3
  · exact regC hx g1 hs hC g3 hT
  rcases le_or_gt r (10/19) with g4 | g4
  · have hx1 : r^18 ≤ 1/100 := by
      calc r^18 ≤ (10/19:ℝ)^18 := by gcongr
        _ ≤ _ := by norm_num
    have : 9/5*r^18 ≤ (18*r^17 + r^36)/19 := by
      have : r^18 = r*r^17 := by ring
      have h2 : r*r^17 ≤ 10/19*r^17 := by gcongr
      have h3 : 0 < r^36 := by positivity
      rw [this]; linarith
    exact regD hx hx1 this hC hh hT
  · rw [PP_eq_k hr hh]
    refine box_pos g4.le ?_ hh g3.le hT.le
    by_contra hc
    have : (99716/100000:ℝ)^18 ≤ r^18 := by gcongr; exact (not_le.1 hc).le
    have h2 : (95/100:ℝ) < (99716/100000)^18 := by norm_num
    linarith

/-! ### The verification function and the pointwise inequality -/

/-- the function `G` of the note -/
noncomputable def G (v y : ℝ) : ℝ :=
  if v ≤ 0 then (y-v)*(1+v^2/2)
  else if y ≤ v then (y-v) - v/2*(y-v)^2 else 2*y*(y-v)/(2*y+v^2*(y-v))
/-- its `v`-derivative -/
noncomputable def Gv (v y : ℝ) : ℝ :=
  if v ≤ 0 then -(1+v^2/2) + (y-v)*v
  else if y ≤ v then -1 - (y-v)^2/2 + v*(y-v)
  else (-(2*y)*(2*y+v^2*(y-v)) - 2*y*(y-v)*(2*v*(y-v) - v^2))/(2*y+v^2*(y-v))^2
/-- its `y`-derivative -/
noncomputable def Gy (v y : ℝ) : ℝ :=
  if v ≤ 0 then 1+v^2/2
  else if y ≤ v then 1 - v*(y-v)
  else ((2*(y-v)+2*y)*(2*y+v^2*(y-v)) - 2*y*(y-v)*(2+v^2))/(2*y+v^2*(y-v))^2

/-- `𝓕 = L + G_v + G_y/x - v G` -/
noncomputable def FF (e v y x : ℝ) : ℝ :=
  y^2*sR e x - v*y*x + cR e x + Gv v y + Gy v y/x - v*G v y

theorem case_neg {x s C v y : ℝ} (hx : 0 < x) (hs : x ≤ s) (hC : x^2 - x ≤ C) (hv : v < 0) (hy : 0 < y) :
    0 < y^2*s - v*y*x + C + (-(1+v^2/2) + (y-v)*v) + (1+v^2/2)/x - v*((y-v)*(1+v^2/2)) := by
  obtain ⟨w, rfl⟩ : ∃ w, v = -w := ⟨-v, by ring⟩
  have hw : 0 < w := by linarith
  have h0 := c0_ge hx hC
  have e : y^2*s - (-w)*y*x + C + (-(1+(-w)^2/2) + (y-(-w))*(-w)) + (1+(-w)^2/2)/x
      - (-w)*((y-(-w))*(1+(-w)^2/2))
      = y^2*s + w*y*x + (C + 1/x - 1) + w^2/2*(1/x - 1) + w^4/2 + w^3*y/2 := by field_simp; ring
  rw [e]
  have a1 : 0 < y^2*s := by have : 0 < s := by linarith
                            positivity
  have a2 : 0 < w*y*x := by positivity
  have a3 : 0 < w^3*y := by positivity
  have key : 0 ≤ (x-1)^2*(1+1/x) + w^2/2*(1/x - 1) + w^4/2 := by
    have : (x-1)^2*(1+1/x) + w^2/2*(1/x - 1) + w^4/2
        = ((x-1)^2*(x+1) - w^2/2*(x-1) + w^4/2*x)/x := by field_simp; ring
    rw [this]
    apply div_nonneg _ hx.le
    nlinarith [sq_nonneg (w^2 - (x-1)), sq_nonneg (w^2), sq_nonneg (x-1), mul_nonneg hx.le (sq_nonneg (x-1)),
      mul_nonneg hx.le (sq_nonneg (w^2 - (x-1)/2)), mul_nonneg hx.le (sq_nonneg (w^2)), sq_nonneg (w^2/2 - (x-1))]
  linarith

theorem case_low {x s C v y : ℝ} (hx : 0 < x) (hs : x ≤ s) (hC : x^2 - x ≤ C) (hy : 0 < y) (hyv : y ≤ v) :
    0 ≤ y^2*s - v*y*x + C + (-1 - (y-v)^2/2 + v*(y-v)) + (1 - v*(y-v))/x - v*((y-v) - v/2*(y-v)^2) ∧
    (y^2*s - v*y*x + C + (-1 - (y-v)^2/2 + v*(y-v)) + (1 - v*(y-v))/x - v*((y-v) - v/2*(y-v)^2) = 0 →
      y = v ∧ x = 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, y = v - d := ⟨v - y, by ring⟩
  have hd : 0 ≤ d := by linarith
  have hv : 0 < v := by linarith
  have h0 := c0_ge hx hC
  have hq : (v-d)^2*x ≤ (v-d)^2*s := by gcongr
  set Z := (v-d)^2*s - v*(v-d)*x + C + (-1 - (v-d-v)^2/2 + v*(v-d-v)) + (1 - v*(v-d-v))/x
      - v*((v-d-v) - v/2*(v-d-v)^2) with hZ
  have low : (x-1)^2*(1+1/x) - v*d*(x-1)*(1+1/x) + d^2*(x - 1/2 + v^2/2) ≤ Z := by
    have : Z = (v-d)^2*s - (v-d)^2*x + (C + 1/x - 1) - v*d*(x-1)*(1+1/x) + d^2*(x - 1/2 + v^2/2) := by
      rw [hZ]; field_simp; ring
    linarith
  have hi : 0 < 1/x := by positivity
  have low2 : (min 1 (1/2)) * 0 ≤ Z ∧ ((x ≠ 1 ∨ d ≠ 0) → 0 < Z) := by
    rcases le_or_gt 1 x with g | g
    · have hi1 : 1/x ≤ 1 := by rw [div_le_one hx]; exact g
      have e : (x-1)^2*(1+1/x) - v*d*(x-1)*(1+1/x) + d^2*(x - 1/2 + v^2/2)
          = (1+1/x)*(x-1-v*d/2)^2 + d^2*(x-1/2) + d^2*(v^2/4*(1-1/x)) := by ring
      have b1 : 0 ≤ (1+1/x)*(x-1-v*d/2)^2 := by positivity
      have b2 : 0 ≤ d^2*(v^2/4*(1-1/x)) := by have := sub_nonneg.2 hi1; positivity
      have b3 : d^2*(1/2) ≤ d^2*(x-1/2) := by gcongr; linarith
      refine ⟨by nlinarith [sq_nonneg d], fun hne => ?_⟩
      by_cases hd0 : d = 0
      · have hx1 : x ≠ 1 := hne.resolve_right (not_not.2 hd0)
        have : 0 < (x-1)^2 := by have := sub_ne_zero.2 hx1; positivity
        have : 0 < (x-1)^2*(1+1/x) := by positivity
        rw [hd0] at low; linarith
      · have : 0 < d^2 := by positivity
        linarith
    · have hi1 : 1 ≤ 1/x := by rw [le_div_iff₀ hx]; linarith
      have vd : d^2 ≤ v*d := by nlinarith
      have b1 : 2*(1-x)^2 ≤ (x-1)^2*(1+1/x) := by nlinarith [sq_nonneg (x-1)]
      have b2 : 2*d^2*(1-x) ≤ v*d*(1-x)*(1+1/x) := by
        have : d^2*(1-x) ≤ v*d*(1-x) := by gcongr
        have h' : 0 ≤ v*d*(1-x) := le_trans (by have := sub_nonneg.2 g.le; positivity) this
        nlinarith
      have b3 : 0 ≤ d^2*(v^2/2) := by positivity
      have : 2*(1-x)^2 + d^2/2 ≤ Z := by nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.2 g.le)]
      have h1 : 0 < (1-x)^2 := by have := sub_pos.2 g; positivity
      exact ⟨by nlinarith [sq_nonneg d], fun _ => by nlinarith [sq_nonneg d]⟩
  refine ⟨by simpa using low2.1, fun hz => ?_⟩
  by_contra hne
  have : x ≠ 1 ∨ d ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne ⟨by rw [hc.2]; ring, hc.1⟩
  exact absurd hz (low2.2 this).ne'

theorem case_high {x s C v y : ℝ} (hx : 0 < x) (hv : 0 < v) (hyv : v < y) :
    y^2*s - v*y*x + C + (-(2*y)*(2*y+v^2*(y-v)) - 2*y*(y-v)*(2*v*(y-v) - v^2))/(2*y+v^2*(y-v))^2
      + ((2*(y-v)+2*y)*(2*y+v^2*(y-v)) - 2*y*(y-v)*(2+v^2))/(2*y+v^2*(y-v))^2/x
      - v*(2*y*(y-v)/(2*y+v^2*(y-v)))
    = PP x s C ((y-v)/v) (v^2*(y-v)/(2*y)) / (1 + v^2*(y-v)/(2*y))^2 := by
  have hy : 0 < y := hv.trans hyv
  have hd : 0 < y - v := sub_pos.2 hyv
  have hD : 0 < 2*y + v^2*(y-v) := by positivity
  have e1 : 1 + v^2*(y-v)/(2*y) = (2*y + v^2*(y-v))/(2*y) := by field_simp
  have e2 : 1 + (y-v)/v = y/v := by field_simp; ring
  unfold PP
  rw [e1, e2]
  obtain ⟨d, rfl⟩ : ∃ d, y = v + d := ⟨y - v, by ring⟩
  have hd' : 0 < d := by linarith
  have e3 : v + d - v = d := by ring
  rw [e3] at *
  field_simp
  ring

/-- **The certificate lemma of the note**, for every `N ≤ 18` (indeed every real `ε ≥ 1/18`):
`𝓕 ≥ 0` for `x > 0`, `y > 0`, `v ≠ 0`, with equality only at `v > 0`, `y = v`, `x = 1`. -/
theorem certificate {e v y x : ℝ} (he : 1/18 ≤ e) (hx : 0 < x) (hy : 0 < y) (hv : v ≠ 0) :
    0 ≤ FF e v y x ∧ (FF e v y x = 0 → 0 < v ∧ y = v ∧ x = 1) := by
  have he0 : 0 ≤ e := by linarith
  have hs : x ≤ sR e x := by
    calc x = sR 0 x := sR_zero.symm
      _ ≤ _ := sR_mono le_rfl he0 hx
  have hC : x^2 - x ≤ cR e x := by rw [← cR_zero]; exact cR_mono le_rfl he0 hx
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · have : 0 < FF e v y x := by
      unfold FF Gv Gy G
      rw [ite_eq_left hneg.le, ite_eq_left hneg.le, ite_eq_left hneg.le]
      exact case_neg hx hs hC hneg hy
    exact ⟨this.le, fun h => absurd h this.ne'⟩
  · rcases le_or_gt y v with hyv | hyv
    · have := case_low hx hs hC hy hyv
      unfold FF Gv Gy G
      rw [ite_eq_right (not_le.2 hpos), ite_eq_right (not_le.2 hpos), ite_eq_right (not_le.2 hpos), ite_eq_left hyv, ite_eq_left hyv,
        ite_eq_left hyv]
      exact ⟨this.1, fun h => ⟨hpos, this.2 h⟩⟩
    · have : 0 < FF e v y x := by
        have mono : FF (1/18) v y x ≤ FF e v y x := by
          have a := sR_mono (by norm_num) he hx
          have b := cR_mono (by norm_num) he hx
          have : y^2*sR (1/18) x ≤ y^2*sR e x := by gcongr
          unfold FF; linarith
        refine lt_of_lt_of_le ?_ mono
        unfold FF Gv Gy G
        rw [ite_eq_right (not_le.2 hpos), ite_eq_right (not_le.2 hpos), ite_eq_right (not_le.2 hpos), ite_eq_right (not_le.2 hyv),
          ite_eq_right (not_le.2 hyv), ite_eq_right (not_le.2 hyv), case_high hx hpos hyv]
        have hd : 0 < y - v := sub_pos.2 hyv
        obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ x = r^18 :=
          ⟨x^((1:ℝ)/18), by positivity, by
            rw [← rpow_natCast, ← rpow_mul hx.le]; norm_num⟩
        rw [sR_18 hr, cR_18 hr]
        have := PP18_pos hr (div_pos hd hpos) (T := v^2*(y-v)/(2*y)) (by positivity)
        positivity
      exact ⟨this.le, fun h => absurd h this.ne'⟩

/-- the same for integers `1 ≤ N ≤ 18`, `ε = 1/N` -/
theorem certificate_nat {N : ℕ} (h1 : 1 ≤ N) (h2 : N ≤ 18) {v y x : ℝ} (hx : 0 < x) (hy : 0 < y) (hv : v ≠ 0) :
    0 ≤ FF (1/N) v y x ∧ (FF (1/N) v y x = 0 → 0 < v ∧ y = v ∧ x = 1) := by
  apply certificate _ hx hy hv
  have a : (0:ℝ) < N := by exact_mod_cast h1
  have b : (N:ℝ) ≤ 18 := by exact_mod_cast h2
  exact one_div_le_one_div_of_le a b

/-! ### `Gv` and `Gy` are the partial derivatives of `G` -/

theorem hasDerivAt_G_y {v y : ℝ} (hv : v ≠ 0) (hy : 0 < y) : HasDerivAt (fun t => G v t) (Gy v y) y := by
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · have e : (fun t => G v t) = fun t => (t-v)*(1+v^2/2) := by
      funext t; unfold G; rw [ite_eq_left hneg.le]
    rw [e]; unfold Gy; rw [ite_eq_left hneg.le]
    simpa using ((hasDerivAt_id y).sub_const v).mul_const (1+v^2/2)
  have hnv := not_le.2 hpos
  have f2 : ∀ t : ℝ, HasDerivAt (fun t => (t-v) - v/2*(t-v)^2) (1 - v*(t-v)) t := by
    intro t
    have h1 := (hasDerivAt_id t).sub_const v
    have := h1.sub ((h1.pow 2).const_mul (v/2))
    refine this.congr_deriv ?_
    simp; ring
  have f3 : ∀ t : ℝ, v ≤ t → HasDerivAt (fun t => 2*t*(t-v)/(2*t+v^2*(t-v)))
      (((2*(t-v)+2*t)*(2*t+v^2*(t-v)) - 2*t*(t-v)*(2+v^2))/(2*t+v^2*(t-v))^2) t := by
    intro t ht
    have h1 := (hasDerivAt_id t).sub_const v
    have hD : 2*t+v^2*(t-v) ≠ 0 := by
      have := mul_nonneg (sq_nonneg v) (sub_nonneg.2 ht); have : 0 < t := hpos.trans_le ht
      positivity
    have := (((hasDerivAt_id t).const_mul 2).mul h1).div
      (((hasDerivAt_id t).const_mul 2).add (h1.const_mul (v^2))) hD
    refine this.congr_deriv ?_
    simp
  have g2 : ∀ t, t ≤ v → G v t = (t-v) - v/2*(t-v)^2 := by
    intro t ht; unfold G; rw [ite_eq_right hnv, ite_eq_left ht]
  have g3 : ∀ t, v ≤ t → G v t = 2*t*(t-v)/(2*t+v^2*(t-v)) := by
    intro t ht
    rcases ht.lt_or_eq with h | h
    · unfold G; rw [ite_eq_right hnv, ite_eq_right (not_le.2 h)]
    · subst h; rw [g2 v le_rfl]; simp
  rcases lt_trichotomy y v with h | h | h
  · have : Gy v y = 1 - v*(y-v) := by unfold Gy; rw [ite_eq_right hnv, ite_eq_left h.le]
    rw [this]
    refine (f2 y).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht using g2 t (le_of_lt ht)
  · subst h
    have e : Gy y y = 1 := by unfold Gy; rw [ite_eq_right hnv, ite_eq_left le_rfl]; ring
    rw [e, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := y)]
    apply HasDerivWithinAt.union
    · have := (f2 y).hasDerivWithinAt (s := Set.Iic y)
      refine (this.congr (fun t ht => g2 t ht) (g2 y le_rfl)).congr_deriv ?_
      ring
    · have := (f3 y le_rfl).hasDerivWithinAt (s := Set.Ici y)
      refine (this.congr (fun t ht => g3 t ht) (g3 y le_rfl)).congr_deriv ?_
      field_simp; ring
  · have : Gy v y = ((2*(y-v)+2*y)*(2*y+v^2*(y-v)) - 2*y*(y-v)*(2+v^2))/(2*y+v^2*(y-v))^2 := by
      unfold Gy; rw [ite_eq_right hnv, ite_eq_right (not_le.2 h)]
    rw [this]
    refine (f3 y h.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with t ht using g3 t (le_of_lt ht)

theorem hasDerivAt_G_v {v y : ℝ} (hv : v ≠ 0) (hy : 0 < y) : HasDerivAt (fun t => G t y) (Gv v y) v := by
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · have f1 : HasDerivAt (fun t => (y-t)*(1+t^2/2)) (-(1+v^2/2) + (y-v)*v) v := by
      have := ((hasDerivAt_id v).const_sub y).mul ((((hasDerivAt_id v).pow 2).div_const 2).const_add 1)
      refine this.congr_deriv ?_
      simp
    have : Gv v y = -(1+v^2/2) + (y-v)*v := by unfold Gv; rw [ite_eq_left hneg.le]
    rw [this]
    refine f1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with t ht
    unfold G; rw [ite_eq_left (le_of_lt ht)]
  have hnv := not_le.2 hpos
  have f2 : ∀ t : ℝ, HasDerivAt (fun t => (y-t) - t/2*(y-t)^2) (-1 - (y-t)^2/2 + t*(y-t)) t := by
    intro t
    have h1 := (hasDerivAt_id t).const_sub y
    have := h1.sub (((hasDerivAt_id t).div_const 2).mul (h1.pow 2))
    refine this.congr_deriv ?_
    simp; ring
  have f3 : ∀ t : ℝ, t ≤ y → HasDerivAt (fun t => 2*y*(y-t)/(2*y+t^2*(y-t)))
      ((-(2*y)*(2*y+t^2*(y-t)) - 2*y*(y-t)*(2*t*(y-t) - t^2))/(2*y+t^2*(y-t))^2) t := by
    intro t ht
    have h1 := (hasDerivAt_id t).const_sub y
    have hD : 2*y+t^2*(y-t) ≠ 0 := by
      have := mul_nonneg (sq_nonneg t) (sub_nonneg.2 ht)
      positivity
    have := (h1.const_mul (2*y)).div ((((hasDerivAt_id t).pow 2).mul h1).const_add (2*y)) hD
    refine this.congr_deriv ?_
    simp; ring
  have g2 : ∀ t, 0 < t → y ≤ t → G t y = (y-t) - t/2*(y-t)^2 := by
    intro t h0 ht; unfold G; rw [ite_eq_right (not_le.2 h0), ite_eq_left ht]
  have g3 : ∀ t, 0 < t → t ≤ y → G t y = 2*y*(y-t)/(2*y+t^2*(y-t)) := by
    intro t h0 ht
    rcases ht.lt_or_eq with h | h
    · unfold G; rw [ite_eq_right (not_le.2 h0), ite_eq_right (not_le.2 h)]
    · subst h; rw [g2 t h0 le_rfl]; simp
  rcases lt_trichotomy v y with h | h | h
  · have : Gv v y = (-(2*y)*(2*y+v^2*(y-v)) - 2*y*(y-v)*(2*v*(y-v) - v^2))/(2*y+v^2*(y-v))^2 := by
      unfold Gv; rw [ite_eq_right hnv, ite_eq_right (not_le.2 h)]
    rw [this]
    refine (f3 v h.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hpos h] with t ht using g3 t ht.1 ht.2.le
  · subst h
    have e : Gv v v = -1 := by unfold Gv; rw [ite_eq_right hnv, ite_eq_left le_rfl]; ring
    have hu : Set.Ioc 0 v ∪ Set.Ici v = Set.Ioi 0 := Set.Ioc_union_Ici_eq_Ioi hpos
    rw [e]
    refine HasDerivWithinAt.hasDerivAt (s := Set.Ioi 0) ?_ (Ioi_mem_nhds hpos)
    rw [← hu]
    apply HasDerivWithinAt.union
    · have := (f3 v le_rfl).hasDerivWithinAt (s := Set.Ioc 0 v)
      refine (this.congr (fun t ht => g3 t ht.1 ht.2) (g3 v hpos le_rfl)).congr_deriv ?_
      field_simp; ring
    · have := (f2 v).hasDerivWithinAt (s := Set.Ici v)
      refine (this.congr (fun t ht => g2 t (hpos.trans_le ht) ht) (g2 v hpos le_rfl)).congr_deriv ?_
      ring
  · have : Gv v y = -1 - (y-v)^2/2 + v*(y-v) := by unfold Gv; rw [ite_eq_right hnv, ite_eq_left h.le]
    rw [this]
    refine (f2 v).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with t ht using g2 t (hy.trans ht) (le_of_lt ht)

/-- the certificate stated with the actual partial derivatives of `G` -/
theorem certificate_deriv {N : ℕ} (h1 : 1 ≤ N) (h2 : N ≤ 18) {v y x : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hv : v ≠ 0) :
    0 ≤ y^2*sR (1/N) x - v*y*x + cR (1/N) x + deriv (fun t => G t y) v
      + deriv (fun t => G v t) y / x - v*G v y := by
  rw [(hasDerivAt_G_v hv hy).deriv, (hasDerivAt_G_y hv hy).deriv]
  exact (certificate_nat h1 h2 hx hy hv).1

end V77KyleCertificate

#print axioms V77KyleCertificate.certificate_nat
#print axioms V77KyleCertificate.certificate_deriv
