import PublicationRevision95f3

/-!
# Paper 1, Revision 95f4: the printed dealer roots, budgets and slopes

The examples of Main Sections 5 and 7.5, Online Supplement Section S-sec:eqcut (checks (b), (c), (f) and the paragraph
on
both equilibrium roots), Section S-sec:exactrate (the realization at spacing 0.05) and the one-group example of the
Technical Appendix on unknown dealer primitives. `|x - p| ≤ e` with `e` half a unit of the last printed digit is the
rounding statement for the printed number `p`.
-/

namespace Paper1Revision95F

open Set CurrentMM

/-! ## Enclosures of the dealer equation -/

namespace Iv

def kappa (a A f x X : Iv) : Iv :=
  div (mul X (sub (sub X a) (sqrt (sub (pow (sub X a) 2) (mul (mul (mul (frac 4 1) (pow A 2)) f) x)))))
    (mul (mul (frac 2 1) A) x)

def fcut (a A f x th : Iv) (S : Iv → Iv) (X : Iv) : Iv :=
  add (sub X (frac 1 1)) (mul (mul th (kappa a A f x X)) (S X))

def post (a : Iv) (S : Iv → Iv) (X : Iv) : Iv :=
  sub (frac 1 1) (div (mul (sub (frac 1 1) (div a X)) (S (frac 1 1))) (S X))

/-- Derivative of the dealer equation; `T` encloses `∑ w_i / (D - r_i)^2`. -/
def dfcut (a A f x th : Iv) (S T : Iv → Iv) (X : Iv) : Iv :=
  let q := sqrt (sub (pow (sub X a) 2) (mul (mul (mul (frac 4 1) (pow A 2)) f) x))
  add (frac 1 1) (mul th (add (mul (div (add (sub (sub X a) q) (mul X (sub (frac 1 1) (div (sub X a) q))))
    (mul (mul (frac 2 1) A) x)) (S X)) (mul (kappa a A f x X) (neg (T X)))))

def dmin (a A f x : Iv) : Iv := add a (mul (mul (frac 2 1) A) (sqrt (mul f x)))

end Iv

section Enclosures

variable {a A f x th D : ℝ} {a' A' f' x' th' X : Iv}

theorem In.kappa (ha : In a a') (hA : In A A') (hf : In f f') (hx : In x x') (hD : In D X) :
    In (p1KappaMinus a A f x D) (Iv.kappa a' A' f' x' X) := by
  unfold p1KappaMinus Iv.kappa
  enc

theorem In.dealerMin (ha : In a a') (hA : In A A') (hf : In f f') (hx : In x x') :
    In (dealerMin a A f x) (Iv.dmin a' A' f' x') := by
  unfold Paper1Revision95F.dealerMin Iv.dmin
  enc

variable {ι : Type*} {s : Finset ι} {w r : ι → ℝ} {S T : Iv → Iv}

/-- `S` encloses the Stieltjes transform of the population. -/
def SMEnc (s : Finset ι) (w r : ι → ℝ) (S : Iv → Iv) : Prop := ∀ y Y, In y Y → In (p1SM s w r y) (S Y)

/-- `T` encloses `∑ w_i / (y - r_i)^2`. -/
def SM2Enc (s : Finset ι) (w r : ι → ℝ) (T : Iv → Iv) : Prop := ∀ y Y, In y Y → In (∑ i ∈ s, w i / (y - r i) ^ 2) (T Y)

theorem In.fcut (ha : In a a') (hA : In A A') (hf : In f f') (hx : In x x') (ht : In th th') (hS : SMEnc s w r S)
    (hD : In D X) : In (p1Fcut s w r a A f x th D) (Iv.fcut a' A' f' x' th' S X) := by
  have k1 := In.kappa ha hA hf hx hD
  have k2 := hS D X hD
  unfold p1Fcut Iv.fcut
  enc

theorem In.post (ha : In a a') (hS : SMEnc s w r S) (hD : In D X) :
    In (p1PostBudget s w r a D) (Iv.post a' S X) := by
  have k1 := hS 1 _ In.one
  have k2 := hS D X hD
  unfold p1PostBudget Iv.post
  enc

/-- Slope of the dealer equation. -/
noncomputable def slopeF (s : Finset ι) (w r : ι → ℝ) (a A f x th D : ℝ) : ℝ :=
  1 + th * ((D - a - √((D - a) ^ 2 - 4 * A ^ 2 * f * x) +
    D * (1 - (D - a) / √((D - a) ^ 2 - 4 * A ^ 2 * f * x))) / (2 * A * x) * p1SM s w r D +
      p1KappaMinus a A f x D * -∑ i ∈ s, w i / (D - r i) ^ 2)

theorem In.slopeF (ha : In a a') (hA : In A A') (hf : In f f') (hx : In x x') (ht : In th th') (hS : SMEnc s w r S)
    (hT : SM2Enc s w r T) (hD : In D X) : In (slopeF s w r a A f x th D) (Iv.dfcut a' A' f' x' th' S T X) := by
  have k1 := In.kappa ha hA hf hx hD
  have k2 := hS D X hD
  have k3 := hT D X hD
  unfold Paper1Revision95F.slopeF Iv.dfcut
  enc

/-- `slopeF` is the derivative of `F(·; θ)` at an admissible point. -/
theorem hasDerivAt_Fcut (hA : 0 < A) (hf : 0 < f) (hx : 0 < x) (hD : Paper1Revision95F.dealerMin a A f x < D)
    (hr : ∀ i ∈ s, r i < D) : HasDerivAt (p1Fcut s w r a A f x th) (slopeF s w r a A f x th D) D := by
  set c := 4 * A ^ 2 * f * x with hc
  have hq : 0 < (D - a) ^ 2 - c := by
    have h1 : 2 * A * √(f * x) < D - a := by unfold Paper1Revision95F.dealerMin at hD; linarith
    have h2 : c = (2 * A * √(f * x)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity), hc]; ring
    have h3 : 0 ≤ 2 * A * √(f * x) := by positivity
    rw [h2]
    nlinarith
  have d0 : HasDerivAt (fun y : ℝ => y - a) 1 D := (hasDerivAt_id D).sub_const a
  have d1 : HasDerivAt (fun y : ℝ => (y - a) ^ 2 - c) (2 * (D - a)) D := by
    refine ((d0.pow 2).sub_const c).congr_deriv ?_
    push_cast; ring
  have d2 := d1.sqrt hq.ne'
  have d3 : HasDerivAt (p1KappaMinus a A f x)
      ((D - a - √((D - a) ^ 2 - c) + D * (1 - (D - a) / √((D - a) ^ 2 - c))) / (2 * A * x)) D := by
    refine (((hasDerivAt_id D).mul (d0.sub d2)).div_const (2 * A * x)).congr_deriv ?_
    have := (Real.sqrt_pos.2 hq).ne'
    simp only [id, Pi.sub_apply]
    field_simp
  have d4 : HasDerivAt (p1SM s w r) (-∑ i ∈ s, w i / (D - r i) ^ 2) D := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i hi => ?_
    have hne : D - r i ≠ 0 := (sub_pos.2 (hr i hi)).ne'
    refine ((hasDerivAt_const D (w i)).div ((hasDerivAt_id D).sub_const (r i)) hne).congr_deriv ?_
    simp [neg_div]
  refine (((hasDerivAt_id D).sub_const 1).add ((d3.const_mul th).mul d4)).congr_deriv ?_
  unfold slopeF
  ring

/-! ## Root certificates evaluated by the kernel -/

/-- The signs and inequalities of `twoRoots_of_brackets` at `l1 < u1 ≤ l2 < u2`, written as integers over `d`. -/
def rootsChk (a A f x th : Iv) (S : Iv → Iv) (l1 u1 l2 u2 : ℤ) (d : ℕ) : Bool :=
  decide (0 < d ∧ l1 < u1 ∧ u1 ≤ l2 ∧ l2 < u2 ∧ u2 ≤ d) && (Iv.dmin a A f x).sbelow (Iv.frac l1 d) &&
  (Iv.frac 0 1).sbelow (Iv.fcut a A f x th S (Iv.frac l1 d)) &&
  (Iv.fcut a A f x th S (Iv.frac u1 d)).sbelow (Iv.frac 0 1) &&
  (Iv.fcut a A f x th S (Iv.frac l2 d)).sbelow (Iv.frac 0 1) &&
  (Iv.frac 0 1).sbelow (Iv.fcut a A f x th S (Iv.frac u2 d))

theorem twoRoots_cert (hw : ∀ i ∈ s, 0 ≤ w i) (ha0 : 0 ≤ a) (hA0 : 0 < A) (hf0 : 0 < f) (hx0 : 0 < x) (ht0 : 0 ≤ th)
    (ha : In a a') (hA : In A A') (hf : In f f') (hx : In x x') (ht : In th th') (hS : SMEnc s w r S)
    {l1 u1 l2 u2 : ℤ} {d : ℕ} (hr : ∀ i ∈ s, r i < (l1 : ℝ) / d)
    (h : rootsChk a' A' f' x' th' S l1 u1 l2 u2 d = true) :
    ∃ D1 D2, In D1 ((Iv.frac l1 d).hullOf (Iv.frac u1 d)) ∧ In D2 ((Iv.frac l2 d).hullOf (Iv.frac u2 d)) ∧
      TwoRoots s w r a A f x th D1 D2 := by
  simp only [rootsChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨d0, c1, c2, c3, c4⟩, e0⟩, e1⟩, e2⟩, e3⟩, e4⟩ := h
  have hd : (0 : ℝ) < d := by exact_mod_cast d0
  have p : ∀ n : ℤ, In ((n : ℝ) / d) (Iv.frac n d) := fun n => In.frac n d
  have F' := fun n => In.fcut ha hA hf hx ht hS (p n)
  obtain ⟨D1, h1, D2, h2, k⟩ := twoRoots_of_brackets (s := s) (w := w) (r := r) (θ := th) hw ha0 hA0 hf0 hx0 ht0
    (l1 := l1 / d) (u1 := u1 / d) (l2 := l2 / d) (u2 := u2 / d) ⟨(In.dealerMin ha hA hf hx).lt (p l1) e0, hr⟩
    (by gcongr) (by gcongr) (by gcongr) (by rw [div_le_one hd]; exact_mod_cast c4) (In.zero.lt (F' _) e1)
    ((F' _).lt In.zero e2) ((F' _).lt In.zero e3) (In.zero.lt (F' _) e4)
  exact ⟨D1, D2, (p l1).between (p u1) h1.1.le h1.2.le, (p l2).between (p u2) h2.1.le h2.2.le, k⟩

/-- The checks of `principal_of_bracket`. -/
def topChk (a A f x th : Iv) (S : Iv → Iv) (l u : ℤ) (d : ℕ) : Bool :=
  decide (0 < d ∧ l < u ∧ u ≤ d) && (Iv.dmin a A f x).sbelow (Iv.frac l d) &&
  (Iv.fcut a A f x th S (Iv.frac l d)).sbelow (Iv.frac 0 1) &&
  (Iv.frac 0 1).sbelow (Iv.fcut a A f x th S (Iv.frac u d))

theorem principal_cert (hw : ∀ i ∈ s, 0 ≤ w i) (ha0 : 0 ≤ a) (hA0 : 0 < A) (hf0 : 0 < f) (hx0 : 0 < x) (ht0 : 0 ≤ th)
    (ha : In a a') (hA : In A A') (hf : In f f') (hx : In x x') (ht : In th th') (hS : SMEnc s w r S)
    {l u : ℤ} {d : ℕ} (hr : ∀ i ∈ s, r i < (l : ℝ) / d) (h : topChk a' A' f' x' th' S l u d = true) :
    ∃ D, In D ((Iv.frac l d).hullOf (Iv.frac u d)) ∧ IsPrincipal s w r a A f x th D ∧
      ∀ y, (l : ℝ) / d ≤ y → p1Fcut s w r a A f x th y = 0 → y = D := by
  simp only [topChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨d0, c1, c4⟩, e0⟩, e3⟩, e4⟩ := h
  have hd : (0 : ℝ) < d := by exact_mod_cast d0
  have p : ∀ n : ℤ, In ((n : ℝ) / d) (Iv.frac n d) := fun n => In.frac n d
  have F' := fun n => In.fcut ha hA hf hx ht hS (p n)
  obtain ⟨D, h1, k⟩ := principal_of_bracket (s := s) (w := w) (r := r) (θ := th) hw ha0 hA0 hf0 hx0 ht0
    (l := l / d) (u := u / d) ⟨(In.dealerMin ha hA hf hx).lt (p l) e0, hr⟩
    (by gcongr) (by rw [div_le_one hd]; exact_mod_cast c4) ((F' _).lt In.zero e3) (In.zero.lt (F' _) e4)
  exact ⟨D, (p l).between (p u) h1.1.le h1.2.le, k⟩

/-- At a root the formula of Theorem 7.3(i) is the budget of the reduced form with impact `κ_-(D)`. -/
theorem reduced_eq_post (hne : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i) (ha0 : 0 ≤ a) (hA0 : 0 < A) (hr1 : ∀ i ∈ s, r i < 1)
    (hD : Admissible s r a A f x D) (hD1 : D ≠ 1) (h0 : p1Fcut s w r a A f x th D = 0) :
    p1ReducedBudget s w r a (p1KappaMinus a A f x D) th D = p1PostBudget s w r a D := by
  have hpos : 0 < D := by
    have : 0 ≤ Paper1Revision95F.dealerMin a A f x := by unfold Paper1Revision95F.dealerMin; positivity
    exact this.trans_lt hD.1
  refine p1_eqcut_budget s w r a _ th D hpos.ne' hD1 (fun i hi => (hD.2.1 i hi).ne) (fun i hi => (hr1 i hi).ne)
    (p1_SM_pos s hne w r hw D hD.2.1).ne' ?_
  unfold p1Fcut at h0
  linarith

end Enclosures

/-! ## One group -/

def Iv.sm1 (W R X : Iv) : Iv := div W (sub X R)

theorem smEnc_one {w r : Fin 1 → ℝ} {W R : Iv} (h0 : In (w 0) W) (k0 : In (r 0) R) :
    SMEnc Finset.univ w r (Iv.sm1 W R) := by
  intro y Y hy
  rw [p1SM, Fin.sum_univ_one]
  exact h0.div (hy.sub k0)

/-! ## Two groups -/

section TwoGroups

namespace Iv

def sm2 (W0 W1 R0 R1 X : Iv) : Iv := add (div W0 (sub X R0)) (div W1 (sub X R1))

def sq2 (W0 W1 R0 R1 X : Iv) : Iv := add (div W0 (pow (sub X R0) 2)) (div W1 (pow (sub X R1) 2))

end Iv

variable {w r : Fin 2 → ℝ} {W0 W1 R0 R1 : Iv}

theorem smEnc_two (h0 : In (w 0) W0) (h1 : In (w 1) W1) (k0 : In (r 0) R0) (k1 : In (r 1) R1) :
    SMEnc Finset.univ w r (Iv.sm2 W0 W1 R0 R1) := by
  intro y Y hy
  rw [p1SM, Fin.sum_univ_two]
  unfold Iv.sm2
  enc

theorem sm2Enc_two (h0 : In (w 0) W0) (h1 : In (w 1) W1) (k0 : In (r 0) R0) (k1 : In (r 1) R1) :
    SM2Enc Finset.univ w r (Iv.sq2 W0 W1 R0 R1) := by
  intro y Y hy
  rw [Fin.sum_univ_two]
  unfold Iv.sq2
  enc

/-- Primitive weights `w_i = W̃ ω_i (D - r_i) / (D - ā)` for which the effective weights at the root `D` are `W̃ ω_i`.
-/
noncomputable def primW (Wt D a : ℝ) (ω r : Fin 2 → ℝ) (i : Fin 2) : ℝ := Wt * ω i * (D - r i) / (D - a)

/-- The two-point Gauss rule on `[c - Δ, c + Δ]`: nodes and weights. -/
noncomputable def gaussR (c Δ : ℝ) : Fin 2 → ℝ := ![c - Δ / √3, c + Δ / √3]
noncomputable def gaussO : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- The two-point Gauss-Radau rule on `[c - Δ, c + Δ]`: nodes and weights. -/
noncomputable def radauR (c Δ : ℝ) : Fin 2 → ℝ := ![c - Δ, c + Δ / 3]
noncomputable def radauO : Fin 2 → ℝ := ![1 / 4, 3 / 4]

namespace Iv

def gR0 (c D : Iv) : Iv := sub c (div D (sqrt (frac 3 1)))
def gR1 (c D : Iv) : Iv := add c (div D (sqrt (frac 3 1)))
def rR0 (c D : Iv) : Iv := sub c D
def rR1 (c D : Iv) : Iv := add c (div D (frac 3 1))
def pW (Wt D a o r : Iv) : Iv := div (mul (mul Wt o) (sub D r)) (sub D a)

end Iv

variable {c Δ Wt D a : ℝ} {c' Δ' Wt' D' a' : Iv}

theorem In.gauss (hc : In c c') (hΔ : In Δ Δ') :
    In (gaussR c Δ 0) (Iv.gR0 c' Δ') ∧ In (gaussR c Δ 1) (Iv.gR1 c' Δ') := by
  constructor
  · show In (c - Δ / √3) _
    unfold Iv.gR0
    enc
  · show In (c + Δ / √3) _
    unfold Iv.gR1
    enc

theorem In.radau (hc : In c c') (hΔ : In Δ Δ') :
    In (radauR c Δ 0) (Iv.rR0 c' Δ') ∧ In (radauR c Δ 1) (Iv.rR1 c' Δ') := by
  constructor
  · show In (c - Δ) _
    unfold Iv.rR0
    enc
  · show In (c + Δ / 3) _
    unfold Iv.rR1
    enc

theorem In.primW {ω r : Fin 2 → ℝ} {o R : Iv} {i : Fin 2} (h1 : In Wt Wt') (h2 : In D D') (h3 : In a a')
    (ho : In (ω i) o) (hr : In (r i) R) : In (primW Wt D a ω r i) (Iv.pW Wt' D' a' o R) := by
  unfold Paper1Revision95F.primW Iv.pW
  enc

end TwoGroups

end Paper1Revision95F
