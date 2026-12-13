import PublicationRevision95f4

/-!
# Paper 1, Revision 95f5: the realization with two equilibria

Primitives `ā = 0.4`, `A = 16/85` (printed as `0.18824`), `σ_F² = 1`, `σ_ξ² = 0.25`, center `0.6`, effective weight
`0.2`
at the constructed root `0.8`, two-point Gauss and Gauss-Radau rules (Online Supplement, Section S-sec:eqcut).
-/

namespace Paper1Revision95F

open Set CurrentMM

/-- Weights and memories of the Gauss economy of the realization at spacing `Δ`. -/
noncomputable def gR (Δ : ℝ) : Fin 2 → ℝ := gaussR 0.6 Δ
noncomputable def gW (Δ : ℝ) : Fin 2 → ℝ := primW 0.2 0.8 0.4 gaussO (gR Δ)

/-- Weights and memories of the Gauss-Radau economy of the realization at spacing `Δ`. -/
noncomputable def rR (Δ : ℝ) : Fin 2 → ℝ := radauR 0.6 Δ
noncomputable def rW (Δ : ℝ) : Fin 2 → ℝ := primW 0.2 0.8 0.4 radauO (rR Δ)

namespace Iv

def gI0 (D : Iv) : Iv := gR0 (frac 6 (10 ^ 1)) D
def gI1 (D : Iv) : Iv := gR1 (frac 6 (10 ^ 1)) D
def rI0 (D : Iv) : Iv := rR0 (frac 6 (10 ^ 1)) D
def rI1 (D : Iv) : Iv := rR1 (frac 6 (10 ^ 1)) D
def pI (o r : Iv) : Iv := pW (frac 2 (10 ^ 1)) (frac 8 (10 ^ 1)) (frac 4 (10 ^ 1)) o r
def half : Iv := div (frac 1 1) (frac 2 1)
def quarter : Iv := div (frac 1 1) (frac 4 1)
def threeQ : Iv := div (frac 3 1) (frac 4 1)
def gS (D : Iv) : Iv → Iv := sm2 (pI half (gI0 D)) (pI half (gI1 D)) (gI0 D) (gI1 D)
def gT (D : Iv) : Iv → Iv := sq2 (pI half (gI0 D)) (pI half (gI1 D)) (gI0 D) (gI1 D)
def rS (D : Iv) : Iv → Iv := sm2 (pI quarter (rI0 D)) (pI threeQ (rI1 D)) (rI0 D) (rI1 D)
def rT (D : Iv) : Iv → Iv := sq2 (pI quarter (rI0 D)) (pI threeQ (rI1 D)) (rI0 D) (rI1 D)

end Iv

theorem gIn {Δ : ℝ} {D : Iv} (h : In Δ D) : (In (gR Δ 0) (Iv.gI0 D) ∧ In (gR Δ 1) (Iv.gI1 D)) ∧
    In (gW Δ 0) (Iv.pI Iv.half (Iv.gI0 D)) ∧ In (gW Δ 1) (Iv.pI Iv.half (Iv.gI1 D)) := by
  have k := In.gauss (In.sci 6 1) h
  have o : In (1 / 2 : ℝ) Iv.half := In.one.div (In.ofNat 2)
  exact ⟨k, In.primW (In.sci 2 1) (In.sci 8 1) (In.sci 4 1) o k.1, In.primW (In.sci 2 1) (In.sci 8 1)
      (In.sci 4 1) o k.2⟩

theorem rIn {Δ : ℝ} {D : Iv} (h : In Δ D) : (In (rR Δ 0) (Iv.rI0 D) ∧ In (rR Δ 1) (Iv.rI1 D)) ∧
    In (rW Δ 0) (Iv.pI Iv.quarter (Iv.rI0 D)) ∧ In (rW Δ 1) (Iv.pI Iv.threeQ (Iv.rI1 D)) := by
  have k := In.radau (In.sci 6 1) h
  have o1 : In (1 / 4 : ℝ) Iv.quarter := In.one.div (In.ofNat 4)
  have o2 : In (3 / 4 : ℝ) Iv.threeQ := (In.ofNat 3).div (In.ofNat 4)
  exact ⟨k, In.primW (In.sci 2 1) (In.sci 8 1) (In.sci 4 1) o1 k.1,
    In.primW (In.sci 2 1) (In.sci 8 1) (In.sci 4 1) o2 k.2⟩

theorem gEnc {Δ : ℝ} {D : Iv} (h : In Δ D) :
    SMEnc Finset.univ (gW Δ) (gR Δ) (Iv.gS D) ∧ SM2Enc Finset.univ (gW Δ) (gR Δ) (Iv.gT D) :=
  have k := gIn h
  ⟨smEnc_two k.2.1 k.2.2 k.1.1 k.1.2, sm2Enc_two k.2.1 k.2.2 k.1.1 k.1.2⟩

theorem rEnc {Δ : ℝ} {D : Iv} (h : In Δ D) :
    SMEnc Finset.univ (rW Δ) (rR Δ) (Iv.rS D) ∧ SM2Enc Finset.univ (rW Δ) (rR Δ) (Iv.rT D) :=
  have k := rIn h
  ⟨smEnc_two k.2.1 k.2.2 k.1.1 k.1.2, sm2Enc_two k.2.1 k.2.2 k.1.1 k.1.2⟩

theorem gPos10 (i : Fin 2) : 0 < gW (1 / 10) i := by
  have k := (gIn (Δ := 1 / 10) (In.one.div (In.ofNat 10))).2
  fin_cases i
  · exact In.zero.lt k.1 (by decide +kernel)
  · exact In.zero.lt k.2 (by decide +kernel)

theorem gPos20 (i : Fin 2) : 0 < gW (1 / 20) i := by
  have k := (gIn (Δ := 1 / 20) (In.one.div (In.ofNat 20))).2
  fin_cases i
  · exact In.zero.lt k.1 (by decide +kernel)
  · exact In.zero.lt k.2 (by decide +kernel)

theorem gPos40 (i : Fin 2) : 0 < gW (1 / 40) i := by
  have k := (gIn (Δ := 1 / 40) (In.one.div (In.ofNat 40))).2
  fin_cases i
  · exact In.zero.lt k.1 (by decide +kernel)
  · exact In.zero.lt k.2 (by decide +kernel)

theorem rPos10 (i : Fin 2) : 0 < rW (1 / 10) i := by
  have k := (rIn (Δ := 1 / 10) (In.one.div (In.ofNat 10))).2
  fin_cases i
  · exact In.zero.lt k.1 (by decide +kernel)
  · exact In.zero.lt k.2 (by decide +kernel)

theorem rPos20 (i : Fin 2) : 0 < rW (1 / 20) i := by
  have k := (rIn (Δ := 1 / 20) (In.one.div (In.ofNat 20))).2
  fin_cases i
  · exact In.zero.lt k.1 (by decide +kernel)
  · exact In.zero.lt k.2 (by decide +kernel)

theorem rPos40 (i : Fin 2) : 0 < rW (1 / 40) i := by
  have k := (rIn (Δ := 1 / 40) (In.one.div (In.ofNat 40))).2
  fin_cases i
  · exact In.zero.lt k.1 (by decide +kernel)
  · exact In.zero.lt k.2 (by decide +kernel)

theorem roots_g10 : ∃ D1 D2, In D1 ((Iv.frac 799999999997 1000000000000).hullOf (Iv.frac 800000000003 1000000000000)) ∧
    In D2 ((Iv.frac 862305136686 1000000000000).hullOf (Iv.frac 862305136692 1000000000000)) ∧
    TwoRoots Finset.univ (gW (1 / 10)) (gR (1 / 10)) 0.4 (16 / 85) 1 0.25 1 D1 D2 := by
  have e := gEnc (Δ := 1 / 10) (In.one.div (In.ofNat 10))
  refine twoRoots_cert (fun i _ => (gPos10 i).le) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (In.sci 4 1) ((In.ofNat 16).div (In.ofNat 85)) In.one (In.sci 25 2) (by enc) e.1
    (l1 := 799999999997) (u1 := 800000000003) (l2 := 862305136686) (u2 := 862305136692) (d := 1000000000000) ?_
      (by decide +kernel)
  intro i _
  have k := (gIn (Δ := 1 / 10) (In.one.div (In.ofNat 10))).1
  fin_cases i
  · exact k.1.lt (In.frac _ _) (by decide +kernel)
  · exact k.2.lt (In.frac _ _) (by decide +kernel)

theorem roots_g10h : ∃ D1 D2, In D1 ((Iv.frac 701664047135 1000000000000).hullOf (Iv.frac 701664047141 1000000000000)) ∧
    In D2 ((Iv.frac 953765820040 1000000000000).hullOf (Iv.frac 953765820046 1000000000000)) ∧
    TwoRoots Finset.univ (gW (1 / 10)) (gR (1 / 10)) 0.4 (16 / 85) 1 0.25 (1 / 2) D1 D2 := by
  have e := gEnc (Δ := 1 / 10) (In.one.div (In.ofNat 10))
  refine twoRoots_cert (fun i _ => (gPos10 i).le) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (In.sci 4 1) ((In.ofNat 16).div (In.ofNat 85)) In.one (In.sci 25 2) (by enc) e.1
    (l1 := 701664047135) (u1 := 701664047141) (l2 := 953765820040) (u2 := 953765820046) (d := 1000000000000) ?_
      (by decide +kernel)
  intro i _
  have k := (gIn (Δ := 1 / 10) (In.one.div (In.ofNat 10))).1
  fin_cases i
  · exact k.1.lt (In.frac _ _) (by decide +kernel)
  · exact k.2.lt (In.frac _ _) (by decide +kernel)

theorem roots_r10 : ∃ D1 D2, In D1 ((Iv.frac 799999999997 1000000000000).hullOf (Iv.frac 800000000003 1000000000000)) ∧
    In D2 ((Iv.frac 860665133560 1000000000000).hullOf (Iv.frac 860665133566 1000000000000)) ∧
    TwoRoots Finset.univ (rW (1 / 10)) (rR (1 / 10)) 0.4 (16 / 85) 1 0.25 1 D1 D2 := by
  have e := rEnc (Δ := 1 / 10) (In.one.div (In.ofNat 10))
  refine twoRoots_cert (fun i _ => (rPos10 i).le) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (In.sci 4 1) ((In.ofNat 16).div (In.ofNat 85)) In.one (In.sci 25 2) (by enc) e.1
    (l1 := 799999999997) (u1 := 800000000003) (l2 := 860665133560) (u2 := 860665133566) (d := 1000000000000) ?_
      (by decide +kernel)
  intro i _
  have k := (rIn (Δ := 1 / 10) (In.one.div (In.ofNat 10))).1
  fin_cases i
  · exact k.1.lt (In.frac _ _) (by decide +kernel)
  · exact k.2.lt (In.frac _ _) (by decide +kernel)

theorem roots_g20 : ∃ D1 D2, In D1 ((Iv.frac 799999999997 1000000000000).hullOf (Iv.frac 800000000003 1000000000000)) ∧
    In D2 ((Iv.frac 856197766759 1000000000000).hullOf (Iv.frac 856197766765 1000000000000)) ∧
    TwoRoots Finset.univ (gW (1 / 20)) (gR (1 / 20)) 0.4 (16 / 85) 1 0.25 1 D1 D2 := by
  have e := gEnc (Δ := 1 / 20) (In.one.div (In.ofNat 20))
  refine twoRoots_cert (fun i _ => (gPos20 i).le) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (In.sci 4 1) ((In.ofNat 16).div (In.ofNat 85)) In.one (In.sci 25 2) (by enc) e.1
    (l1 := 799999999997) (u1 := 800000000003) (l2 := 856197766759) (u2 := 856197766765) (d := 1000000000000) ?_
      (by decide +kernel)
  intro i _
  have k := (gIn (Δ := 1 / 20) (In.one.div (In.ofNat 20))).1
  fin_cases i
  · exact k.1.lt (In.frac _ _) (by decide +kernel)
  · exact k.2.lt (In.frac _ _) (by decide +kernel)

theorem roots_g20h : ∃ D1 D2, In D1 ((Iv.frac 687643181873 1000000000000).hullOf (Iv.frac 687643181879 1000000000000)) ∧
    In D2 ((Iv.frac 952857079269 1000000000000).hullOf (Iv.frac 952857079275 1000000000000)) ∧
    TwoRoots Finset.univ (gW (1 / 20)) (gR (1 / 20)) 0.4 (16 / 85) 1 0.25 (1 / 2) D1 D2 := by
  have e := gEnc (Δ := 1 / 20) (In.one.div (In.ofNat 20))
  refine twoRoots_cert (fun i _ => (gPos20 i).le) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (In.sci 4 1) ((In.ofNat 16).div (In.ofNat 85)) In.one (In.sci 25 2) (by enc) e.1
    (l1 := 687643181873) (u1 := 687643181879) (l2 := 952857079269) (u2 := 952857079275) (d := 1000000000000) ?_
      (by decide +kernel)
  intro i _
  have k := (gIn (Δ := 1 / 20) (In.one.div (In.ofNat 20))).1
  fin_cases i
  · exact k.1.lt (In.frac _ _) (by decide +kernel)
  · exact k.2.lt (In.frac _ _) (by decide +kernel)

theorem roots_r20 : ∃ D1 D2, In D1 ((Iv.frac 799999999997 1000000000000).hullOf (Iv.frac 800000000003 1000000000000)) ∧
    In D2 ((Iv.frac 855959376906 1000000000000).hullOf (Iv.frac 855959376912 1000000000000)) ∧
    TwoRoots Finset.univ (rW (1 / 20)) (rR (1 / 20)) 0.4 (16 / 85) 1 0.25 1 D1 D2 := by
  have e := rEnc (Δ := 1 / 20) (In.one.div (In.ofNat 20))
  refine twoRoots_cert (fun i _ => (rPos20 i).le) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (In.sci 4 1) ((In.ofNat 16).div (In.ofNat 85)) In.one (In.sci 25 2) (by enc) e.1
    (l1 := 799999999997) (u1 := 800000000003) (l2 := 855959376906) (u2 := 855959376912) (d := 1000000000000) ?_
      (by decide +kernel)
  intro i _
  have k := (rIn (Δ := 1 / 20) (In.one.div (In.ofNat 20))).1
  fin_cases i
  · exact k.1.lt (In.frac _ _) (by decide +kernel)
  · exact k.2.lt (In.frac _ _) (by decide +kernel)

theorem roots_g40 : ∃ D1 D2, In D1 ((Iv.frac 799999999997 1000000000000).hullOf (Iv.frac 800000000003 1000000000000)) ∧
    In D2 ((Iv.frac 854640796814 1000000000000).hullOf (Iv.frac 854640796820 1000000000000)) ∧
    TwoRoots Finset.univ (gW (1 / 40)) (gR (1 / 40)) 0.4 (16 / 85) 1 0.25 1 D1 D2 := by
  have e := gEnc (Δ := 1 / 40) (In.one.div (In.ofNat 40))
  refine twoRoots_cert (fun i _ => (gPos40 i).le) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (In.sci 4 1) ((In.ofNat 16).div (In.ofNat 85)) In.one (In.sci 25 2) (by enc) e.1
    (l1 := 799999999997) (u1 := 800000000003) (l2 := 854640796814) (u2 := 854640796820) (d := 1000000000000) ?_
      (by decide +kernel)
  intro i _
  have k := (gIn (Δ := 1 / 40) (In.one.div (In.ofNat 40))).1
  fin_cases i
  · exact k.1.lt (In.frac _ _) (by decide +kernel)
  · exact k.2.lt (In.frac _ _) (by decide +kernel)

theorem roots_r40 : ∃ D1 D2, In D1 ((Iv.frac 799999999997 1000000000000).hullOf (Iv.frac 800000000003 1000000000000)) ∧
    In D2 ((Iv.frac 854608779972 1000000000000).hullOf (Iv.frac 854608779978 1000000000000)) ∧
    TwoRoots Finset.univ (rW (1 / 40)) (rR (1 / 40)) 0.4 (16 / 85) 1 0.25 1 D1 D2 := by
  have e := rEnc (Δ := 1 / 40) (In.one.div (In.ofNat 40))
  refine twoRoots_cert (fun i _ => (rPos40 i).le) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (In.sci 4 1) ((In.ofNat 16).div (In.ofNat 85)) In.one (In.sci 25 2) (by enc) e.1
    (l1 := 799999999997) (u1 := 800000000003) (l2 := 854608779972) (u2 := 854608779978) (d := 1000000000000) ?_
      (by decide +kernel)
  intro i _
  have k := (rIn (Δ := 1 / 40) (In.one.div (In.ofNat 40))).1
  fin_cases i
  · exact k.1.lt (In.frac _ _) (by decide +kernel)
  · exact k.2.lt (In.frac _ _) (by decide +kernel)

/-- Root condition at a constructed root: `q` is the square root of the discriminant, and the rule's weights add to
one. -/
theorem constructed_root (ω r : Fin 2 → ℝ) (hω : ω 0 + ω 1 = 1) {D a A f x Wt q : ℝ} (hr : ∀ i, r i < D) (hq : 0 ≤ q)
    (hq2 : (D - a) ^ 2 - 4 * A ^ 2 * f * x = q ^ 2)
    (h : D - 1 + D * (D - a - q) / (2 * A * x) * (Wt / (D - a)) = 0) :
    p1Fcut Finset.univ (primW Wt D a ω r) r a A f x 1 D = 0 := by
  have h0 : D - r 0 ≠ 0 := (sub_pos.2 (hr 0)).ne'
  have h1 : D - r 1 ≠ 0 := (sub_pos.2 (hr 1)).ne'
  have s : p1SM Finset.univ (primW Wt D a ω r) r D = Wt / (D - a) := by
    rw [p1SM, Fin.sum_univ_two]
    unfold primW
    have e : ∀ c y : ℝ, y ≠ 0 → c * y / (D - a) / y = c / (D - a) := fun c y hy => by
      rw [div_right_comm, mul_div_assoc, div_self hy, mul_one]
    rw [e _ _ h0, e _ _ h1, ← add_div, ← mul_add, hω, mul_one]
  unfold p1Fcut p1KappaMinus
  rw [hq2, Real.sqrt_sq hq, s, one_mul]
  exact h

/-- The lower root of an enclosed pair of roots is the constructed one. -/
theorem lower_eq {w r : Fin 2 → ℝ} {D1 D2 D : ℝ} (h : TwoRoots Finset.univ w r 0.4 (16 / 85) 1 0.25 1 D1 D2)
    (h0 : p1Fcut Finset.univ w r 0.4 (16 / 85) 1 0.25 1 D = 0) (hr : ∀ i, r i < D) (hm : 0.8 ≤ D) (h1 : D ≤ 1)
    (hD : D < D2) : D1 = D := by
  have k : Admissible Finset.univ r 0.4 (16 / 85) 1 0.25 D := by
    refine ⟨?_, fun i _ => hr i, h1⟩
    unfold dealerMin
    rw [show √((1 : ℝ) * 0.25) = 0.5 by
      rw [show (1 : ℝ) * 0.25 = 0.5 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
    norm_num
    linarith
  rcases (h.2 D).1 ⟨k, h0⟩ with e | e
  · exact e.symm
  · exact absurd e hD.ne

/-- The pre-cut and post-cut roots in the notation of the example. -/
def Roots (w r : Fin 2 → ℝ) (θ D1 D2 : ℝ) : Prop := TwoRoots Finset.univ w r 0.4 (16 / 85) 1 0.25 θ D1 D2

/-- Budget `S*` at a root and slope `∂_D F` there. -/
noncomputable def bud (w r : Fin 2 → ℝ) (D : ℝ) : ℝ := p1PostBudget Finset.univ w r 0.4 D
noncomputable def slo (w r : Fin 2 → ℝ) (θ D : ℝ) : ℝ := slopeF Finset.univ w r 0.4 (16 / 85) 1 0.25 θ D

theorem bud_enc {w r : Fin 2 → ℝ} {S : Iv → Iv} (h : SMEnc Finset.univ w r S) {D : ℝ} {X : Iv} (hD : In D X) :
    In (bud w r D) (Iv.post (Iv.frac 4 (10 ^ 1)) S X) := In.post (In.sci 4 1) h hD

theorem slo_enc {w r : Fin 2 → ℝ} {S T : Iv → Iv} (h : SMEnc Finset.univ w r S)
    (h2 : SM2Enc Finset.univ w r T) {θ D : ℝ}
    {X Y : Iv} (hθ : In θ Y) (hD : In D X) : In (slo w r θ D) (Iv.dfcut (Iv.frac 4 (10 ^ 1))
      (Iv.div (Iv.frac 16 1) (Iv.frac 85 1)) (Iv.frac 1 1) (Iv.frac 25 (10 ^ 2)) Y S T X) :=
  In.slopeF (In.sci 4 1) ((In.ofNat 16).div (In.ofNat 85)) In.one (In.sci 25 2) hθ h h2 hD

theorem gRoot10 : (∀ i, gR (1 / 10) i < 0.8) ∧
    p1Fcut Finset.univ (gW (1 / 10)) (gR (1 / 10)) 0.4 (16 / 85) 1 0.25 1 0.8 = 0 := by
  have k := (gIn (Δ := 1 / 10) (In.one.div (In.ofNat 10))).1
  have hr : ∀ i, gR (1 / 10) i < 0.8 := by
    intro i
    fin_cases i
    · exact k.1.lt (In.sci 8 1) (by decide +kernel)
    · exact k.2.lt (In.sci 8 1) (by decide +kernel)
  refine ⟨hr, constructed_root gaussO _ ?_ hr (q := 6 / 17) (by norm_num) (by norm_num) (by norm_num)⟩
  show (1 / 2 : ℝ) + 1 / 2 = 1
  norm_num

theorem gRoot20 : (∀ i, gR (1 / 20) i < 0.8) ∧
    p1Fcut Finset.univ (gW (1 / 20)) (gR (1 / 20)) 0.4 (16 / 85) 1 0.25 1 0.8 = 0 := by
  have k := (gIn (Δ := 1 / 20) (In.one.div (In.ofNat 20))).1
  have hr : ∀ i, gR (1 / 20) i < 0.8 := by
    intro i
    fin_cases i
    · exact k.1.lt (In.sci 8 1) (by decide +kernel)
    · exact k.2.lt (In.sci 8 1) (by decide +kernel)
  refine ⟨hr, constructed_root gaussO _ ?_ hr (q := 6 / 17) (by norm_num) (by norm_num) (by norm_num)⟩
  show (1 / 2 : ℝ) + 1 / 2 = 1
  norm_num

theorem gRoot40 : (∀ i, gR (1 / 40) i < 0.8) ∧
    p1Fcut Finset.univ (gW (1 / 40)) (gR (1 / 40)) 0.4 (16 / 85) 1 0.25 1 0.8 = 0 := by
  have k := (gIn (Δ := 1 / 40) (In.one.div (In.ofNat 40))).1
  have hr : ∀ i, gR (1 / 40) i < 0.8 := by
    intro i
    fin_cases i
    · exact k.1.lt (In.sci 8 1) (by decide +kernel)
    · exact k.2.lt (In.sci 8 1) (by decide +kernel)
  refine ⟨hr, constructed_root gaussO _ ?_ hr (q := 6 / 17) (by norm_num) (by norm_num) (by norm_num)⟩
  show (1 / 2 : ℝ) + 1 / 2 = 1
  norm_num

theorem rRoot10 : (∀ i, rR (1 / 10) i < 0.8) ∧
    p1Fcut Finset.univ (rW (1 / 10)) (rR (1 / 10)) 0.4 (16 / 85) 1 0.25 1 0.8 = 0 := by
  have k := (rIn (Δ := 1 / 10) (In.one.div (In.ofNat 10))).1
  have hr : ∀ i, rR (1 / 10) i < 0.8 := by
    intro i
    fin_cases i
    · exact k.1.lt (In.sci 8 1) (by decide +kernel)
    · exact k.2.lt (In.sci 8 1) (by decide +kernel)
  refine ⟨hr, constructed_root radauO _ ?_ hr (q := 6 / 17) (by norm_num) (by norm_num) (by norm_num)⟩
  show (1 / 4 : ℝ) + 3 / 4 = 1
  norm_num

theorem rRoot20 : (∀ i, rR (1 / 20) i < 0.8) ∧
    p1Fcut Finset.univ (rW (1 / 20)) (rR (1 / 20)) 0.4 (16 / 85) 1 0.25 1 0.8 = 0 := by
  have k := (rIn (Δ := 1 / 20) (In.one.div (In.ofNat 20))).1
  have hr : ∀ i, rR (1 / 20) i < 0.8 := by
    intro i
    fin_cases i
    · exact k.1.lt (In.sci 8 1) (by decide +kernel)
    · exact k.2.lt (In.sci 8 1) (by decide +kernel)
  refine ⟨hr, constructed_root radauO _ ?_ hr (q := 6 / 17) (by norm_num) (by norm_num) (by norm_num)⟩
  show (1 / 4 : ℝ) + 3 / 4 = 1
  norm_num

theorem rRoot40 : (∀ i, rR (1 / 40) i < 0.8) ∧
    p1Fcut Finset.univ (rW (1 / 40)) (rR (1 / 40)) 0.4 (16 / 85) 1 0.25 1 0.8 = 0 := by
  have k := (rIn (Δ := 1 / 40) (In.one.div (In.ofNat 40))).1
  have hr : ∀ i, rR (1 / 40) i < 0.8 := by
    intro i
    fin_cases i
    · exact k.1.lt (In.sci 8 1) (by decide +kernel)
    · exact k.2.lt (In.sci 8 1) (by decide +kernel)
  refine ⟨hr, constructed_root radauO _ ?_ hr (q := 6 / 17) (by norm_num) (by norm_num) (by norm_num)⟩
  show (1 / 4 : ℝ) + 3 / 4 = 1
  norm_num

/-- **Both equilibrium roots of the realization** (spacing `0.1`): the constructed root `0.800` with slope `-0.41`
(Gauss)
and `-0.38` (Gauss-Radau), and the principal root `0.8623` and `0.8607` with slope `0.29` and `0.28`. There is no other
admissible root. -/
theorem both_roots : ∃ DG DR : ℝ, Roots (gW (1 / 10)) (gR (1 / 10)) 1 0.8 DG ∧ Roots (rW (1 / 10)) (rR
    (1 / 10)) 1 0.8 DR ∧
    |DG - 0.8623| ≤ 0.00005 ∧ |DR - 0.8607| ≤ 0.00005 ∧
    |slo (gW (1 / 10)) (gR (1 / 10)) 1 0.8 - -0.41| ≤ 0.005 ∧ |slo (rW (1 / 10)) (rR (1 / 10)) 1 0.8 - -0.38| ≤ 0.005 ∧
    |slo (gW (1 / 10)) (gR (1 / 10)) 1 DG - 0.29| ≤ 0.005 ∧ |slo (rW (1 / 10)) (rR (1 / 10)) 1 DR - 0.28| ≤ 0.005 := by
  obtain ⟨D1, D2, -, h2, h⟩ := roots_g10
  obtain ⟨E1, E2, -, k2, k⟩ := roots_r10
  have l1 := lower_eq h gRoot10.2 gRoot10.1 (by norm_num) (by norm_num) ((In.sci 8 1).lt h2 (by decide +kernel))
  have l2 := lower_eq k rRoot10.2 rRoot10.1 (by norm_num) (by norm_num) ((In.sci 8 1).lt k2 (by decide +kernel))
  rw [l1] at h
  rw [l2] at k
  have eg := gEnc (Δ := 1 / 10) (In.one.div (In.ofNat 10))
  have er := rEnc (Δ := 1 / 10) (In.one.div (In.ofNat 10))
  have a1 := slo_enc eg.1 eg.2 In.one (In.sci 8 1)
  have a2 := slo_enc er.1 er.2 In.one (In.sci 8 1)
  have a3 := slo_enc eg.1 eg.2 In.one h2
  have a4 := slo_enc er.1 er.2 In.one k2
  exact ⟨D2, E2, h, k, by cert, by cert, by cert, by cert, by cert, by cert⟩

/-- The two principal roots differ by `1.6 × 10⁻³`, `2.4 × 10⁻⁴` and `3.2 × 10⁻⁵` at spacing `0.1`, `0.05`, `0.025`. -/
theorem principal_root_gaps :
    (∃ DG DR, Roots (gW (1 / 10)) (gR (1 / 10)) 1 0.8 DG ∧ Roots (rW (1 / 10)) (rR (1 / 10)) 1 0.8 DR ∧
      |DG - DR - 0.0016| ≤ 0.00005) ∧
    (∃ DG DR, Roots (gW (1 / 20)) (gR (1 / 20)) 1 0.8 DG ∧ Roots (rW (1 / 20)) (rR (1 / 20)) 1 0.8 DR ∧
      |DG - DR - 0.00024| ≤ 0.000005) ∧
    ∃ DG DR, Roots (gW (1 / 40)) (gR (1 / 40)) 1 0.8 DG ∧ Roots (rW (1 / 40)) (rR (1 / 40)) 1 0.8 DR ∧
      |DG - DR - 0.000032| ≤ 0.0000005 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨D1, D2, -, h2, h⟩ := roots_g10
    obtain ⟨E1, E2, -, k2, k⟩ := roots_r10
    have l1 := lower_eq h gRoot10.2 gRoot10.1 (by norm_num) (by norm_num) ((In.sci 8 1).lt h2 (by decide +kernel))
    have l2 := lower_eq k rRoot10.2 rRoot10.1 (by norm_num) (by norm_num) ((In.sci 8 1).lt k2 (by decide +kernel))
    rw [l1] at h
    rw [l2] at k
    exact ⟨D2, E2, h, k, by cert⟩
  · obtain ⟨D1, D2, -, h2, h⟩ := roots_g20
    obtain ⟨E1, E2, -, k2, k⟩ := roots_r20
    have l1 := lower_eq h gRoot20.2 gRoot20.1 (by norm_num) (by norm_num) ((In.sci 8 1).lt h2 (by decide +kernel))
    have l2 := lower_eq k rRoot20.2 rRoot20.1 (by norm_num) (by norm_num) ((In.sci 8 1).lt k2 (by decide +kernel))
    rw [l1] at h
    rw [l2] at k
    exact ⟨D2, E2, h, k, by cert⟩
  · obtain ⟨D1, D2, -, h2, h⟩ := roots_g40
    obtain ⟨E1, E2, -, k2, k⟩ := roots_r40
    have l1 := lower_eq h gRoot40.2 gRoot40.1 (by norm_num) (by norm_num) ((In.sci 8 1).lt h2 (by decide +kernel))
    have l2 := lower_eq k rRoot40.2 rRoot40.1 (by norm_num) (by norm_num) ((In.sci 8 1).lt k2 (by decide +kernel))
    rw [l1] at h
    rw [l2] at k
    exact ⟨D2, E2, h, k, by cert⟩

/-- **A 50% cut in the example** (Main Section 7.5, check (b)). On the principal branch `S*` falls from `0.650` to
`0.487`
(`0.557` at fixed impact), and on the lower root it rises from `0.755` to `0.913`. The post-cut roots are `0.954` and
`0.702`, and there are no others. -/
theorem half_cut_gauss : ∃ D Q1 Q2 : ℝ, Roots (gW (1 / 10)) (gR (1 / 10)) 1 0.8 D ∧
    Roots (gW (1 / 10)) (gR (1 / 10)) (1 / 2) Q1 Q2 ∧
    |bud (gW (1 / 10)) (gR (1 / 10)) D - 0.650| ≤ 0.0005 ∧ |Q2 - 0.954| ≤ 0.0005 ∧
    |bud (gW (1 / 10)) (gR (1 / 10)) Q2 - 0.487| ≤ 0.0005 ∧ |bud (gW (1 / 10)) (gR (1 / 10)) Q2 - 0.4866| ≤ 0.00005 ∧
    |0.4 / D + 1 / 2 * (bud (gW (1 / 10)) (gR (1 / 10)) D - 0.4 / D) - 0.557| ≤ 0.0005 ∧
    |bud (gW (1 / 10)) (gR (1 / 10)) 0.8 - 0.755| ≤ 0.0005 ∧ |Q1 - 0.702| ≤ 0.0005 ∧
    |bud (gW (1 / 10)) (gR (1 / 10)) Q1 - 0.913| ≤ 0.0005 := by
  obtain ⟨D1, D2, -, h2, h⟩ := roots_g10
  obtain ⟨Q1, Q2, k1, k2, k⟩ := roots_g10h
  have l1 := lower_eq h gRoot10.2 gRoot10.1 (by norm_num) (by norm_num) ((In.sci 8 1).lt h2 (by decide +kernel))
  rw [l1] at h
  have eg := (gEnc (Δ := 1 / 10) (In.one.div (In.ofNat 10))).1
  have a1 := bud_enc eg h2
  have a2 := bud_enc eg k2
  have a3 := bud_enc eg (In.sci 8 1)
  have a4 := bud_enc eg k1
  exact ⟨D2, Q1, Q2, h, k, by cert, by cert, by cert, by cert, by cert, by cert, by cert, by cert⟩

/-- **The realization of Table tab:returnsvserrors** (spacing `0.05`, 50% cut): primitive weights `0.0572` and `0.0428`,
pre-cut root `0.8562`, post-cut root `0.9529`, and the error `0.088` of the fallback `0.4`. -/
theorem returns_realization : ∃ D Q1 Q2 : ℝ, Roots (gW (1 / 20)) (gR (1 / 20)) 1 0.8 D ∧
    Roots (gW (1 / 20)) (gR (1 / 20)) (1 / 2) Q1 Q2 ∧ |gW (1 / 20) 0 - 0.0572| ≤ 0.00005 ∧
    |gW (1 / 20) 1 - 0.0428| ≤ 0.00005 ∧ |D - 0.8562| ≤ 0.00005 ∧ |Q2 - 0.9529| ≤ 0.00005 ∧
    |bud (gW (1 / 20)) (gR (1 / 20)) Q2 - 0.4 - 0.088| ≤ 0.0005 := by
  obtain ⟨D1, D2, -, h2, h⟩ := roots_g20
  obtain ⟨Q1, Q2, k1, k2, k⟩ := roots_g20h
  have l1 := lower_eq h gRoot20.2 gRoot20.1 (by norm_num) (by norm_num) ((In.sci 8 1).lt h2 (by decide +kernel))
  rw [l1] at h
  have eg := (gEnc (Δ := 1 / 20) (In.one.div (In.ofNat 20))).1
  have a2 := bud_enc eg k2
  obtain ⟨b1, b2⟩ := (gIn (Δ := 1 / 20) (In.one.div (In.ofNat 20))).2
  exact ⟨D2, Q1, Q2, h, k, by cert, by cert, by cert, by cert, by cert⟩

/-- Other numbers of the same realization: `σ_F / σ_e = 4.6`, with `σ_e = κ_-(D) σ_ξ / D` the innovation standard
deviation of the
pricing error, and the declared bounds `r̄ = 0.629`, `W̄ = 0.1`, `𝔪 = 0.341`, `C = W̄ (1 - ā) / (2 A σ_ξ² μ) = 3.19`. -/
theorem returns_bounds : ∃ D : ℝ, Roots (gW (1 / 20)) (gR (1 / 20)) 1 0.8 D ∧
    |1 / (p1KappaMinus 0.4 (16 / 85) 1 0.25 D * 0.5 / D) - 4.6| ≤ 0.05 ∧ |gR (1 / 20) 1 - 0.629| ≤ 0.0005 ∧
    gW (1 / 20) 0 + gW (1 / 20) 1 = 0.1 ∧ |1 - bud (gW (1 / 20)) (gR (1 / 20)) D - 0.341| ≤ 0.0005 ∧
    |(0.1 * (1 - 0.4) / (2 * (16 / 85) * 0.25 * 0.2) : ℝ) - 3.19| ≤ 0.005 := by
  obtain ⟨D1, D2, -, h2, h⟩ := roots_g20
  have l1 := lower_eq h gRoot20.2 gRoot20.1 (by norm_num) (by norm_num) ((In.sci 8 1).lt h2 (by decide +kernel))
  rw [l1] at h
  have a1 := bud_enc (gEnc (Δ := 1 / 20) (In.one.div (In.ofNat 20))).1 h2
  have a2 := In.kappa (In.sci 4 1) ((In.ofNat 16).div (In.ofNat 85)) In.one (In.sci 25 2) h2
  have b1 := (gIn (Δ := 1 / 20) (In.one.div (In.ofNat 20))).1.2
  refine ⟨D2, h, by cert, by cert, ?_, by cert, by norm_num [abs_le]⟩
  unfold gW gR gaussR gaussO primW
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `A = 16/85` is the printed `0.18824`, and halving the spacing multiplies `(Δη)^(-(4K-2))` by `64` at `K = 2` and by
`1,024` at
`K = 3`; the filter persistence `118/121` is `0.975`. -/
theorem small_printed : |(16 / 85 : ℝ) - 0.18824| ≤ 0.000005 ∧ (2 : ℕ) ^ (4 * 2 - 2) = 64 ∧ (2 : ℕ) ^
    (4 * 3 - 2) = 1024 ∧
    |(118 / 121 : ℝ) - 0.975| ≤ 0.0005 := by
  norm_num [abs_le]

end Paper1Revision95F
