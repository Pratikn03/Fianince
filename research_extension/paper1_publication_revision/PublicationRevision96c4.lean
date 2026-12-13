import PublicationRevision96c1
import PublicationRevision96c3

/-!
# Paper 1, Revision 96C, part 4: the composition, and the root certificate of the appendix

* `passiveCheck_sound`: record, least squares, coefficient sum, uniform cut at fixed impact, screened rule.
* `equilibriumCheck_sound`: record of pricing errors, least squares, the estimator of Main Theorem 7.3(iv)
  (`errorCutFromRecord`), screened rule.
* `returnCheck_sound`: the same from prices, with the Yule–Walker estimator of Main Theorem 7.4(i)
  (`priceCutFromReturns`).
* `certifiedAction`: one half or one third only with an accepted certificate, deferral otherwise;
  `certifiedAction_sound`.
* `appendix_certificate`: the tests of the function `certify` in `targets_and_roots.py`, stated over the real numbers,
  imply its conclusion (Technical Appendix, "A certificate for a computed principal root").
-/

open Set
open scoped BigOperators

namespace Paper1Revision96C

open Paper1Revision29 Paper1Revision30 Paper1Revision32 Paper1Revision33 Paper1Revision40 Paper1Revision40b

section Chain

/-- The interval `[q - e, q + e]`. -/
def ball (q e : ℚ) : Iv := ⟨q-e, q+e⟩

theorem ball_has {q e : ℚ} {x : ℝ} (h : |x-q| ≤ e) : (ball q e).Has x := by
  have := abs_le.1 h
  unfold Iv.Has ball; push_cast
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Enclosure of `a + θ (S - a)` for `a` and `S` in intervals and `0 ≤ θ ≤ 1`. -/
def cutIv (a S : Iv) (θ : ℚ) : Iv := ⟨(1-θ)*a.lo+θ*S.lo, (1-θ)*a.hi+θ*S.hi⟩

theorem has_cut {a S : Iv} {θ : ℚ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {x y : ℝ} (hx : a.Has x) (hy : S.Has y) :
    (cutIv a S θ).Has (x+θ*(y-x)) := by
  have h0' : (0:ℝ) ≤ θ := by exact_mod_cast h0
  have h1' : (0:ℝ) ≤ 1-θ := sub_nonneg.2 (by exact_mod_cast h1)
  have e1 := mul_le_mul_of_nonneg_left hx.1 h1'
  have e2 := mul_le_mul_of_nonneg_left hx.2 h1'
  have e3 := mul_le_mul_of_nonneg_left hy.1 h0'
  have e4 := mul_le_mul_of_nonneg_left hy.2 h0'
  unfold Iv.Has cutIv; push_cast
  exact ⟨by linarith, by linarith⟩

/-- The chain at fixed impact: the fit, the error `E` of the sum of the coefficients, and the action. -/
def passiveCheck (L : List ℚ) (n l : ℕ) (a : Iv) (θ s band : ℚ) (C : LinCert l) (E : ℚ) (act : Action) : Bool :=
  olsCheck L n l C && decide (0 ≤ θ) && decide (θ ≤ 1) && decide (0 ≤ E) && decide ((l:ℚ)*C.e^2 ≤ E^2) &&
    decisionCheck s band (cutIv a (ball (sumF l C.phi) E) θ).lo (cutIv a (ball (sumF l C.phi) E) θ).hi act

/-- **Composition at fixed impact.** If the chain is accepted, the claimed action is the one that the printed screened
rule gives at the estimate `a + θ (Ŝ - a)`, where `Ŝ` is the sum of the exact least-squares coefficients of the record,
for every `a` in the enclosure. With `θ = 1/2` and twelve lags this is the estimate `(S₁₂ + a)/2` of `deferral.py`. -/
theorem passiveCheck_sound {L : List ℚ} {n l : ℕ} {a : Iv} {θ s band : ℚ} {C : LinCert l} {E : ℚ} {act : Action}
    (h : passiveCheck L n l a θ s band C E act = true) {x : ℝ} (hx : a.Has x) :
    (olsGram n l (record L n)).PosDef ∧
      printedRule s band (x+θ*((∑ j, olsFit n l (record L n) j)-x)) = act := by
  unfold passiveCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  obtain ⟨_, _, hp, he, _⟩ := olsCheck_sound h1
  have h4' : (0:ℝ) ≤ E := by exact_mod_cast h4
  have h5' : (l:ℝ)*(C.e:ℝ)^2 ≤ (E:ℝ)^2 := by exact_mod_cast h5
  have hE : Real.sqrt l*C.e ≤ E := by
    refine abs_le_of_sq_le_sq' ?_ h4' |>.2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg l)]; exact h5'
  have hsum : |(∑ j, olsFit n l (record L n) j)-((sumF l C.phi : ℚ):ℝ)| ≤ E := by
    rw [sumF_cast, ← Finset.sum_sub_distrib]
    refine (abs_sum_le_sqrt_card_norm (olsFit n l (record L n)-realVector C.phi)).trans ?_
    exact (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)).trans hE
  have hc := has_cut h2 h3 hx (ball_has hsum)
  exact ⟨hp, decisionCheck_sound h6 hc.1 hc.2⟩

/-- The part of a certificate that concerns the dealer equation: bracket, cells and budget enclosure. -/
structure RootCert where
  lo : ℚ
  hi : ℚ
  cells : List Iv
  budget : Iv

/-- The chain in the dealer equilibrium, from a list of pricing errors. -/
def equilibriumCheck (L : List ℚ) (n l : ℕ) (hl : 0 < l) (P : Box) (floor s band : ℚ) (C : LinCert l) (D : RootCert)
    (act : Action) : Bool :=
  olsCheck L n l C && fitCheck P floor hl (fun j => ball (C.phi j) C.e) D.lo D.hi D.cells D.budget &&
    decisionCheck s band D.budget.lo D.budget.hi act

/-- **Composition in equilibrium, pricing errors.** If the chain is accepted, then for all dealer primitives and cuts in
the box the estimator of Main Theorem 7.3(iv) on this record does not abstain, its value lies in the budget enclosure,
and the claimed action is the one that the printed screened rule gives at that value. -/
theorem equilibriumCheck_sound {L : List ℚ} {n l : ℕ} {hl : 0 < l} {P : Box} {floor s band : ℚ} {C : LinCert l}
    {D : RootCert} {act : Action} (h : equilibriumCheck L n l hl P floor s band C D act = true) {a t c θ : ℝ}
    (hP : P.Has a t c θ) :
    ∃ b, errorCutFromRecord n l hl (record L n) a θ floor (dealerImpact a t c) = some b ∧ D.budget.Has b ∧
      printedRule s band b = act := by
  unfold equilibriumCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨_, _, hp, _, he⟩ := olsCheck_sound h1
  obtain ⟨b, hb, hB⟩ := fitCheck_sound h2 hP (tap := olsFit n l (record L n)) fun j => ball_has (he j)
  refine ⟨b, ?_, hB, decisionCheck_sound h3 hB.1 hB.2⟩
  have hθ : θ ≠ 0 := by
    unfold fitCheck at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have : (0:ℝ) < P.θ.lo := by exact_mod_cast h2.1.1.1.1
    exact (this.trans_le hP.hθ.1).ne'
  unfold errorCutFromRecord
  rw [ite_eq_right hθ, ite_eq_left hp]
  exact hb

/-- The chain in the dealer equilibrium, from a list of prices. -/
def returnCheck (p : List ℚ) (n depth l : ℕ) (hl : 0 < l) (P : Box) (floor s band : ℚ) (C : LinCert l) (D : RootCert)
    (act : Action) : Bool :=
  ywCheck p n depth l C && fitCheck P floor hl (fun j => ball (C.phi j) C.e) D.lo D.hi D.cells D.budget &&
    decisionCheck s band D.budget.lo D.budget.hi act

/-- **Composition in equilibrium, prices.** The same for the Yule–Walker estimator on the price changes. -/
theorem returnCheck_sound {p : List ℚ} {n depth l : ℕ} {hl : 0 < l} {P : Box} {floor s band : ℚ} {C : LinCert l}
    {D : RootCert} {act : Action} (h : returnCheck p n depth l hl P floor s band C D act = true) {a t c θ : ℝ}
    (hP : P.Has a t c θ) :
    ∃ b, priceCutFromReturns n depth l hl (record (changes p) n) a θ floor (dealerImpact a t c) = some b ∧
      D.budget.Has b ∧ printedRule s band b = act := by
  unfold returnCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨_, _, hp, _, he⟩ := ywCheck_sound h1
  obtain ⟨b, hb, hB⟩ := fitCheck_sound h2 hP (tap := recordYuleWalker n depth l (record (changes p) n))
    fun j => ball_has (he j)
  refine ⟨b, ?_, hB, decisionCheck_sound h3 hB.1 hB.2⟩
  have hθ : θ ≠ 0 := by
    unfold fitCheck at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have : (0:ℝ) < P.θ.lo := by exact_mod_cast h2.1.1.1.1
    exact (this.trans_le hP.hθ.1).ne'
  unfold priceCutFromReturns
  rw [ite_eq_right hθ, ite_eq_left hp]
  exact hb

/-- The total decision for an equilibrium record: one half or one third if that action is certified, deferral if the
certificate fails at any stage. -/
def certifiedAction (L : List ℚ) (n l : ℕ) (hl : 0 < l) (P : Box) (floor s band : ℚ) (C : LinCert l) (D : RootCert) :
    Action :=
  if equilibriumCheck L n l hl P floor s band C D .half then .half
  else if equilibriumCheck L n l hl P floor s band C D .third then .third else .defer

/-- **Fallback.** The total decision is defined for every input, and when it is not deferral it is the action of the
printed rule at the value of the estimator. -/
theorem certifiedAction_sound {L : List ℚ} {n l : ℕ} {hl : 0 < l} {P : Box} {floor s band : ℚ} {C : LinCert l}
    {D : RootCert} (h : certifiedAction L n l hl P floor s band C D ≠ .defer) {a t c θ : ℝ} (hP : P.Has a t c θ) :
    ∃ b, errorCutFromRecord n l hl (record L n) a θ floor (dealerImpact a t c) = some b ∧
      printedRule s band b = certifiedAction L n l hl P floor s band C D := by
  unfold certifiedAction at h ⊢
  split_ifs at h ⊢ with h1 h2
  · obtain ⟨b, h3, _, h4⟩ := equilibriumCheck_sound h1 hP; exact ⟨b, h3, h4⟩
  · obtain ⟨b, h3, _, h4⟩ := equilibriumCheck_sound h2 hP; exact ⟨b, h3, h4⟩
  · exact absurd rfl h

end Chain

section Appendix

/-- **The certificate of the appendix with the tests of `certify`.** `Fhat` is the computed curve, `F` the true one on
the admissible interval `[lo, hi]`, `e` bounds their distance on `[l, hi]`, `L` is a Lipschitz constant of `Fhat`
there and `m` a slope bound of `F` on the bracket. The tests are: the bracket is admissible, `m > 0`, `Fhat l < -e`,
and the smallest of the `N + 1` grid values on `[u, hi]` less `L` times half a cell exceeds `e` (the test `Fhat u > e`
follows from it). The bisection ends with `A ≤ B`, `Fhat A < 0 ≤ Fhat B` and `B - A ≤ τ`. Then `F` has a largest root
on `[lo, hi]` and the reported midpoint is within `(e + τ L)/m` of it. The bounds `e`, `L` and `m` are hypotheses: the
program takes them as inputs. -/
theorem appendix_certificate {F Fhat : ℝ → ℝ} {lo hi l u e m L τ A B : ℝ} {N : ℕ} (hN : 0 < N) (hL : 0 ≤ L)
    (hbr : lo ≤ l ∧ l < u ∧ u ≤ hi) (hm : 0 < m) (hc : ContinuousOn F (Icc l hi))
    (hfit : ∀ z ∈ Icc l hi, |Fhat z-F z| ≤ e)
    (hLip : ∀ x ∈ Icc l hi, ∀ y ∈ Icc l hi, |Fhat x-Fhat y| ≤ L*|x-y|)
    (hslope : ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x ≤ y → m*(y-x) ≤ F y-F x)
    (hl : Fhat l < -e)
    (hgrid : ∀ k ≤ N, e < Fhat (u+k*((hi-u)/N))-L*((hi-u)/N)/2)
    (hA : l ≤ A) (hAB : A ≤ B) (hB : B ≤ u) (hFA : Fhat A < 0) (hFB : 0 ≤ Fhat B) (hτ : B-A ≤ τ) :
    ∃ D, IsGreatest {z | z ∈ Icc lo hi ∧ F z = 0} D ∧ |(A+B)/2-D| ≤ (e+τ*L)/m := by
  obtain ⟨h1, h2, h3⟩ := hbr
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hh : 0 ≤ (hi-u)/N := div_nonneg (by linarith) hN'.le
  -- the tail
  have htail : ∀ z, u ≤ z → z ≤ hi → 0 < F z := by
    intro z hz hz1
    have hzm : z ∈ Icc l hi := ⟨h2.le.trans hz, hz1⟩
    obtain ⟨k, hk, hkz⟩ : ∃ k ≤ N, |u+k*((hi-u)/N)-z| ≤ (hi-u)/N/2 := by
      rcases hh.eq_or_lt with h0 | h0
      · refine ⟨0, Nat.zero_le _, ?_⟩
        have hhu : hi-u = 0 := by
          rcases div_eq_zero_iff.1 h0.symm with h | h
          · exact h
          · exact absurd h hN'.ne'
        have : u = z := by linarith
        rw [← h0, this]; simp
      · set w := (z-u)/((hi-u)/N) with hw
        have hw0 : 0 ≤ w := div_nonneg (by linarith) h0.le
        have hwN : w ≤ N := by
          rw [hw, div_le_iff₀ h0, mul_div_cancel₀ _ hN'.ne']; linarith
        have hzw : z = u+w*((hi-u)/N) := by rw [hw, div_mul_cancel₀ _ h0.ne']; ring
        refine ⟨(round w).toNat, ?_, ?_⟩
        · have : round w < (N:ℤ)+1 := by
            rw [round_eq, Int.floor_lt]; push_cast; linarith
          omega
        · have hr0 : 0 ≤ round w := by
            rw [round_eq]; exact Int.floor_nonneg.2 (by linarith)
          have hcast : (((round w).toNat : ℕ):ℝ) = (round w:ℝ) := by
            have : (((round w).toNat : ℕ):ℤ) = round w := Int.toNat_of_nonneg hr0
            exact_mod_cast this
          rw [hcast, hzw, show u+(round w:ℝ)*((hi-u)/N)-(u+w*((hi-u)/N)) = -((w-round w)*((hi-u)/N)) by ring, abs_neg,
            abs_mul, abs_of_pos h0]
          have := mul_le_mul_of_nonneg_right (abs_sub_round w) h0.le
          linarith
    have hnode : u+k*((hi-u)/N) ∈ Icc l hi := by
      have hkN : (k:ℝ) ≤ N := by exact_mod_cast hk
      have e1 := mul_le_mul_of_nonneg_right hkN hh
      rw [mul_div_cancel₀ _ hN'.ne'] at e1
      have e2 : 0 ≤ (k:ℝ)*((hi-u)/N) := mul_nonneg (Nat.cast_nonneg _) hh
      exact ⟨by linarith, by linarith⟩
    have e1 := abs_le.1 (hLip _ hnode z hzm)
    have e2 := abs_le.1 (hfit z hzm)
    have e3 := mul_le_mul_of_nonneg_left hkz hL
    have e4 := hgrid k hk
    linarith [e1.2, e2.2]
  have hul : u ∈ Icc l hi := ⟨h2.le, h3⟩
  have hll : l ∈ Icc l hi := ⟨le_rfl, h2.le.trans h3⟩
  have hFl : F l < 0 := by have := abs_le.1 (hfit l hll); linarith [this.1]
  have hFu : 0 < F u := htail u le_rfl h3
  obtain ⟨D, hD, hD0⟩ := intermediate_value_Icc h2.le (hc.mono (Icc_subset_Icc_right h3)) ⟨hFl.le, hFu.le⟩
  refine ⟨D, ⟨⟨⟨h1.trans hD.1, hD.2.trans h3⟩, hD0⟩, ?_⟩, ?_⟩
  · rintro z ⟨hz, hz0⟩
    by_contra hlt
    rw [not_le] at hlt
    rcases le_or_gt z u with hzu | hzu
    · have := hslope D hD z ⟨hD.1.trans hlt.le, hzu⟩ hlt.le
      rw [hz0, hD0] at this
      nlinarith
    · have := htail z hzu.le hz.2; linarith
  · set x := (A+B)/2 with hx
    have hxu : x ∈ Icc l u := ⟨by rw [hx]; linarith, by rw [hx]; linarith⟩
    have hxm : x ∈ Icc l hi := ⟨hxu.1, hxu.2.trans h3⟩
    have hAm : A ∈ Icc l hi := ⟨hA, hAB.trans (hB.trans h3)⟩
    have hBm : B ∈ Icc l hi := ⟨hA.trans hAB, hB.trans h3⟩
    have hAx : |x-A| ≤ τ := by rw [abs_of_nonneg (by rw [hx]; linarith)]; rw [hx]; linarith
    have hBx : |x-B| ≤ τ := by rw [abs_of_nonpos (by rw [hx]; linarith)]; rw [hx]; linarith
    have e1 := abs_le.1 ((hLip x hxm A hAm).trans (mul_le_mul_of_nonneg_left hAx hL))
    have e2 := abs_le.1 ((hLip x hxm B hBm).trans (mul_le_mul_of_nonneg_left hBx hL))
    have e3 := abs_le.1 (hfit x hxm)
    have hFx : |F x| ≤ e+τ*L := by
      rw [abs_le]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
    have hF' := abs_le.1 hFx
    rw [le_div_iff₀ hm]
    rcases le_total x D with h | h
    · have := hslope x hxu D hD h
      rw [abs_of_nonpos (by linarith)]; rw [hD0] at this; linarith [hF'.1]
    · have := hslope D hD x hxu h
      rw [abs_of_nonneg (by linarith)]; rw [hD0] at this; linarith [hF'.2]

end Appendix

end Paper1Revision96C
