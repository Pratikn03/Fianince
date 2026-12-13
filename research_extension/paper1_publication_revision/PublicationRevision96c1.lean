import Mathlib.Data.Int.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Paper 1, Revision 96C, part 1: the decision stage

A small total checker over the rationals for the decisions of Main Sections 7.2 and 8.2.

* `printedRule`: the screened rule of Main Section 8.2 (`sec:deferral`). Retain one half if the estimate is more than
  the band below the ceiling, one third if it is more than the band above, otherwise (edges included) defer.
* `decisionCheck`: accepts a claimed action for an enclosure `[lo, hi]`. `decisionCheck_iff`: it accepts exactly when
  the printed rule gives that action at every real number of the enclosure.
* `printedVerdict`, `verdict`: the three-case interval rule of Main Section 7.2 (`sec:separation`).
* `printedLoss`, `lossCheck`: the loss with the strict breach and the waiting fee.
* `programRule`: the comparison that `deferral.py` makes, with its tolerance of eight machine epsilons and with every
  subtraction rounded. `program_sound`: an action that it releases is the printed one. `program_defer_window`: it
  defers where the printed rule acts only within two tolerances of an edge.
* `fl64`: rounding to 53 binary digits, ties to even, as an executable function; `fl64_error` is its error bound.

Nothing here reads a Python program. The definitions are transcriptions, compared with it by eye.
-/

namespace Paper1Revision96C

/-- The three actions of the screened rule. A deferral pays the fee and then retains one third. -/
inductive Action
  | half
  | third
  | defer
  deriving DecidableEq, Repr

/-- The share of feedback that the action retains in the end. -/
def Action.retain : Action → ℚ
  | .half => 1/2
  | .third => 1/3
  | .defer => 1/3

/-- What a program can hold as an estimate: a number, or one of the three values that are not finite. -/
inductive Reading (K : Type*)
  | value (x : K)
  | nan
  | posInf
  | negInf

section Rule

/-- **The printed screened rule** (Main Section 8.2): strictly more than `band` below the ceiling, one half; strictly
more than `band` above it, one third; otherwise, at the edges included, defer. -/
noncomputable def printedRule (s band x : ℝ) : Action :=
  if x < s-band then .half else if s+band < x then .third else .defer

/-- An estimate that is missing or not finite defers. -/
noncomputable def printedRead (s band : ℝ) : Reading ℝ → Action
  | .value x => printedRule s band x
  | _ => .defer

theorem printedRule_half (s band x : ℝ) : printedRule s band x = .half ↔ x < s-band := by
  unfold printedRule; split_ifs <;> simp_all

theorem printedRule_third {s band x : ℝ} (hb : 0 ≤ band) : printedRule s band x = .third ↔ s+band < x := by
  unfold printedRule
  split_ifs with h1 h2
  · simp only [false_iff, not_lt]; linarith
  · simp [h2]
  · simp [h2]

theorem printedRule_defer {s band x : ℝ} :
    printedRule s band x = .defer ↔ s-band ≤ x ∧ x ≤ s+band := by
  unfold printedRule
  split_ifs with h1 h2
  · simp only [false_iff, not_and]; intro h; linarith
  · simp only [false_iff, not_and, not_le]; intro _; exact h2
  · simp only [true_iff]; exact ⟨not_lt.1 h1, not_lt.1 h2⟩

/-- The checker of a claimed action for the enclosure `[lo, hi]` of the estimated budget after the cut. -/
def decisionCheck (s band lo hi : ℚ) (act : Action) : Bool :=
  decide (0 ≤ band) && decide (lo ≤ hi) &&
    match act with
    | .half => decide (hi < s-band)
    | .third => decide (s+band < lo)
    | .defer => decide (s-band ≤ lo) && decide (hi ≤ s+band)

/-- **Decision stage.** For a nonempty enclosure and a nonnegative band the checker accepts exactly the action that the
printed rule prescribes at every real number of the enclosure. -/
theorem decisionCheck_iff (s band lo hi : ℚ) (act : Action) :
    decisionCheck s band lo hi act = true ↔ 0 ≤ band ∧ lo ≤ hi ∧
      ∀ x : ℝ, (lo:ℝ) ≤ x → x ≤ (hi:ℝ) → printedRule s band x = act := by
  unfold decisionCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun hb => and_congr_right fun hlh => ?_
  have hb' : (0:ℝ) ≤ band := by exact_mod_cast hb
  have hlh' : (lo:ℝ) ≤ hi := by exact_mod_cast hlh
  cases act with
  | half =>
    simp only [decide_eq_true_eq]
    constructor
    · intro h x _ hx
      have h' : (hi:ℝ) < s-band := by exact_mod_cast h
      exact (printedRule_half _ _ _).2 (by linarith)
    · intro h
      have := (printedRule_half _ _ _).1 (h hi hlh' le_rfl)
      exact_mod_cast this
  | third =>
    simp only [decide_eq_true_eq]
    constructor
    · intro h x hx _
      have h' : (s:ℝ)+band < lo := by exact_mod_cast h
      exact (printedRule_third hb').2 (by linarith)
    · intro h
      have := (printedRule_third hb').1 (h lo le_rfl hlh')
      exact_mod_cast this
  | defer =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩ x hx hx2
      have h1' : (s:ℝ)-band ≤ lo := by exact_mod_cast h1
      have h2' : (hi:ℝ) ≤ s+band := by exact_mod_cast h2
      exact printedRule_defer.2 ⟨by linarith, by linarith⟩
    · intro h
      have h1 := (printedRule_defer.1 (h lo le_rfl hlh')).1
      have h2 := (printedRule_defer.1 (h hi hlh' le_rfl)).2
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem decisionCheck_sound {s band lo hi : ℚ} {act : Action} (h : decisionCheck s band lo hi act = true) {x : ℝ}
    (hlo : (lo:ℝ) ≤ x) (hhi : x ≤ (hi:ℝ)) : printedRule s band x = act :=
  ((decisionCheck_iff _ _ _ _ _).1 h).2.2 x hlo hhi

/-- An enclosure that contains two numbers with different printed actions is rejected with every claimed action. -/
theorem straddling_rejected (s band lo hi : ℚ) (x y : ℝ) (hx : (lo:ℝ) ≤ x ∧ x ≤ (hi:ℝ))
    (hy : (lo:ℝ) ≤ y ∧ y ≤ (hi:ℝ)) (hxy : printedRule s band x ≠ printedRule s band y) (act : Action) :
    decisionCheck s band lo hi act = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact hxy ((decisionCheck_sound h hx.1 hx.2).trans (decisionCheck_sound h hy.1 hy.2).symm)

/-- The total decision: the certified action, and deferral when neither release is certified. -/
def screened (s band lo hi : ℚ) : Action :=
  if decisionCheck s band lo hi .half then .half
  else if decisionCheck s band lo hi .third then .third else .defer

/-- A released action is the printed one at every number of the enclosure. -/
theorem screened_release {s band lo hi : ℚ} (h : screened s band lo hi ≠ .defer) {x : ℝ}
    (hlo : (lo:ℝ) ≤ x) (hhi : x ≤ (hi:ℝ)) : printedRule s band x = screened s band lo hi := by
  unfold screened at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact decisionCheck_sound h1 hlo hhi
  · exact decisionCheck_sound h2 hlo hhi
  · exact absurd rfl h

/-- If the printed rule is applied to an estimate that misses the true budget by at most the band, a released one half
meets the ceiling strictly and a released one third was needed: the budget at one half exceeds the ceiling. -/
theorem release_correct {s band x B : ℝ} (hb : 0 ≤ band) (hx : |x-B| ≤ band) :
    (printedRule s band x = .half → B < s) ∧ (printedRule s band x = .third → s < B) := by
  have h := abs_le.1 hx
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have := (printedRule_half _ _ _).1 h1; linarith [h.1]
  · have := (printedRule_third hb).1 h1; linarith [h.2]

end Rule

section IntervalRule

/-- The three reports of the interval rule of Main Section 7.2. -/
inductive Verdict
  | comply
  | breach
  | unresolved
  deriving DecidableEq, Repr

/-- **The printed interval rule** (Main Section 7.2) for a confidence interval `[lo, hi] = [Ŝ - ε, Ŝ + ε]` of the
budget: compliance if `a + θ (Ŝ + ε - a) ≤ s`, breach if `a + θ (Ŝ - ε - a) > s`, otherwise unresolved. -/
noncomputable def printedVerdict (a θ s lo hi : ℝ) : Verdict :=
  if a+θ*(hi-a) ≤ s then .comply else if s < a+θ*(lo-a) then .breach else .unresolved

/-- The same rule on rationals, executable. -/
def verdict (a θ s lo hi : ℚ) : Verdict :=
  if a+θ*(hi-a) ≤ s then .comply else if s < a+θ*(lo-a) then .breach else .unresolved

theorem verdict_eq (a θ s lo hi : ℚ) : verdict a θ s lo hi = printedVerdict a θ s lo hi := by
  unfold verdict printedVerdict
  have e1 : ((a:ℝ)+θ*(hi-a) ≤ s) ↔ a+θ*(hi-a) ≤ s := by exact_mod_cast Iff.rfl
  have e2 : ((s:ℝ) < a+θ*(lo-a)) ↔ s < a+θ*(lo-a) := by exact_mod_cast Iff.rfl
  simp only [e1, e2]

/-- The executable verdict is right for every budget `S` in the interval, with the tie on the side of compliance:
compliance, breach and no resolution are equivalent to the three possible positions of the interval. -/
theorem verdict_correct (a θ s lo hi : ℚ) (hθ : 0 ≤ θ) (h : lo ≤ hi) :
    (verdict a θ s lo hi = .comply ↔ ∀ S : ℝ, (lo:ℝ) ≤ S → S ≤ hi → (a:ℝ)+θ*(S-a) ≤ s) ∧
    (verdict a θ s lo hi = .breach ↔ ∀ S : ℝ, (lo:ℝ) ≤ S → S ≤ hi → (s:ℝ) < a+θ*(S-a)) ∧
    (verdict a θ s lo hi = .unresolved ↔ (a:ℝ)+θ*(lo-a) ≤ s ∧ (s:ℝ) < a+θ*(hi-a)) := by
  have hθ' : (0:ℝ) ≤ θ := by exact_mod_cast hθ
  have h' : (lo:ℝ) ≤ hi := by exact_mod_cast h
  have hm := mul_le_mul_of_nonneg_left h' hθ'
  rw [verdict_eq]; unfold printedVerdict
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hv S _ hS
      split_ifs at hv with h1
      have := mul_le_mul_of_nonneg_left hS hθ'
      linarith
    · intro hv; rw [ite_eq_left (hv hi h' le_rfl)]
  · constructor
    · intro hv S hS _
      split_ifs at hv with h1 h2
      have := mul_le_mul_of_nonneg_left hS hθ'
      linarith
    · intro hv
      rw [ite_eq_right (not_le.2 (hv hi h' le_rfl)), ite_eq_left (hv lo le_rfl h')]
  · constructor
    · intro hv
      split_ifs at hv with h1 h2
      exact ⟨not_lt.1 h2, not_le.1 h1⟩
    · rintro ⟨h1, h2⟩
      rw [ite_eq_right (not_le.2 h2), ite_eq_right (not_lt.2 h1)]

end IntervalRule

section Loss

/-- **The printed loss** of an action in a market with budget `S` and persistence `a`: the feedback removed, plus
`pen` if the budget after the action is strictly above the ceiling, plus `fee` for a deferral. -/
noncomputable def printedLoss (a s pen fee : ℝ) (act : Action) (S : ℝ) : ℝ :=
  (1-(act.retain:ℝ))*(S-a) + (if s < a+(act.retain:ℝ)*(S-a) then pen else 0) + (if act = .defer then fee else 0)

/-- The same loss on rationals, executable. -/
def lossValue (a s pen fee : ℚ) (act : Action) (S : ℚ) : ℚ :=
  (1-act.retain)*(S-a) + (if s < a+act.retain*(S-a) then pen else 0) + (if act = .defer then fee else 0)

theorem lossValue_cast (a s pen fee : ℚ) (act : Action) (S : ℚ) :
    (lossValue a s pen fee act S : ℝ) = printedLoss a s pen fee act S := by
  unfold lossValue printedLoss
  have e : ((s:ℝ) < a+(act.retain:ℝ)*(S-a)) ↔ s < a+act.retain*(S-a) := by exact_mod_cast Iff.rfl
  simp only [e]
  push_cast
  congr 2 <;> split_ifs <;> simp

theorem printedLoss_mono {a s pen fee : ℝ} (hp : 0 ≤ pen) (act : Action) : Monotone (printedLoss a s pen fee act) := by
  intro S S' h
  have h0 : (0:ℝ) ≤ act.retain ∧ (act.retain:ℝ) ≤ 1 := by cases act <;> norm_num [Action.retain]
  have h1 := mul_le_mul_of_nonneg_left h h0.1
  have h2 := mul_le_mul_of_nonneg_left h (sub_nonneg.2 h0.2)
  unfold printedLoss
  split_ifs <;> linarith

/-- The checker of a claimed enclosure `[llo, lhi]` of the loss, from an enclosure of the budget. -/
def lossCheck (a s pen fee Slo Shi : ℚ) (act : Action) (llo lhi : ℚ) : Bool :=
  decide (0 ≤ pen) && decide (Slo ≤ Shi) && decide (llo ≤ lossValue a s pen fee act Slo) &&
    decide (lossValue a s pen fee act Shi ≤ lhi)

/-- **Loss numbers.** For a nonempty enclosure of the budget and a nonnegative penalty the checker accepts exactly the
enclosures that contain the printed loss for every budget of the enclosure. -/
theorem lossCheck_iff (a s pen fee Slo Shi : ℚ) (act : Action) (llo lhi : ℚ) :
    lossCheck a s pen fee Slo Shi act llo lhi = true ↔ 0 ≤ pen ∧ Slo ≤ Shi ∧
      ∀ S : ℝ, (Slo:ℝ) ≤ S → S ≤ (Shi:ℝ) →
        (llo:ℝ) ≤ printedLoss a s pen fee act S ∧ printedLoss a s pen fee act S ≤ (lhi:ℝ) := by
  unfold lossCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun hp => and_congr_right fun hS => ?_
  have hp' : (0:ℝ) ≤ pen := by exact_mod_cast hp
  have hS' : (Slo:ℝ) ≤ Shi := by exact_mod_cast hS
  have hm := printedLoss_mono (a := a) (s := s) (fee := fee) hp' act
  constructor
  · rintro ⟨h1, h2⟩ S hl hu
    have h1' : (llo:ℝ) ≤ lossValue a s pen fee act Slo := by exact_mod_cast h1
    have h2' : (lossValue a s pen fee act Shi:ℝ) ≤ lhi := by exact_mod_cast h2
    rw [lossValue_cast] at h1' h2'
    exact ⟨h1'.trans (hm hl), (hm hu).trans h2'⟩
  · intro h
    have h1 := (h Slo le_rfl hS').1
    have h2 := (h Shi hS' le_rfl).2
    rw [← lossValue_cast] at h1 h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Exactly at the ceiling there is no penalty; strictly above it the penalty is charged in full. -/
theorem loss_tie (a s pen fee S : ℝ) (act : Action) :
    (a+(act.retain:ℝ)*(S-a) = s → printedLoss a s pen fee act S =
      (1-(act.retain:ℝ))*(S-a) + (if act = .defer then fee else 0)) ∧
    (s < a+(act.retain:ℝ)*(S-a) → printedLoss a s pen fee act S =
      (1-(act.retain:ℝ))*(S-a) + pen + (if act = .defer then fee else 0)) := by
  unfold printedLoss
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_right (by rw [h]; exact lt_irrefl s)]; ring
  · rw [ite_eq_left h]

end Loss

section Program

/-- The tolerance of `deferral.py`: eight machine epsilons (`2⁻⁵²` each) times `max(1, |s|, |band|)`. -/
def edgeTol (s band : ℚ) : ℚ := 8/2^52*max (max 1 |s|) |band|

/-- The comparison of `deferral.py`, `decide`, on finite inputs: `fl` rounds the difference `est - ceiling` and the two
thresholds `-band - tol` and `band + tol`. A value that is not finite defers. -/
def programRule (fl : ℚ → ℚ) (s band : ℚ) : Reading ℚ → Action
  | .value x => if fl (x-s) < fl (-band-edgeTol s band) then .half
      else if fl (band+edgeTol s band) < fl (x-s) then .third else .defer
  | _ => .defer

/-- Rounding with relative error at most `2⁻⁵³`. -/
def Faithful (fl : ℚ → ℚ) : Prop := ∀ q, |fl q-q| ≤ 1/2^53*|q|

theorem edgeTol_lower (s band : ℚ) : 8/2^52 ≤ edgeTol s band ∧ 8/2^52*|band| ≤ edgeTol s band := by
  unfold edgeTol
  constructor
  · have : (1:ℚ) ≤ max (max 1 |s|) |band| := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

private theorem abs_one (q : ℚ) : (0 ≤ q ∧ |q| = q) ∨ (q ≤ 0 ∧ |q| = -q) := by
  rcases le_total 0 q with h | h
  · exact Or.inl ⟨h, abs_of_nonneg h⟩
  · exact Or.inr ⟨h, abs_of_nonpos h⟩

/-- **The program releases only printed actions.** For finite inputs, a nonnegative band and any rounding with relative
error at most `2⁻⁵³`, an action other than deferral is the action of the printed rule without tolerance. -/
theorem program_sound {fl : ℚ → ℚ} (hfl : Faithful fl) {s band x : ℚ} (hb : 0 ≤ band)
    (h : programRule fl s band (.value x) ≠ .defer) :
    programRule fl s band (.value x) = printedRule s band x := by
  obtain ⟨ht0, ht⟩ := edgeTol_lower s band
  rw [abs_of_nonneg hb] at ht
  have e1 := abs_le.1 (hfl (x-s))
  have e2 := abs_le.1 (hfl (-band-edgeTol s band))
  have e3 := abs_le.1 (hfl (band+edgeTol s band))
  rw [abs_of_nonpos (by linarith : -band-edgeTol s band ≤ 0)] at e2
  rw [abs_of_nonneg (by linarith : 0 ≤ band+edgeTol s band)] at e3
  unfold programRule at h ⊢
  simp only at h ⊢
  split_ifs at h ⊢ with h1 h2
  · refine ((printedRule_half _ _ _).2 ?_).symm
    have : x < s-band := by
      rcases abs_one (x-s) with ⟨h0, ha⟩ | ⟨h0, ha⟩ <;> rw [ha] at e1 <;> linarith [e1.1, e2.2]
    exact_mod_cast this
  · refine ((printedRule_third (by exact_mod_cast hb)).2 ?_).symm
    have : s+band < x := by
      rcases abs_one (x-s) with ⟨h0, ha⟩ | ⟨h0, ha⟩ <;> rw [ha] at e1 <;> linarith [e1.2, e3.1]
    exact_mod_cast this
  · exact absurd rfl h

/-- **Where the program and the printed rule differ.** Only outside an edge of the band and within two tolerances of it:
there the program defers and the printed rule acts. -/
theorem program_defer_window {fl : ℚ → ℚ} (hfl : Faithful fl) {s band x : ℚ} (hb : 0 ≤ band)
    (h : programRule fl s band (.value x) ≠ printedRule s band x) :
    programRule fl s band (.value x) = .defer ∧
      ((s-band-2*edgeTol s band ≤ x ∧ x < s-band) ∨ (s+band < x ∧ x ≤ s+band+2*edgeTol s band)) := by
  have hd : programRule fl s band (.value x) = .defer := by
    by_contra hne; exact h (program_sound hfl hb hne)
  refine ⟨hd, ?_⟩
  obtain ⟨ht0, ht⟩ := edgeTol_lower s band
  rw [abs_of_nonneg hb] at ht
  have e1 := abs_le.1 (hfl (x-s))
  have e2 := abs_le.1 (hfl (-band-edgeTol s band))
  have e3 := abs_le.1 (hfl (band+edgeTol s band))
  rw [abs_of_nonpos (by linarith : -band-edgeTol s band ≤ 0)] at e2
  rw [abs_of_nonneg (by linarith : 0 ≤ band+edgeTol s band)] at e3
  rw [hd] at h
  have hp : ¬ (s-band ≤ x ∧ x ≤ s+band) := by
    rintro ⟨h1, h2⟩
    exact h (printedRule_defer.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩).symm
  unfold programRule at hd
  simp only at hd
  split_ifs at hd with h1 h2
  rw [not_lt] at h1 h2
  rcases lt_or_ge x (s-band) with hx | hx
  · left
    refine ⟨?_, hx⟩
    rw [abs_of_nonpos (by linarith : x-s ≤ 0)] at e1
    linarith [e1.2, e2.1]
  · right
    have hx' : s+band < x := by by_contra hc; exact hp ⟨hx, not_lt.1 hc⟩
    refine ⟨hx', ?_⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ x-s)] at e1
    linarith [e1.1, e3.2]

/-- If the checker accepts an action for an enclosure, the program on any finite input from the enclosure gives that
action or defers. -/
theorem program_within_certificate {fl : ℚ → ℚ} (hfl : Faithful fl) {s band lo hi x : ℚ} {act : Action}
    (h : decisionCheck s band lo hi act = true) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    programRule fl s band (.value x) = act ∨ programRule fl s band (.value x) = .defer := by
  by_cases hd : programRule fl s band (.value x) = .defer
  · exact Or.inr hd
  · left
    rw [program_sound hfl ((decisionCheck_iff _ _ _ _ _).1 h).1 hd]
    exact decisionCheck_sound h (by exact_mod_cast hlo) (by exact_mod_cast hhi)

/-- A missing or infinite estimate defers in both rules. -/
theorem program_not_finite (fl : ℚ → ℚ) (s band : ℚ) :
    programRule fl s band .nan = .defer ∧ programRule fl s band .posInf = .defer ∧
    programRule fl s band .negInf = .defer ∧ printedRead s band .nan = .defer ∧
    printedRead s band .posInf = .defer ∧ printedRead s band .negInf = .defer :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The nearest integer, ties to the even one. -/
def roundEven (q : ℚ) : ℤ :=
  if q-⌊q⌋ < 1/2 then ⌊q⌋ else if 1/2 < q-⌊q⌋ then ⌊q⌋+1 else if ⌊q⌋%2 = 0 then ⌊q⌋ else ⌊q⌋+1

theorem roundEven_error (q : ℚ) : |(roundEven q:ℚ)-q| ≤ 1/2 := by
  have h0 := Int.floor_le q
  have h1 := Int.lt_floor_add_one q
  unfold roundEven
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

/-- Rounding to 53 significant binary digits, ties to even. This is binary64 rounding as long as the result is neither
too large nor too small for the format: the exponent has no bounds here. -/
def fl64 (q : ℚ) : ℚ := if q = 0 then 0 else roundEven (q/2^(Int.log 2 |q|-52))*2^(Int.log 2 |q|-52)

theorem fl64_error : Faithful fl64 := by
  intro q
  unfold fl64
  split_ifs with h
  · simp [h]
  · have hq : 0 < |q| := abs_pos.2 h
    have hl := Int.zpow_log_le_self (b := 2) (by norm_num) hq
    push_cast at hl
    set e := Int.log 2 |q|
    have hp : (0:ℚ) < 2^(e-52) := by positivity
    have hs : (2:ℚ)^e = 2^52*2^(e-52) := by
      rw [zpow_sub₀ (by norm_num)]; norm_num; ring
    have hr := roundEven_error (q/2^(e-52))
    have : (roundEven (q/2^(e-52)):ℚ)*2^(e-52)-q = ((roundEven (q/2^(e-52)):ℚ)-q/2^(e-52))*2^(e-52) := by
      field_simp
    rw [this, abs_mul, abs_of_pos hp]
    have h3 := mul_le_mul_of_nonneg_right hr hp.le
    rw [hs] at hl
    linarith

/-- The rule that subtracts and compares without a tolerance (`plain_decide` in `deferral_designs.py`). -/
def plainRule (fl : ℚ → ℚ) (s band x : ℚ) : Action :=
  if fl (x-s) < -band then .half else if band < fl (x-s) then .third else .defer

/-- The strict breach as `loss` in `deferral.py` evaluates it, `a + theta * (S - a) > ceiling`, every operation
rounded and no tolerance. -/
def programBreach (fl : ℚ → ℚ) (a θ s S : ℚ) : Bool := decide (s < fl (a+fl (θ*fl (S-a))))

end Program

section Examples

/-- Accepted: an enclosure clear of the edges, one half; one third; a deferral that touches both edges. -/
theorem decision_accepted :
    decisionCheck (51/100) (2/100) (47/100) (48/100) .half = true ∧
    decisionCheck (51/100) (2/100) (54/100) (55/100) .third = true ∧
    decisionCheck (51/100) (2/100) (49/100) (53/100) .defer = true := by decide +kernel

/-- Rejected: an enclosure that touches the edge `0.49` while one half is claimed, one that straddles it, the wrong
side, and an empty enclosure. -/
theorem decision_rejected :
    decisionCheck (51/100) (2/100) (47/100) (49/100) .half = false ∧
    (∀ act, decisionCheck (51/100) (2/100) (48/100) (50/100) act = false) ∧
    decisionCheck (51/100) (2/100) (54/100) (55/100) .half = false ∧
    decisionCheck (51/100) (2/100) (48/100) (47/100) .half = false := by
  refine ⟨by decide +kernel, fun act => ?_, by decide +kernel, by decide +kernel⟩
  cases act <;> decide +kernel

/-- Fixture N06 in the arithmetic of the program. The numbers `0.49`, `0.51`, `0.53`, `0.02` are the nearest binary64
values. All three estimates defer, the values `0.48999` and `0.53001` act, and what is not finite defers. Without the
tolerance `0.49` gives one half and `0.53` one third. -/
theorem fixture_N06 :
    programRule fl64 (fl64 (51/100)) (fl64 (2/100)) (.value (fl64 (49/100))) = .defer ∧
    programRule fl64 (fl64 (51/100)) (fl64 (2/100)) (.value (fl64 (51/100))) = .defer ∧
    programRule fl64 (fl64 (51/100)) (fl64 (2/100)) (.value (fl64 (53/100))) = .defer ∧
    programRule fl64 (fl64 (51/100)) (fl64 (2/100)) (.value (fl64 (48999/100000))) = .half ∧
    programRule fl64 (fl64 (51/100)) (fl64 (2/100)) (.value (fl64 (53001/100000))) = .third ∧
    programRule fl64 (fl64 (51/100)) 0 (.value (fl64 (51/100))) = .defer ∧
    programRule fl64 (fl64 (51/100)) (fl64 (2/100)) .nan = .defer ∧
    programRule fl64 (fl64 (51/100)) (fl64 (2/100)) .posInf = .defer ∧
    programRule fl64 (fl64 (51/100)) (fl64 (2/100)) .negInf = .defer ∧
    plainRule fl64 (fl64 (51/100)) (fl64 (2/100)) (fl64 (49/100)) = .half ∧
    plainRule fl64 (fl64 (51/100)) (fl64 (2/100)) (fl64 (53/100)) = .third := by decide +kernel

/-- The rounded constants are the binary64 values that Python stores for the same decimals. -/
theorem fl64_values :
    fl64 (49/100) = 2206763817411543/2^52 ∧ fl64 (51/100) = 2296835809958953/2^52 ∧
    fl64 (53/100) = 2386907802506363/2^52 ∧ fl64 (2/100) = 5764607523034235/2^58 ∧
    fl64 (fl64 (49/100)-fl64 (51/100)) = -45035996273705/2^51 := by decide +kernel

/-- A tie that the program counts as a breach: with `a = 0.2`, `S = 0.78` and one half retained the budget is exactly
`0.49` in decimals, so at the ceiling `0.49` the printed loss has no penalty. The comparison on the stored binary64
values reports a breach. -/
theorem program_breach_tie :
    programBreach fl64 (fl64 (1/5)) (1/2) (fl64 (49/100)) (fl64 (78/100)) = true ∧
    ¬ (((49/100:ℚ):ℝ) < ((1/5:ℚ):ℝ)+((1/2:ℚ):ℝ)*(((78/100:ℚ):ℝ)-((1/5:ℚ):ℝ))) := by
  refine ⟨by decide +kernel, ?_⟩
  norm_num

/-- A case in which the two rules differ: with ceiling `1/2` and band `1/64` (both exact in binary) the estimate
`31/64 - 2⁻⁵⁰` is strictly below the edge. The printed rule retains one half; the program defers. -/
theorem program_differs :
    programRule fl64 (1/2) (1/64) (.value (31/64-1/2^50)) = .defer ∧
    printedRule ((1/2:ℚ):ℝ) ((1/64:ℚ):ℝ) ((31/64-1/2^50:ℚ):ℝ) = .half := by
  refine ⟨by decide +kernel, (printedRule_half _ _ _).2 ?_⟩
  have : (31/64-1/2^50:ℚ) < 1/2-1/64 := by norm_num
  exact_mod_cast this

/-- Fixture N07, accepted: `a = 0.2`, ceiling `0.5`, penalty `0.25`, fee `0.01`. At `S = 0.8` one half leaves the budget
exactly at the ceiling and costs `0.3`; just above it costs `0.25` more; a deferral costs `0.41`. -/
theorem loss_accepted :
    lossCheck (1/5) (1/2) (1/4) (1/100) (4/5) (4/5) .half (3/10) (3/10) = true ∧
    lossCheck (1/5) (1/2) (1/4) (1/100) (801/1000) (801/1000) .half (1101/2000) (1101/2000) = true ∧
    lossCheck (1/5) (1/2) (1/4) (1/100) (4/5) (4/5) .defer (41/100) (41/100) = true ∧
    lossCheck (1/5) (1/2) (1/4) (1/100) (4/5) (4/5) .third (2/5) (2/5) = true := by decide +kernel

/-- Rejected: a penalty at equality, a deferral without its fee, and a breach without its penalty. -/
theorem loss_rejected :
    lossCheck (1/5) (1/2) (1/4) (1/100) (4/5) (4/5) .half (11/20) (11/20) = false ∧
    lossCheck (1/5) (1/2) (1/4) (1/100) (4/5) (4/5) .defer (2/5) (2/5) = false ∧
    lossCheck (1/5) (1/2) (1/4) (1/100) (801/1000) (801/1000) .half (601/2000) (601/2000) = false := by
  decide +kernel

/-- The interval rule: a tie at the upper end complies, a tie at the lower end does not certify a breach. -/
theorem verdict_examples :
    verdict (1/5) (1/2) (1/2) (7/10) (4/5) = .comply ∧ verdict (1/5) (1/2) (1/2) (4/5) (9/10) = .unresolved ∧
    verdict (1/5) (1/2) (1/2) (81/100) (9/10) = .breach := by decide +kernel

end Examples

end Paper1Revision96C
