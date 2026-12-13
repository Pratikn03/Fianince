import PublicationRevision96c4

/-!
# Paper 1, Revision 96C, part 5: accepted examples and damaged ones

Every stage has at least one accepted certificate, evaluated by the kernel, and damaged certificates that are proved
to be rejected (mutations M13 to M15 of the plan). Where possible the rejection is proved for every certificate, not
for one. The populations are the one-group economies of `targets_and_roots.py`: `a = r = 0.2`, `w = 0.15`, `σ_ξ = 1`
and `A = 0.6/(1 + ρ²)`, for `ρ = σ_F = 3` (one root above `D_min`) and `ρ = 1.1` (two roots, `0.8` and about `0.867`).
-/

open Set
open scoped BigOperators Matrix

namespace Paper1Revision96C

open Paper1Revision29 Paper1Revision30 Paper1Revision32 Paper1Revision33 Paper1Revision40 Paper1Revision40b

section RootExamples

/-- `ρ = 3` with the cut `θ`: `t = 2Aσ_Fσ_ξ = 0.36`, `c = 2Aσ_F² = 1.08`. -/
def box3 (θ : ℚ) : Box := ⟨.pt (1/5), .pt (36/100), .pt (108/100), .pt θ, 20⟩

/-- A neighbourhood of the same primitives, with the cut of one half. -/
def wideBox : Box := ⟨⟨199/1000, 201/1000⟩, ⟨359/1000, 361/1000⟩, ⟨1079/1000, 1081/1000⟩, .pt (1/2), 20⟩

/-- `ρ = 1.1`, no cut: `t = 132/221`, `c = 726/1105`. -/
def box11 : Box := ⟨.pt (1/5), .pt (132/221), .pt (726/1105), .pt 1, 20⟩

def oneW : Fin 1 → Iv := ![.pt (15/100)]

def oneR : Fin 1 → Iv := ![.pt (1/5)]

def cells11 : List Iv := [⟨87/100, 109/125⟩, ⟨109/125, 219/250⟩, ⟨219/250, 221/250⟩, ⟨221/250, 901/1000⟩,
  ⟨901/1000, 237/250⟩, ⟨237/250, 1⟩]

theorem box3_has (θ : ℚ) : (box3 θ).Has ((1/5:ℚ):ℝ) ((36/100:ℚ):ℝ) ((108/100:ℚ):ℝ) θ :=
  ⟨Iv.has_pt _, Iv.has_pt _, Iv.has_pt _, Iv.has_pt _⟩

theorem box11_has : box11.Has ((1/5:ℚ):ℝ) ((132/221:ℚ):ℝ) ((726/1105:ℚ):ℝ) ((1:ℚ):ℝ) :=
  ⟨Iv.has_pt _, Iv.has_pt _, Iv.has_pt _, Iv.has_pt _⟩

theorem oneW_has : ∀ i, (oneW i).Has ((fun _ : Fin 1 => ((15/100:ℚ):ℝ)) i) := fun i => by
  fin_cases i; exact Iv.has_pt _

theorem oneR_has : ∀ i, (oneR i).Has ((fun _ : Fin 1 => ((1/5:ℚ):ℝ)) i) := fun i => by
  fin_cases i; exact Iv.has_pt _

/-- Accepted: the larger root of the economy with two roots; and the cut economy for every choice of the primitives, the
weight and the memory rate in a box. -/
theorem root_accepted :
    popCheck box11 oneW oneR (173/200) (87/100) cells11 ⟨355/1000, 361/1000⟩ = true ∧
    popCheck wideBox ![⟨149/1000, 151/1000⟩] ![⟨19/100, 21/100⟩] (23/25) (93/100)
      [⟨93/100, 237/250⟩, ⟨237/250, 1⟩] ⟨253/1000, 325/1000⟩ = true := by decide +kernel

/-- What the first certificate says: the principal root lies in `(0.865, 0.87)` and the budget in `[0.355, 0.361]`. -/
theorem root_example : ∃ D, IsGreatest {z | z ∈ dealerDomain ((1/5:ℚ):ℝ) ((132/221:ℚ):ℝ)
      (fun _ : Fin 1 => ((1/5:ℚ):ℝ)) ∧ z-1+((1:ℚ):ℝ)*dealerImpact ((1/5:ℚ):ℝ) ((132/221:ℚ):ℝ) ((726/1105:ℚ):ℝ) z*
        finiteStieltjes Finset.univ (fun _ : Fin 1 => ((15/100:ℚ):ℝ)) (fun _ => ((1/5:ℚ):ℝ)) z = 0} D ∧
      ((173/200:ℚ):ℝ) < D ∧ D < ((87/100:ℚ):ℝ) := by
  obtain ⟨D, h1, h2, h3, _⟩ := popCheck_sound root_accepted.1 box11_has oneW_has oneR_has
  exact ⟨D, h1, h2, h3⟩

/-- The smaller root of the same economy is exactly `0.8`: its residual is zero. -/
theorem smaller_root_residual : ((4/5:ℚ):ℝ)-1+((1:ℚ):ℝ)*dealerImpact ((1/5:ℚ):ℝ) ((132/221:ℚ):ℝ) ((726/1105:ℚ):ℝ)
    ((4/5:ℚ):ℝ)*finiteStieltjes Finset.univ (fun _ : Fin 1 => ((15/100:ℚ):ℝ)) (fun _ => ((1/5:ℚ):ℝ))
      ((4/5:ℚ):ℝ) = 0 := by
  have hs : Real.sqrt ((((4/5:ℚ):ℝ)-((1/5:ℚ):ℝ))^2-((132/221:ℚ):ℝ)^2) = 63/1105 := by
    rw [show (((4/5:ℚ):ℝ)-((1/5:ℚ):ℝ))^2-((132/221:ℚ):ℝ)^2 = (63/1105:ℝ)^2 by push_cast; norm_num]
    exact Real.sqrt_sq (by norm_num)
  unfold dealerImpact dealerDen finiteStieltjes
  rw [hs]
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]
  push_cast; norm_num

/-- **Mutation M14.** In the economy with two roots every certificate whose bracket ends at or below `0.865` is
rejected, whatever its left end, its cells and its budget are. This covers every narrow enclosure of the smaller root
`0.8`. -/
theorem smaller_root_example (l u : ℚ) (hu : u ≤ 173/200) (cells : List Iv) (B : Iv) :
    popCheck box11 oneW oneR l u cells B = false := by
  obtain ⟨D, h1, h2, _⟩ := root_example
  have hu' : (u:ℝ) ≤ ((173/200:ℚ):ℝ) := by exact_mod_cast hu
  exact popCheck_rejects box11_has oneW_has oneR_has (hu'.trans h2.le) h1.1.1.2.2 h1.1.2 l cells B

/-- **Mutation M15.** The same certificate with a cell left out, with a bracket that stops short of the root, with a
bracket that starts above it, and with a budget enclosure that is too narrow. -/
theorem root_damaged :
    popCheck box11 oneW oneR (173/200) (87/100) (cells11.eraseIdx 2) ⟨355/1000, 361/1000⟩ = false ∧
    popCheck box11 oneW oneR (173/200) (87/100) cells11.dropLast ⟨355/1000, 361/1000⟩ = false ∧
    popCheck box11 oneW oneR (173/200) (867/1000) (⟨867/1000, 87/100⟩ :: cells11) ⟨355/1000, 361/1000⟩ = false ∧
    popCheck box11 oneW oneR (868/1000) (87/100) cells11 ⟨355/1000, 361/1000⟩ = false ∧
    popCheck box11 oneW oneR (173/200) (87/100) cells11 ⟨355/1000, 356/1000⟩ = false := by decide +kernel

/-- A damaged checker: on the tail it tests the upper end of the enclosure instead of the lower one. -/
def reversedCheck (FI : Iv → Option Iv) (l u : ℚ) (Z : Iv) : Bool :=
  decide (l < u) && decide (u < 1) && negOn FI (Iv.pt l) && decide (Z = ⟨u, 1⟩) &&
    match FI Z with
    | some Y => decide (0 < Y.hi)
    | none => false

/-- With the inequality reversed the bracket `[0.805, 0.81]`, which contains no root, would pass; the checker rejects it
with every chain of cells. -/
theorem reversed_inequality :
    reversedCheck (eqIv box11 (stieltjesIv oneW oneR)) (805/1000) (81/100) ⟨81/100, 1⟩ = true ∧
    ∀ cells B, popCheck box11 oneW oneR (805/1000) (81/100) cells B = false :=
  ⟨by decide +kernel, fun cells B => smaller_root_example _ _ (by norm_num) cells B⟩

/-- The rise of the function from `x` to `y` is certified to be less than `m (y - x)`. -/
def riseBelow (FI : Iv → Option Iv) (x y m : ℚ) : Bool := match FI (.pt x), FI (.pt y) with
  | some X, some Y => decide (Y.hi-X.lo < m*(y-x))
  | _, _ => false

theorem riseBelow_sound {FI : Iv → Option Iv} {F : ℝ → ℝ} (hF : Encloses FI F) {x y m : ℚ}
    (h : riseBelow FI x y m = true) : F y-F x < m*(y-x) := by
  unfold riseBelow at h
  split at h
  · next X Y h1 h2 =>
    have h3 : (Y.hi:ℝ)-X.lo < m*(y-x) := by exact_mod_cast of_decide_eq_true h
    linarith [(hF _ _ h1 x (Iv.has_pt x)).1, (hF _ _ h2 y (Iv.has_pt y)).2]
  · exact absurd h (by simp)

/-- **A slope bound that does not hold.** The first case of `certificate_cases` in `targets_and_roots.py` supplies the
slope bound `0.5` for the bracket `[0.85, 0.89]` of this economy. The function rises by less than `0.44 · 0.01` from
`0.85` to `0.86`, so `0.5` is not a lower bound of the slope on the bracket, and the hypothesis `hslope` of
`appendix_certificate` fails with that number. -/
theorem script_slope_bound_fails :
    let F : ℝ → ℝ := fun z => z-1+((1:ℚ):ℝ)*dealerImpact ((1/5:ℚ):ℝ) ((132/221:ℚ):ℝ) ((726/1105:ℚ):ℝ) z*
      finiteStieltjes Finset.univ (fun _ : Fin 1 => ((15/100:ℚ):ℝ)) (fun _ => ((1/5:ℚ):ℝ)) z
    F ((86/100:ℚ):ℝ)-F ((85/100:ℚ):ℝ) < ((44/100:ℚ):ℝ)*(((86/100:ℚ):ℝ)-((85/100:ℚ):ℝ)) :=
  riseBelow_sound (has_eq box11_has (has_stieltjes oneW_has oneR_has)) (by decide +kernel)

/-- Enclosure of the cubic `(z - 0.8)(z - 0.85)(z - 0.9)`. -/
def cubicIv (Z : Iv) : Option Iv :=
  some (((Z.sub (.pt (4/5))).mul (Z.sub (.pt (17/20)))).mul (Z.sub (.pt (9/10))))

theorem has_cubic : Encloses cubicIv (fun z => (z-((4/5:ℚ):ℝ))*(z-((17/20:ℚ):ℝ))*(z-((9/10:ℚ):ℝ))) := by
  intro Z Y h z hz
  obtain rfl := Option.some.inj h
  exact Iv.has_mul (Iv.has_mul (Iv.has_sub hz (Iv.has_pt _)) (Iv.has_sub hz (Iv.has_pt _)))
    (Iv.has_sub hz (Iv.has_pt _))

/-- The signs at the two ends of a bracket do not show that its root is the largest one. For the cubic the bracket
`[0.79, 0.81]` has the right signs and is rejected with every chain of cells; the bracket `[0.89, 0.91]` is accepted. -/
theorem end_signs_do_not_suffice :
    negOn cubicIv (.pt (79/100)) = true ∧ posOn cubicIv (.pt (81/100)) = true ∧
    (∀ cells, rootCheck cubicIv (79/100) (81/100) cells = false) ∧
    rootCheck cubicIv (89/100) (91/100) [⟨91/100, 1⟩] = true := by
  refine ⟨by decide +kernel, by decide +kernel, fun cells => ?_, by decide +kernel⟩
  exact smaller_root_rejected has_cubic (z := ((9/10:ℚ):ℝ)) (by push_cast; norm_num) (by push_cast; norm_num)
    (by simp) cells

/-- The hypotheses of `appendix_certificate` can be met. -/
theorem appendix_certificate_example :
    ∃ D, IsGreatest {z : ℝ | z ∈ Icc (1/2) 1 ∧ z-4/5 = 0} D ∧ |((79/100:ℝ)+81/100)/2-D| ≤ (1/100+1/50*1)/1 := by
  refine appendix_certificate (F := fun z => z-4/5) (Fhat := fun z => z-4/5) (l := 7/10) (u := 9/10) (N := 1)
    one_pos zero_le_one (by norm_num) one_pos (by fun_prop) (fun z _ => by simp) (fun x _ y _ => ?_)
    (fun x _ y _ _ => by simp) (by norm_num) (fun k hk => ?_) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  · rw [one_mul, sub_sub_sub_cancel_right]
  · have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    norm_num
    linarith

end RootExamples

section LinearExamples

/-- A record of six pricing errors. -/
def recA : List ℚ := [3, -3, -1, -3, -2, 2]

/-- Seven prices. -/
def priceB : List ℚ := [0, -3, 0, 3, 1, -2, 0]

/-- Least squares on two lags: rounded coefficients, floor `4.9`, rounded weights of the squares. -/
def certA : LinCert 2 :=
  ⟨![34331/100000, 3465/100000], 49/10, 5, [(3/4, ![1, 1]), (6/5, ![0, 1])], 1/10000⟩

/-- Yule–Walker with one lag from return covariances of depth three. -/
def certB : LinCert 1 := ⟨![40984/100000], 12, 12, [(1/5, ![1])], 1/10000⟩

theorem linear_accepted : olsCheck recA 6 2 certA = true ∧ ywCheck priceB 6 3 1 certB = true := by decide +kernel

/-- The moments of the record, exactly. -/
theorem moments_accepted :
    momentCheck recA 6 2 ![![23/4, 3/4], ![3/4, 7]] ![2, 1/2] = true ∧
    (∀ i, ywMatrix (changes priceB) 6 3 1 i i = 61/5) ∧ (∀ i, ywVector (changes priceB) 6 3 1 i = 5) := by
  decide +kernel

/-- **Mutation M13, statistics.** Rejected as the moments of the same record: lags shifted by one, the divisor `n` in
place of `n - l`, the record centered at its mean, and a record with a row missing. The last line: the shifted lag and
the divisor `n` also change the return statistic. -/
theorem moments_damaged :
    momentCheck recA 6 2 (fun i j => window 6 2 (entry recA) i.val j.val) (fun i => window 6 2 (entry recA) i.val 0)
      = false ∧
    momentCheck recA 6 2 (fun i j => olsMatrix recA 6 2 i j*(4/6)) (fun i => olsVector recA 6 2 i*(4/6)) = false ∧
    momentCheck recA 6 2 (olsMatrix (recA.map fun x => x-recA.sum/6) 6 2)
      (olsVector (recA.map fun x => x-recA.sum/6) 6 2) = false ∧
    momentCheck (recA.drop 1) 6 2 (olsMatrix (recA.drop 1) 6 2) (olsVector (recA.drop 1) 6 2) = false ∧
    (retLag 6 (entry (changes priceB)) 1 ≠ retLag 6 (entry (changes priceB)) 2 ∧
      retLag 6 (entry (changes priceB)) 1 ≠
        sumN (fun i => entry (changes priceB) i*entry (changes priceB) (i+1)) 5/6) := by
  decide +kernel

/-- **Mutation M13, order.** The coefficient of the regression on one lag, padded with a zero, is not accepted as a
fit on two lags with error up to `0.01`, whatever the rest of the certificate says. -/
theorem wrong_order_rejected (q m M : ℚ) (sq : List (ℚ × (Fin 2 → ℚ))) :
    olsCheck recA 6 2 ⟨![q, 0], m, M, sq, 1/100⟩ = false := by
  refine wrong_fit_rejected 1 ?_
  have h := (olsCheck_sound linear_accepted.1).2.2.2.2 1
  have h' := abs_le.1 h
  simp only [certA, Matrix.cons_val_one, Matrix.cons_val_zero] at h' ⊢
  push_cast at h' ⊢
  rw [sub_zero]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  norm_num at h' ⊢
  linarith [h'.1]

/-- A singular fit is rejected with every certificate: the constant record on two lags. `deferral.py` returns
coefficients that are not numbers for such a record, and defers. -/
theorem singular_rejected (C : LinCert 2) : olsCheck [1, 1, 1, 1, 1] 5 2 C = false := by
  have h : linCheck (olsMatrix [1, 1, 1, 1, 1] 5 2) (olsVector [1, 1, 1, 1, 1] 5 2) C = false := by
    refine linCheck_singular (fun hp => ?_) _ _
    have hx : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 0
    have h1 := hp.dotProduct_mulVec_pos hx
    have e : ∀ i j, olsMatrix [1, 1, 1, 1, 1] 5 2 i j = 1 := by decide +kernel
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, realMatrix, e] at h1
  unfold olsCheck
  rw [h, Bool.and_false]

/-- Damaged certificates for the sound record: a floor above the smallest eigenvalue, a wrong first coefficient, a
negative weight, and an error smaller than the residual allows. -/
theorem linear_damaged :
    olsCheck recA 6 2 { certA with m := 6, M := 6 } = false ∧
    olsCheck recA 6 2 { certA with phi := ![35/100, 3465/100000] } = false ∧
    olsCheck recA 6 2 { certA with squares := [(3/4, ![1, 1]), (-6/5, ![0, 1])] } = false ∧
    olsCheck recA 6 2 { certA with e := 1/1000000 } = false := by decide +kernel

end LinearExamples

section ChainExamples

/-- The dealer equation after a cut of one half, for the fit to `recA`. -/
def rootA : RootCert := ⟨939/1000, 941/1000, [⟨941/1000, 473/500⟩, ⟨473/500, 973/1000⟩, ⟨973/1000, 1⟩],
  ⟨27/100, 281/1000⟩⟩

/-- The same for the fit to `priceB`. -/
def rootB : RootCert := ⟨229/250, 459/500, [⟨459/500, 23/25⟩, ⟨23/25, 929/1000⟩, ⟨929/1000, 97/100⟩, ⟨97/100, 1⟩],
  ⟨278/1000, 288/1000⟩⟩

/-- Accepted chains at fixed impact (`a = 0.2`, one half retained, band `0.02`): the estimate is about `0.289`, so the
action is one half at the ceiling `0.32`, a deferral at `0.30` and one third at `0.26`. -/
theorem passive_accepted :
    passiveCheck recA 6 2 (.pt (1/5)) (1/2) (32/100) (2/100) certA (1/1000) .half = true ∧
    passiveCheck recA 6 2 (.pt (1/5)) (1/2) (30/100) (2/100) certA (1/1000) .defer = true ∧
    passiveCheck recA 6 2 (.pt (1/5)) (1/2) (26/100) (2/100) certA (1/1000) .third = true := by decide +kernel

/-- Accepted chains in equilibrium, from pricing errors at three ceilings and from prices. -/
theorem equilibrium_accepted :
    equilibriumCheck recA 6 2 two_pos (box3 (1/2)) (3/5) (33/100) (2/100) certA rootA .half = true ∧
    equilibriumCheck recA 6 2 two_pos (box3 (1/2)) (3/5) (28/100) (2/100) certA rootA .defer = true ∧
    equilibriumCheck recA 6 2 two_pos (box3 (1/2)) (3/5) (24/100) (2/100) certA rootA .third = true ∧
    returnCheck priceB 6 3 1 one_pos (box3 (1/2)) (3/5) (33/100) (2/100) certB rootB .half = true := by decide +kernel

/-- What the first equilibrium chain says about the estimator of Main Theorem 7.3(iv) on this record. -/
theorem equilibrium_example :
    ∃ b, errorCutFromRecord 6 2 two_pos (record recA 6) ((1/5:ℚ):ℝ) ((1/2:ℚ):ℝ) ((3/5:ℚ):ℝ)
        (dealerImpact ((1/5:ℚ):ℝ) ((36/100:ℚ):ℝ) ((108/100:ℚ):ℝ)) = some b ∧
      (⟨27/100, 281/1000⟩ : Iv).Has b ∧ printedRule ((33/100:ℚ):ℝ) ((2/100:ℚ):ℝ) b = .half :=
  equilibriumCheck_sound equilibrium_accepted.1 (box3_has (1/2))

/-- Damaged chains are rejected: the opposite action, an enclosure that straddles an edge of the band (with every
action), a fit of another record, a missing cell, and a root bracket that is too low. With a damaged link the total
decision is deferral. -/
theorem chain_damaged :
    equilibriumCheck recA 6 2 two_pos (box3 (1/2)) (3/5) (33/100) (2/100) certA rootA .third = false ∧
    (∀ act, equilibriumCheck recA 6 2 two_pos (box3 (1/2)) (3/5) (295/1000) (2/100) certA rootA act = false) ∧
    equilibriumCheck [3, -3, -1, -3, 2, 2] 6 2 two_pos (box3 (1/2)) (3/5) (33/100) (2/100) certA rootA .half = false ∧
    certifiedAction recA 6 2 two_pos (box3 (1/2)) (3/5) (33/100) (2/100) certA rootA = .half ∧
    certifiedAction recA 6 2 two_pos (box3 (1/2)) (3/5) (33/100) (2/100) certA
      { rootA with cells := rootA.cells.eraseIdx 1 } = .defer ∧
    certifiedAction recA 6 2 two_pos (box3 (1/2)) (3/5) (33/100) (2/100) certA
      { rootA with lo := 92/100, hi := 93/100 } = .defer := by
  refine ⟨by decide +kernel, fun act => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  cases act <;> decide +kernel

/-- The two economies of Supplement Section `app:revisiondecision` (`a = 0.3`, `κ = 0.5`, ceiling `0.375`). Their
budgets are exactly `0.3 + 60/299` and `0.3 + 1/22 + 9/58`. Both exceed the ceiling without a cut, and one third of
the feedback meets it in both. After the halt of the largest class economy 1 meets the ceiling and economy 0, whose
remaining memory rate is `1/2 - δ` with `δ = 0.05/√3`, does not. -/
theorem supplement_example :
    verdict (3/10) 1 (3/8) (3/10+60/299) (3/10+60/299) = .breach ∧
    verdict (3/10) 1 (3/8) (3/10+1/22+9/58) (3/10+1/22+9/58) = .breach ∧
    verdict (3/10) (1/3) (3/8) (3/10+60/299) (3/10+60/299) = .comply ∧
    verdict (3/10) (1/3) (3/8) (3/10+1/22+9/58) (3/10+1/22+9/58) = .comply ∧
    verdict (3/10) 1 (3/8) (3/10+1/22) (3/10+1/22) = .comply ∧
    ∀ δ : ℝ, 0 < δ → δ^2 = (1/20)^2/3 →
      (3/10:ℝ)+(1/20)/(1-(1/2+δ))+(1/20)/(1-(1/2-δ)) = 3/10+60/299 ∧ (3/8:ℝ) < 3/10+(1/20)/(1-(1/2-δ)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro δ h0 h
  have h1 : δ < 1/10 := by nlinarith
  have e1 : 1-(1/2+δ) ≠ 0 := by intro h2; linarith
  have e2 : 1-(1/2-δ) ≠ 0 := by intro h2; linarith
  constructor
  · have e : (1/20:ℝ)/(1-(1/2+δ))+(1/20)/(1-(1/2-δ)) = 60/299 := by
      rw [div_add_div _ _ e1 e2, div_eq_iff (mul_ne_zero e1 e2)]
      linear_combination (60/299)*h
    linarith
  · have h3 : (3/40:ℝ) < (1/20)/(1-(1/2-δ)) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    linarith

end ChainExamples

end Paper1Revision96C
