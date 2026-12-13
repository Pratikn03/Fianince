import PublicationRevision95f8

/-!
# Paper 1, Revision 95f9: the covariances of the history exhibit (Online Supplement, Section S-app:revisiondecision)

The state `s_t = (x_t, u_{1,t+1}, u_{2,t+1})` of each economy has the stationary covariance `statCov e`, the only
solution
of `P = F P Fᵀ + G Gᵀ`. `histCov` is the covariance of any list of prices and noisy reports built from it.

* `statCov_enc`: enclosures of `F^h P`, `h ≤ 3`.
* `hist_moments`: `histCov` is the matrix of second moments of the listed variables on a stationary path.
* `aff_cert`: positive definiteness and the affinity of two such records.
-/

namespace Paper1Revision95F

open MeasureTheory ProbabilityTheory Set Matrix Paper1Revision81 Paper1Revision87

/-! ## The two economies -/

/-- Transition matrix and loading of the news in economies 0 and 1 of the two-class pair. -/
noncomputable def ecoF : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![
  transition 0.3 0.5 (0.2 / 2) (0.2 / 2) (0.5 - 0.05 / √3) (0.5 + 0.05 / √3),
  transition 0.3 0.5 (0.2 / 4) (3 * 0.2 / 4) (0.5 - 0.05) (0.5 + 0.05 / 3)]

noncomputable def ecoG : Fin 2 → Fin 3 → ℝ := ![loading (0.2 / 2) (0.2 / 2), loading (0.2 / 4) (3 * 0.2 / 4)]

namespace Iv

def rI (e : Fin 2) : Iv × Iv := if e = 0 then
    (sub (frac 5 (10 ^ 1)) (div (frac 5 (10 ^ 2)) (sqrt (frac 3 1))),
      add (frac 5 (10 ^ 1)) (div (frac 5 (10 ^ 2)) (sqrt (frac 3 1))))
  else (sub (frac 5 (10 ^ 1)) (frac 5 (10 ^ 2)), add (frac 5 (10 ^ 1)) (div (frac 5 (10 ^ 2)) (frac 3 1)))

def wI (e : Fin 2) : Iv × Iv := if e = 0 then
    (div (frac 2 (10 ^ 1)) (frac 2 1), div (frac 2 (10 ^ 1)) (frac 2 1))
  else (div (frac 2 (10 ^ 1)) (frac 4 1), div (mul (frac 3 1) (frac 2 (10 ^ 1))) (frac 4 1))

def FI (e : Fin 2) : Fin 3 → Fin 3 → Iv := ![![frac 3 (10 ^ 1), frac 5 (10 ^ 1), frac 5 (10 ^ 1)],
  ![mul (wI e).1 (frac 3 (10 ^ 1)), add (rI e).1 (mul (wI e).1 (frac 5 (10 ^ 1))), mul (wI e).1 (frac 5 (10 ^ 1))],
  ![mul (wI e).2 (frac 3 (10 ^ 1)), mul (wI e).2 (frac 5 (10 ^ 1)), add (rI e).2 (mul (wI e).2 (frac 5 (10 ^ 1)))]]

def GI (e : Fin 2) : Fin 3 → Iv := ![frac 1 1, (wI e).1, (wI e).2]

def mul3 (A B : Fin 3 → Fin 3 → Iv) : Fin 3 → Fin 3 → Iv := fun i j =>
  add (add (mul (A i 0) (B 0 j)) (mul (A i 1) (B 1 j))) (mul (A i 2) (B 2 j))

/-- The weights `w_i / (1 - r_i)` that the transition contracts. -/
def vI (e : Fin 2) : Fin 3 → Iv := ![frac 1 1, div (wI e).1 (sub (frac 1 1) (rI e).1),
  div (wI e).2 (sub (frac 1 1) (rI e).2)]

end Iv

theorem eco_rw (e : Fin 2) : ∃ w1 w2 r1 r2 : ℝ, In w1 (Iv.wI e).1 ∧ In w2 (Iv.wI e).2 ∧ In r1 (Iv.rI e).1 ∧
    In r2 (Iv.rI e).2 ∧ ecoF e = transition 0.3 0.5 w1 w2 r1 r2 ∧ ecoG e = loading w1 w2 := by
  fin_cases e
  · exact ⟨0.2 / 2, 0.2 / 2, 0.5 - 0.05 / √3, 0.5 + 0.05 / √3, (In.sci 2 1).div (In.ofNat 2),
      (In.sci 2 1).div (In.ofNat 2), (In.sci 5 1).sub ((In.sci 5 2).div (In.ofNat 3).sqrt),
      (In.sci 5 1).add ((In.sci 5 2).div (In.ofNat 3).sqrt), rfl, rfl⟩
  · exact ⟨0.2 / 4, 3 * 0.2 / 4, 0.5 - 0.05, 0.5 + 0.05 / 3, (In.sci 2 1).div (In.ofNat 4),
      ((In.ofNat 3).mul (In.sci 2 1)).div (In.ofNat 4), (In.sci 5 1).sub (In.sci 5 2),
      (In.sci 5 1).add ((In.sci 5 2).div (In.ofNat 3)), rfl, rfl⟩

theorem ecoF_enc (e : Fin 2) (i j : Fin 3) : In (ecoF e i j) (Iv.FI e i j) := by
  obtain ⟨w1, w2, r1, r2, h1, h2, h3, h4, hF, -⟩ := eco_rw e
  rw [hF]
  have a := In.sci 3 1
  have b := In.sci 5 1
  fin_cases i <;> fin_cases j
  · exact a
  · exact b
  · exact b
  · exact h1.mul a
  · exact h3.add (h1.mul b)
  · exact h1.mul b
  · exact h2.mul a
  · exact h2.mul b
  · exact h4.add (h2.mul b)

theorem ecoG_enc (e : Fin 2) (i : Fin 3) : In (ecoG e i) (Iv.GI e i) := by
  obtain ⟨w1, w2, r1, r2, h1, h2, h3, h4, -, hG⟩ := eco_rw e
  rw [hG]
  fin_cases i
  · exact In.one
  · exact h1
  · exact h2

theorem In.mul3 {A B : Matrix (Fin 3) (Fin 3) ℝ} {A' B' : Fin 3 → Fin 3 → Iv} (hA : ∀ i j, In (A i j) (A' i j))
    (hB : ∀ i j, In (B i j) (B' i j)) (i j : Fin 3) : In ((A * B) i j) (Iv.mul3 A' B' i j) := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  exact (((hA _ _).mul (hB _ _)).add ((hA _ _).mul (hB _ _))).add ((hA _ _).mul (hB _ _))

/-- The transition matrix has nonnegative entries and contracts a positive vector by `0.765`. -/
theorem eco_contract (e : Fin 2) : ∃ v : Fin 3 → ℝ, (∀ i, In (v i) (Iv.vI e i)) ∧ (∀ i, 0 < v i) ∧
    (∀ i j, 0 ≤ ecoF e i j) ∧ ∀ i, ∑ j, ecoF e i j * v j ≤ 0.765 * v i := by
  obtain ⟨w1, w2, r1, r2, h1, h2, h3, h4, hF, -⟩ := eco_rw e
  have hv : ∀ i, In ((![1, w1 / (1 - r1), w2 / (1 - r2)] : Fin 3 → ℝ) i) (Iv.vI e i) := by
    intro i
    fin_cases i
    · exact In.one
    · exact h1.div (In.one.sub h3)
    · exact h2.div (In.one.sub h4)
  refine ⟨_, hv, fun i => In.zero.lt (hv i) ?_, fun i j => In.zero.le (ecoF_enc e i j) ?_, fun i => ?_⟩
  · clear * -
    revert e i
    decide +kernel
  · clear * -
    revert e i j
    decide +kernel
  · rw [Fin.sum_univ_three]
    refine In.le (((ecoF_enc e i 0).mul (hv 0)).add ((ecoF_enc e i 1).mul (hv 1)) |>.add ((ecoF_enc e i 2).mul (hv 2)))
      ((In.sci 765 3).mul (hv i)) ?_
    clear * -
    revert e i
    decide +kernel

/-- **The stationary covariance** of the state: the only solution of `P = F P Fᵀ + G Gᵀ`. -/
theorem statCov_unique (e : Fin 2) :
    ∃! S : Matrix (Fin 3) (Fin 3) ℝ, S = ecoF e * S * (ecoF e)ᵀ + vecMulVec (ecoG e) (ecoG e) := by
  obtain ⟨v, -, hv, hF, hc⟩ := eco_contract e
  exact lyapunov_exists_unique hF hv (by norm_num) (by norm_num) hc _

noncomputable def statCov (e : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ := (statCov_unique e).choose

theorem statCov_eq (e : Fin 2) :
    statCov e = ecoF e * statCov e * (ecoF e)ᵀ + vecMulVec (ecoG e) (ecoG e) := (statCov_unique e).choose_spec.1

theorem statCov_of_eq (e : Fin 2) {S : Matrix (Fin 3) (Fin 3) ℝ}
    (h : S = ecoF e * S * (ecoF e)ᵀ + vecMulVec (ecoG e) (ecoG e)) : S = statCov e :=
        (statCov_unique e).choose_spec.2 S h

theorem statCov_symm (e : Fin 2) : (statCov e)ᵀ = statCov e := by
  refine statCov_of_eq e ?_
  conv_lhs => rw [statCov_eq e]
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  congr 1
  ext i j
  simp [vecMulVec_apply, mul_comm]

/-! ## Enclosures of `F^h P` -/

/-- Rational approximation, in units of `10⁻³⁰`, of the stationary covariance in economy 0. -/
def hatN0 : Fin 3 → Fin 3 → ℤ :=
  ![![1234009334601014716613718133981, 157727743269225786474027510190, 163886991351020320685401222550],
    ![157727743269225786474027510190, 24684590726748148122669816785, 26399174405346677313836659624],
    ![163886991351020320685401222550, 26399174405346677313836659624, 28373356865956737132276392372]]

def Iv.lagTab0 : ℕ → Fin 3 → Fin 3 → Iv
  | 0 => ![![⟨1601835697862875420673580080994875, 1601835697862875420673582677143305, true⟩,
      ⟨204742316470147213521953432266037, 204742316470147213521956028414467, true⟩,
      ⟨212737477586656819280055035706913, 212737477586656819280057631855343, true⟩],
    ![⟨204742316470147213521953432266037, 204742316470147213521956028414467, true⟩, ⟨32042430721178086793571122236927,
      32042430721178086793573718385357, true⟩, ⟨34268087583198644714935828613617, 34268087583198644714938424762047,
      true⟩],
    ![⟨212737477586656819280055035706913, 212737477586656819280057631855343, true⟩, ⟨34268087583198644714935828613617,
      34268087583198644714938424762047, true⟩, ⟨36830722930298687135478641884716, 36830722930298687135481238033146,
      true⟩]]
  | 1 => ![![⟨689290606387264642603066965039270, 689290606387264642603092926523564, true⟩,
      ⟨94577954093232529810828211859416, 94577954093232529810854173343709, true⟩, ⟨99370648532745711709212452715573,
      99370648532745711709238414199867, true⟩],
    ![⟨165389817297372718897046041492508, 165389817297372718897072002976801, true⟩, ⟨24554025469794191236386887945985,
      24554025469794191236412849430278, true⟩, ⟨26081874165335223042736381448428, 26081874165335223042762342932722,
      true⟩],
    ![⟨181439001429623788512780311400848, 181439001429623788512806272885142, true⟩, ⟨27581073680461245824181446361038,
      27581073680461245824207407845332, true⟩, ⟨29415637708336738201704467970122, 29415637708336738201730429454415,
      true⟩]]
  | 2 => ![![⟨380201591279677646485720333501786, 380201591279677646485979948344714, true⟩,
      ⟨54440935803097477473419698254663, 54440935803097477473679313097591, true⟩, ⟨57559950496659694134871228067274,
      57559950496659694135130842910201, true⟩],
    ![⟨115940674999761065957208660258485, 115940674999761065957468275101413, true⟩, ⟨17012292654473113188602090423265,
      17012292654473113188861705266193, true⟩, ⟨18044013278817269093378004664178, 18044013278817269093637619507106,
      true⟩],
    ![⟨133977352658624168316078316072501, 133977352658624168316337930915429, true⟩, ⟨20030827436238030784488076939615,
      20030827436238030784747691782543, true⟩, ⟨21312970221298974620844602708228, 21312970221298974621104217551156,
      true⟩]]
  | _ => ![![⟨239019491213095911081230263649298, 239019491213095911083826412078566, true⟩,
      ⟨34853840786284815227441668591108, 34853840786284815230037817020376, true⟩, ⟨36946476899056030096443347539654,
      36946476899056030099039495968922, true⟩],
    ![⟨78525367625133175810587365807964, 78525367625133175813183514237233, true⟩, ⟨11500427818685400868269866530606,
      11500427818685400870866014959874, true⟩, ⟨12195768533124920948940420079327, 12195768533124920951536568508596,
      true⟩],
    ![⟨94758218481760179598662195418045, 94758218481760179601258343847313, true⟩, ⟨14079037977367645333278686538133,
      14079037977367645335874834967402, true⟩, ⟨14966385255279962358914187458764, 14966385255279962361510335888032,
      true⟩]]

/-- Rational approximation, in units of `10⁻³⁰`, of the stationary covariance in economy 1. -/
def hatN1 : Fin 3 → Fin 3 → ℤ :=
  ![![1234004364186632359361488651430, 77811780364310674603068768532, 243795214034352384105954696116],
    ![77811780364310674603068768532, 5888610816256409482010225987, 19031263876175215245012228273],
    ![243795214034352384105954696116, 19031263876175215245012228273, 61896353792339277652955851095]]

def Iv.lagTab1 : ℕ → Fin 3 → Fin 3 → Iv
  | 0 => ![![⟨1601829245896129638201999684558809, 1601829245896129638202002280707239, true⟩,
      ⟨101005465685653075260337322378931, 101005465685653075260339918527361, true⟩,
      ⟨316464280989098451056807494417709, 316464280989098451056810090566139, true⟩],
    ![⟨101005465685653075260337322378931, 101005465685653075260339918527361, true⟩, ⟨7643853860595590508498839341123,
      7643853860595590508501435489553, true⟩, ⟨24703992909552979225244598111870, 24703992909552979225247194260300,
      true⟩],
    ![⟨316464280989098451056807494417709, 316464280989098451056810090566139, true⟩, ⟨24703992909552979225244598111870,
      24703992909552979225247194260300, true⟩, ⟨80346060837680873985217124168302, 80346060837680873985219720316732,
      true⟩]]
  | 1 => ![![⟨689283647106214654619161020520295, 689283647106214654619186982004589, true⟩,
      ⟨46475563090770207444961622194509, 46475563090770207444987583678802, true⟩, ⟨147464311170346461922261816219732,
      147464311170346461922287777704025, true⟩],
    ![⟨79916641913854616598098098524891, 79916641913854616598124060009185, true⟩, ⟨5763512391806526101060811241588,
      5763512391806526101086772725882, true⟩, ⟨18490012367816163747461412389685, 18490012367816163747487373873979,
      true⟩],
    ![⟨266899092243633064572214328901380, 266899092243633064572240290385674, true⟩, ⟨19735064133551237049776922727829,
      19735064133551237049802884212123, true⟩, ⟨63631778108353754180691090294102, 63631778108353754180717051778396,
      true⟩]]
  | 2 => ![![⟨380192961210608236970791587412551, 380192961210608236971051202255479, true⟩,
      ⟨26691957189909943808794421186388, 26691957189909943809054036029316, true⟩, ⟨85300188589188897540641863751140,
      85300188589188897540901478594068, true⟩],
    ![⟨54972136921764989317566247990404, 54972136921764989317825862833332, true⟩, ⟨3928178435808433935799610401609,
      3928178435808433936059225244537, true⟩, ⟨12585514994976718563272253046491, 12585514994976718563531867889419,
      true⟩],
    ![⟨194926808507468318907825845119461, 194926808507468318908085459962388, true⟩, ⟨14200243380821297380266943662535,
      14200243380821297380526558505462, true⟩, ⟨45671446977694440957683046623155, 45671446977694440957942661466083,
      true⟩]]
  | _ => ![![⟨239007361077799125202804198211967, 239007361077799125205400346641235, true⟩,
      ⟨17071798065287848799542278821257, 17071798065287848802138427250526, true⟩, ⟨54718537563092249021540884393434,
      54718537563092249024137032822703, true⟩],
    ![⟨36687829668684201451870264342036, 36687829668684201454466412771305, true⟩, ⟨2621270199378187709912181457543,
      2621270199378187712508329886812, true⟩, ⟨8399408625894135803374800926349, 8399408625894135805970949355617, true⟩],
    ![⟨136563288557195166881761020462167, 136563288557195166884357168891435, true⟩, ⟨9897562123217514298699633467482,
      9897562123217514301295781896751, true⟩, ⟨31804694906272631846997744166296, 31804694906272631849593892595564,
      true⟩]]

def hatN (e : Fin 2) : Fin 3 → Fin 3 → ℤ := if e = 0 then hatN0 else hatN1

def Iv.lagTab (e : Fin 2) : ℕ → Fin 3 → Fin 3 → Iv := if e = 0 then Iv.lagTab0 else Iv.lagTab1

/-- The approximation as a real matrix. -/
noncomputable def hatP (e : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (hatN e i j : ℝ) / (10 ^ 30 : ℕ)

def Iv.hatI (e : Fin 2) : Fin 3 → Fin 3 → Iv := fun i j => frac (hatN e i j) (10 ^ 30)

theorem hatP_enc (e : Fin 2) (i j : Fin 3) : In (hatP e i j) (Iv.hatI e i j) := In.frac _ _

/-- Residual of the approximation. -/
def Iv.resid (e : Fin 2) (i j : Fin 3) : Iv :=
  sub (add (mul3 (mul3 (FI e) (hatI e)) (fun i j => FI e j i) i j) (mul (GI e i) (GI e j))) (hatI e i j)

theorem statCov_near (e : Fin 2) (i j : Fin 3) : |statCov e i j - hatP e i j| ≤ 1 / (10 ^ 25 : ℕ) := by
  obtain ⟨v, hvI, hv, hF, hc⟩ := eco_contract e
  set E := ecoF e * hatP e * (ecoF e)ᵀ + vecMulVec (ecoG e) (ecoG e) - hatP e with hE
  have hD : statCov e - hatP e = ecoF e * (statCov e - hatP e) * (ecoF e)ᵀ + E := by
    rw [hE, Matrix.mul_sub, Matrix.sub_mul]
    conv_lhs => rw [statCov_eq e]
    abel
  have hEI : ∀ i j, In (E i j) (Iv.resid e i j) := fun i j =>
    ((In.mul3 (In.mul3 (ecoF_enc e) (hatP_enc e)) (fun i j => ecoF_enc e j i) i j).add
      ((ecoG_enc e i).mul (ecoG_enc e j))).sub (hatP_enc e i j)
  have k := lyapunov_error (D := statCov e - hatP e) (E := E) (δ := 1 / (10 ^ 27 : ℕ)) hF hv (by norm_num) (by norm_num)
    hc hD (fun i j => In.le (hEI i j).abs ((In.fracInv (10 ^ 27)).mul ((hvI i).mul (hvI j))) (by
      clear * -
      revert e i j
      decide +kernel)) i j
  refine k.trans ?_
  have hv1 : ∀ i, v i ≤ 1 := fun i => In.le (hvI i) In.one (by
    clear * -
    revert e i
    decide +kernel)
  have : v i * v j ≤ 1 := by nlinarith [hv i, hv j, hv1 i, hv1 j]
  calc _ ≤ 1 / (10 ^ 27 : ℕ) / (1 - (0.765 : ℝ) ^ 2) * 1 := mul_le_mul_of_nonneg_left this (by norm_num)
    _ ≤ _ := by norm_num

/-- Enclosures of the covariances of states at distance `h ≤ 3`. -/
theorem lag_enc (e : Fin 2) : ∀ h ≤ 3, ∀ i j, In ((ecoF e ^ h * statCov e) i j) (Iv.lagTab e h i j) := by
  intro h hh
  have step : ∀ h, h < 3 → (∀ i j, In ((ecoF e ^ h * statCov e) i j) (Iv.lagTab e h i j)) →
      ∀ i j, In ((ecoF e ^ (h + 1) * statCov e) i j) (Iv.lagTab e (h + 1) i j) := by
    intro h hh ih i j
    rw [pow_succ', Matrix.mul_assoc]
    refine (In.mul3 (ecoF_enc e) ih i j).mono ?_
    clear * - hh
    revert e h i j
    decide +kernel
  have base : ∀ i j, In ((ecoF e ^ 0 * statCov e) i j) (Iv.lagTab e 0 i j) := by
    intro i j
    rw [pow_zero, Matrix.one_mul]
    refine ((hatP_enc e i j).widen (In.fracInv (10 ^ 25)) (statCov_near e i j)).mono ?_
    clear * -
    revert e i j
    decide +kernel
  interval_cases h
  · exact base
  · exact step 0 (by norm_num) base
  · exact step 1 (by norm_num) (step 0 (by norm_num) base)
  · exact step 2 (by norm_num) (step 1 (by norm_num) (step 0 (by norm_num) base))

/-! ## Covariances of lists of prices and reports -/

/-- `E[s_p s_q]` for two components `p = (date, component)`, `q` of the stationary state. -/
noncomputable def lagCov (e : Fin 2) (p q : ℕ × Fin 3) : ℝ :=
  if q.1 ≤ p.1 then (ecoF e ^ (p.1 - q.1) * statCov e) p.2 q.2 else (ecoF e ^ (q.1 - p.1) * statCov e) q.2 p.2

/-- Covariance of the variables listed in `it`: component 0 is a price, components 1 and 2 are orders of classes 1 and 2
reported with independent noise of standard deviation `τ`. -/
noncomputable def histCov {n : ℕ} (it : Fin n → ℕ × Fin 3) (e : Fin 2) (τ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => lagCov e (it i) (it j) + if i = j ∧ (it i).2 ≠ 0 then τ ^ 2 else 0

theorem lagCov_symm (e : Fin 2) (p q : ℕ × Fin 3) : lagCov e p q = lagCov e q p := by
  unfold lagCov
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · rw [ite_eq_right (not_le.2 h), ite_eq_left h.le]
  · rw [ite_eq_left h.ge, ite_eq_left h.le, h, Nat.sub_self, pow_zero, Matrix.one_mul]
    conv_lhs => rw [← statCov_symm e]
    rfl
  · rw [ite_eq_left h.le, ite_eq_right (not_le.2 h)]

theorem histCov_symm {n : ℕ} (it : Fin n → ℕ × Fin 3) (e : Fin 2) (τ : ℝ) : (histCov it e τ)ᵀ = histCov it e τ := by
  ext i j
  simp only [histCov, Matrix.transpose_apply, Matrix.of_apply]
  rw [lagCov_symm]
  congr 1
  by_cases h : i = j
  · subst h; rfl
  · rw [ite_eq_right (fun k => h k.1.symm), ite_eq_right (fun k => h k.1)]

def Iv.histI {n : ℕ} (it : Fin n → ℕ × Fin 3) (e : Fin 2) (T : Iv) : Fin n → Fin n → Iv := fun i j =>
  add (if (it j).1 ≤ (it i).1 then lagTab e ((it i).1 - (it j).1) (it i).2 (it j).2
    else lagTab e ((it j).1 - (it i).1) (it j).2 (it i).2) (if i = j ∧ (it i).2 ≠ 0 then pow T 2 else frac 0 1)

theorem histCov_enc {n : ℕ} {it : Fin n → ℕ × Fin 3} (hit : ∀ i, (it i).1 ≤ 3) (e : Fin 2) {τ : ℝ} {T : Iv}
    (hτ : In τ T)
    (i j : Fin n) : In (histCov it e τ i j) (Iv.histI it e T i j) := by
  refine In.add ?_ ?_
  · unfold lagCov
    split_ifs
    · exact lag_enc e _ ((Nat.sub_le _ _).trans (hit i)) _ _
    · exact lag_enc e _ ((Nat.sub_le _ _).trans (hit j)) _ _
  · split_ifs
    · exact hτ.pow 2
    · exact In.zero

/-- **The exhibit's covariances.** On a stationary path (`s_{t+1} = F s_t + ε_{t+1} G`, square-integrable states, news
with
unit second moment and uncorrelated with the current and earlier states, second moments that do not depend on the date),
with reporting errors of second moment `τ²` that are uncorrelated with the states and with each other, the second
moments
of the listed variables are `histCov`. -/
theorem hist_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} (it : Fin n → ℕ × Fin 3) (e : Fin 2)
    {τ : ℝ} {s : ℕ → Fin 3 → Ω → ℝ} {ε : ℕ → Ω → ℝ} {η : Fin n → Ω → ℝ} (hs : ∀ t i, MemLp (s t i) 2 μ)
    (hε : ∀ t, MemLp (ε t) 2 μ) (hstep : ∀ t i ω, s (t + 1) i ω = ∑ k, ecoF e i k * s t k ω + ε (t + 1) ω * ecoG e i)
    (hunit : ∀ t, ∫ ω, ε t ω * ε t ω ∂μ = 1) (horth : ∀ t k, k ≤ t → ∀ j, ∫ ω, ε (t + 1) ω * s k j ω ∂μ = 0)
    (hstat : ∀ t, moments μ (s t) (s t) = moments μ (s 0) (s 0)) (hη : ∀ i, MemLp (η i) 2 μ)
    (hηη : ∀ i j, ∫ ω, η i ω * η j ω ∂μ = if i = j ∧ (it i).2 ≠ 0 then τ ^ 2 else 0)
    (hηs : ∀ i t k, ∫ ω, η i ω * s t k ω ∂μ = 0) (t i j) :
    ∫ ω, (s (t + (it i).1) (it i).2 ω + η i ω) * (s (t + (it j).1) (it j).2 ω + η j ω) ∂μ = histCov it e τ i j := by
  obtain ⟨hP, lag⟩ := stationary_covariance hs hε hstep hunit horth hstat
  have hP' := statCov_of_eq e hP
  rw [hP'] at lag
  have hl : ∀ p q : ℕ × Fin 3, ∫ ω, s (t + p.1) p.2 ω * s (t + q.1) q.2 ω ∂μ = lagCov e p q := by
    intro p q
    unfold lagCov
    split_ifs with h
    · have k := congrFun (congrFun (lag (t + q.1) (p.1 - q.1)) p.2) q.2
      rw [show t + q.1 + (p.1 - q.1) = t + p.1 by omega] at k
      exact k
    · have k := congrFun (congrFun (lag (t + p.1) (q.1 - p.1)) q.2) p.2
      rw [show t + p.1 + (q.1 - p.1) = t + q.1 by omega] at k
      rw [← k]
      exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  have i1 : Integrable (fun ω => s (t + (it i).1) (it i).2 ω * s (t + (it j).1) (it j).2 ω) μ :=
    (hs _ _).integrable_mul (hs _ _)
  have i2 : Integrable (fun ω => s (t + (it i).1) (it i).2 ω * η j ω) μ := (hs _ _).integrable_mul (hη j)
  have i3 : Integrable (fun ω => η i ω * s (t + (it j).1) (it j).2 ω) μ := (hη i).integrable_mul (hs _ _)
  have i4 : Integrable (fun ω => η i ω * η j ω) μ := (hη i).integrable_mul (hη j)
  have i12 : Integrable (fun ω => s (t + (it i).1) (it i).2 ω * s (t + (it j).1) (it j).2 ω +
      s (t + (it i).1) (it i).2 ω * η j ω) μ := i1.add i2
  have i34 : Integrable (fun ω => η i ω * s (t + (it j).1) (it j).2 ω + η i ω * η j ω) μ := i3.add i4
  have e1 : ∀ ω, (s (t + (it i).1) (it i).2 ω + η i ω) * (s (t + (it j).1) (it j).2 ω + η j ω) =
      (s (t + (it i).1) (it i).2 ω * s (t + (it j).1) (it j).2 ω + s (t + (it i).1) (it i).2 ω * η j ω) +
        (η i ω * s (t + (it j).1) (it j).2 ω + η i ω * η j ω) := fun ω => by ring
  simp_rw [e1]
  have z : ∫ ω, s (t + (it i).1) (it i).2 ω * η j ω ∂μ = 0 := by
    rw [← hηs j (t + (it i).1) (it i).2]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  rw [integral_add i12 i34, integral_add i1 i2, integral_add i3 i4, hl, z, hηs, hηη, add_zero, zero_add]
  rfl

/-! ## Affinity certificates -/

namespace Iv

def avg {n : ℕ} (A B : Fin n → Fin n → Iv) : Fin n → Fin n → Iv := fun i j =>
  mul (div (frac 1 1) (frac 2 1)) (add (A i j) (B i j))

def aff {n : ℕ} (A B : Fin n → Fin n → Iv) : Iv :=
  div (sqrt (sqrt (mul (det n A) (det n B)))) (sqrt (det n (avg A B)))

def affOk {n : ℕ} (A B : Fin n → Fin n → Iv) : Bool := pivots n A && pivots n B && pivots n (avg A B)

end Iv

theorem aff_cert {n : ℕ} {C0 C1 : Matrix (Fin n) (Fin n) ℝ} {A B : Fin n → Fin n → Iv} (s0 : C0ᵀ = C0) (s1 : C1ᵀ = C1)
    (h0 : ∀ i j, In (C0 i j) (A i j)) (h1 : ∀ i j, In (C1 i j) (B i j)) (h : Iv.affOk A B = true) :
    C0.PosDef ∧ C1.PosDef ∧
      In (∫ x, √(gaussDens 0 C0 x * gaussDens 0 C1 x)) (Iv.aff A B) := by
  simp only [Iv.affOk, Bool.and_eq_true] at h
  obtain ⟨a1, a2⟩ := posDef_cert n s0 h0 h.1.1
  obtain ⟨b1, b2⟩ := posDef_cert n s1 h1 h.1.2
  have hM : ∀ i j, In (((1 / 2 : ℝ) • (C0 + C1)) i j) (Iv.avg A B i j) := fun i j =>
    (In.one.div (In.ofNat 2)).mul ((h0 i j).add (h1 i j))
  obtain ⟨-, c2⟩ := posDef_cert n (M := (1 / 2 : ℝ) • (C0 + C1))
    (by rw [Matrix.transpose_smul, Matrix.transpose_add, s0, s1]) hM h.2
  have p0 := posDef_of_quad s0 a1
  have p1 := posDef_of_quad s1 b1
  refine ⟨p0, p1, ?_⟩
  rw [gaussian_affinity 0 p0 p1]
  exact (a2.mul b2).sqrt.sqrt.div c2.sqrt

/-- The four prices `x_{T-4}, …, x_{T-1}` followed by the listed reports. -/
def six : Fin 6 → ℕ × Fin 3 := ![(0, 0), (1, 0), (2, 0), (3, 0), (2, 1), (3, 1)]

end Paper1Revision95F
