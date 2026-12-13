import PublicationRevision95f12

/-!
# Paper 1, Revision 95f19: the last column of the stakes table (Main Table tab:stakes)

Along the prices of economy 0 let `u` be its flows and `y` the filters with the weights and memories of economy 1. The
one-step predictors of the two economies differ by `κ (u₁ + u₂ - y₁ - y₂)`. With unit news variance the divergence per
observation is half the mean square of this difference (the step used in the proof of Main Theorem n:cost), so that the
printed
scale `1/(2I)` is the inverse of the mean square. This file encloses that inverse for the five rows; the identity of
`I` with
half the mean square is not proved here.
-/

namespace Paper1Revision95F

open Set Matrix Paper1Revision87

/-- Transition of `(x_t, u_{1,t+1}, u_{2,t+1}, y_{1,t+1}, y_{2,t+1})` at impact `κ`. -/
def prF (κ w1 w2 r1 r2 v1 v2 q1 q2 a : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![a, κ, κ, 0, 0;
    w1 * a, r1 + w1 * κ, w1 * κ, 0, 0;
    w2 * a, w2 * κ, r2 + w2 * κ, 0, 0;
    v1 * a, v1 * κ, v1 * κ, q1, 0;
    v2 * a, v2 * κ, v2 * κ, 0, q2]

def prG (w1 w2 v1 v2 : ℝ) : Fin 5 → ℝ := ![1, w1, w2, v1, v2]

/-- Coefficients of the difference of the two predictors. -/
def prc (κ : ℝ) : Fin 5 → ℝ := ![0, κ, κ, -κ, -κ]

namespace Iv

def prF (k w1 w2 r1 r2 v1 v2 q1 q2 a : Iv) : Fin 5 → Fin 5 → Iv :=
  let z := frac 0 1
  ![![a, k, k, z, z], ![mul w1 a, add r1 (mul w1 k), mul w1 k, z, z], ![mul w2 a, mul w2 k, add r2 (mul w2 k), z, z],
    ![mul v1 a, mul v1 k, mul v1 k, q1, z], ![mul v2 a, mul v2 k, mul v2 k, z, q2]]

def prG (w1 w2 v1 v2 : Iv) : Fin 5 → Iv := ![frac 1 1, w1, w2, v1, v2]

def prc (k : Iv) : Fin 5 → Iv := ![frac 0 1, k, k, neg k, neg k]

def gapI (L : Lyap 5) (k : Iv) : Iv := sumI 5 fun i => mul (prc k i) (sumI 5 fun j => mul (L.sol i j) (prc k j))

end Iv

/-- The inverse mean square of the difference of the predictors is `p` within `e`: the covariance equation of the joint
state has
one solution `M`, and `1 / (cᵀ M c)` is within `e` of `p`. -/
def ScaleIs (κ w1 w2 r1 r2 v1 v2 q1 q2 p e : ℝ) : Prop :=
  (∃! M : Matrix (Fin 5) (Fin 5) ℝ, M = prF κ w1 w2 r1 r2 v1 v2 q1 q2 0.3 * M * (prF κ w1 w2 r1 r2 v1 v2 q1 q2 0.3)ᵀ +
    vecMulVec (prG w1 w2 v1 v2) (prG w1 w2 v1 v2)) ∧
  ∀ M : Matrix (Fin 5) (Fin 5) ℝ, M = prF κ w1 w2 r1 r2 v1 v2 q1 q2 0.3 * M * (prF κ w1 w2 r1 r2 v1 v2 q1 q2 0.3)ᵀ +
    vecMulVec (prG w1 w2 v1 v2) (prG w1 w2 v1 v2) → |1 / (prc κ ⬝ᵥ M *ᵥ prc κ) - p| ≤ e

theorem scaleIs_cert {κ w1 w2 r1 r2 v1 v2 q1 q2 p e : ℝ} {K W1 W2 R1 R2 V1 V2 Q1 Q2 P' E : Iv} (hκ : In κ K)
    (h1 : In w1 W1) (h2 : In w2 W2) (h3 : In r1 R1) (h4 : In r2 R2) (h5 : In v1 V1) (h6 : In v2 V2) (h7 : In q1 Q1)
    (h8 : In q2 Q2) (hp : In p P') (he : In e E) (L : Iv.Lyap 5)
    (h : L.ok (Iv.prF K W1 W2 R1 R2 V1 V2 Q1 Q2 (Iv.frac (3 : ℕ) (10 ^ 1))) (Iv.prG W1 W2 V1 V2) = true)
    (hc : (Iv.abs (Iv.sub (Iv.div (Iv.frac 1 1) (Iv.gapI L K)) P')).below E = true) :
    ScaleIs κ w1 w2 r1 r2 v1 v2 q1 q2 p e := by
  have a := In.sci 3 1
  have hF : ∀ i j, In (prF κ w1 w2 r1 r2 v1 v2 q1 q2 0.3 i j)
      (Iv.prF K W1 W2 R1 R2 V1 V2 Q1 Q2 (Iv.frac (3 : ℕ) (10 ^ 1)) i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    exacts [a, hκ, hκ, In.zero, In.zero, h1.mul a, h3.add (h1.mul hκ), h1.mul hκ, In.zero, In.zero,
      h2.mul a, h2.mul hκ, h4.add (h2.mul hκ), In.zero, In.zero, h5.mul a, h5.mul hκ, h5.mul hκ, h7, In.zero,
      h6.mul a, h6.mul hκ, h6.mul hκ, In.zero, h8]
  have hG : ∀ i, In (prG w1 w2 v1 v2 i) (Iv.prG W1 W2 V1 V2 i) := by
    intro i
    fin_cases i
    exacts [In.one, h1, h2, h5, h6]
  have hk : ∀ i, In (prc κ i) (Iv.prc K i) := by
    intro i
    fin_cases i
    exacts [In.zero, hκ, hκ, hκ.neg, hκ.neg]
  obtain ⟨k1, k2⟩ := lyap_cert hF hG L h
  refine ⟨k1, fun M hM => ?_⟩
  have g : In (prc κ ⬝ᵥ M *ᵥ prc κ) (Iv.gapI L K) :=
    In.sumI 5 fun i => (hk i).mul (In.sumI 5 fun j => (k2 M hM i j).mul (hk j))
  exact ((In.one.div g).sub hp).abs.le he hc

def lyp50 : Iv.Lyap 5 := ⟨![![1233329628941154200160415632444, 157585808395376641997800083557,
    163728261019392537853250278932, 77760362329157756385738329995, 243615802990763408365143993842],
    ![157585808395376641997800083557, 24656841408372799611695967722, 26368182888433353141177642519,
      12042071489552666222084043978, 38991938356685591073499863823],
    ![163728261019392537853250278932, 26368182888433353141177642519, 28338719854909501984888582033,
      12855773847613881856076423644, 41860429148972183100302474062],
    ![77760362329157756385738329995, 12042071489552666222084043978, 12855773847613881856076423644,
      5884700233724100244837405272, 19017575404150581868943547015],
    ![243615802990763408365143993842, 38991938356685591073499863823, 41860429148972183100302474062,
      19017575404150581868943547015, 61848653168174050775669726254]],
    10 ^ 30, ![1000000000, 189083272, 212254520, 90928094, 310409699], 10 ^ 9, 764435, 10 ^ 6, 1, 10 ^ 24⟩

def lyp80 : Iv.Lyap 5 := ⟨![![2067473035637775250774286906297, 320984010037145971096335599752,
    346733648207869707579082827856, 156342212518878388962785517845, 511458143354032921030782936993],
    ![320984010037145971096335599752, 55938508567830417496538367468, 61394497848777556528034149209,
      27090750133825824234366557788, 90254516869233894011020879263],
    ![346733648207869707579082827856, 61394497848777556528034149209, 67571923510503245675133590502,
      29704351479796717393613880982, 99274823610510337300798712178],
    ![156342212518878388962785517845, 27090750133825824234366557788, 29704351479796717393613880982,
      13124320550861043616614638142, 43676815219414518760181606527],
    ![511458143354032921030782936993, 90254516869233894011020879263, 99274823610510337300798712178,
      43676815219414518760181606527, 145871513449698895792567274746]],
    10 ^ 30, ![1000000000, 189083272, 212254520, 90928094, 310409699], 10 ^ 9, 905775, 10 ^ 6, 1, 10 ^ 24⟩

def lyp90 : Iv.Lyap 5 := ⟨![![3516875519225885889476782543467, 596801416243276650935705587858,
    656137345065869294911090992807, 288987672810206035291723786174, 964043982834961985914969653371],
    ![596801416243276650935705587858, 108210577641647990612936809702, 120033457409974342761258822595,
      52230361302941696121757562175, 176027506355047069779257523594],
    ![656137345065869294911090992807, 120033457409974342761258822595, 133359470704923718938110978022,
      57905356835150534994685169471, 195501980345045102364732130248],
    ![288987672810206035291723786174, 52230361302941696121757562175, 57905356835150534994685169471,
      25214975732670489038860368626, 84927546974355490914717527598],
    ![964043982834961985914969653371, 176027506355047069779257523594, 195501980345045102364732130248,
      84927546974355490914717527598, 286623386049409837858686664492]],
    10 ^ 30, ![1000000000, 189083272, 212254520, 90928094, 310409699], 10 ^ 9, 952888, 10 ^ 6, 1, 10 ^ 24⟩

def lyp95 : Iv.Lyap 5 := ⟨![![6435601168014796291910281912476, 1149542636269612599545886503968,
    1276490959020637143043151828655, 554800039568902869291908618117, 1871332428407007510221247867833],
    ![1149542636269612599545886503968, 212783088201770782843744263225, 237399353405829537855450851237,
      102519548653370993817461577781, 347677637760242927065876224345],
    ![1276490959020637143043151828655, 237399353405829537855450851237, 265087331109297093222706722267,
      114346537079884179645999830064, 388155516569866878540665532012],
    ![554800039568902869291908618117, 102519548653370993817461577781, 114346537079884179645999830064,
      49399211476954815599257227145, 167474125990491590967420329328],
    ![1871332428407007510221247867833, 347677637760242927065876224345, 388155516569866878540665532012,
      167474125990491590967420329328, 568381900461286136714167005460]],
    10 ^ 30, ![1000000000, 189083272, 212254520, 90928094, 310409699], 10 ^ 9, 976445, 10 ^ 6, 1, 10 ^ 24⟩

def lyp99 : Iv.Lyap 5 := ⟨![![29831144377912598600638055684022, 5573926542905361610306731154623,
    6242954628569880719433084590975, 2682442914946331472314718339553, 9134542407266006095327013067191],
    ![5573926542905361610306731154623, 1049406164481830212850539273946, 1176528310812517088081155628483,
      504843693780310206782862128787, 1721106326905175933464538225206],
    ![6242954628569880719433084590975, 1176528310812517088081155628483, 1319284463550540516917572889399,
      565964471508593507095345099169, 1929864514342207130429069676739],
    ![2682442914946331472314718339553, 504843693780310206782862128787, 565964471508593507095345099169,
      242873129011825628592109352941, 827942680522723785512614429001],
    ![9134542407266006095327013067191, 1721106326905175933464538225206, 1929864514342207130429069676739,
      827942680522723785512614429001, 2823052283883725842757335518507]],
    10 ^ 30, ![1000000000, 189083272, 212254520, 90928094, 310409699], 10 ^ 9, 995290, 10 ^ 6, 1, 10 ^ 24⟩

/-- The scale of a row: economy 0 against economy 1 with its weights scaled to the same budget. -/
def ScaleRow (S p e : ℝ) : Prop :=
  ScaleIs (stK S) 0.1 0.1 m01 m02 (scale1 * 0.05) (scale1 * 0.15) m11 m12 p e

/-- **Last column of Table tab:stakes**: `7.2 × 10⁸`, `8.0 × 10⁷`, `4.9 × 10⁷`, `3.8 × 10⁷`, `3.2 × 10⁷`, for `1/(2I)`
read as the
inverse mean square of the difference of the two predictors. -/
theorem stakes_scale : ScaleRow 0.50 720000000 5000000 ∧ ScaleRow 0.80 80000000 500000 ∧ ScaleRow 0.90 49000000 500000 ∧
    ScaleRow 0.95 38000000 500000 ∧ ScaleRow 0.99 32000000 500000 := by
  have w := In.sci 1 1
  have v1 := scale1_enc.mul (In.sci 5 2)
  have v2 := scale1_enc.mul (In.sci 15 2)
  exact ⟨scaleIs_cert (stK_enc (In.sci 50 2)) w w m01_enc m02_enc v1 v2 m11_enc m12_enc (In.ofNat 720000000)
      (In.ofNat 5000000)
      lyp50 (by decide +kernel) (by decide +kernel),
    scaleIs_cert (stK_enc (In.sci 80 2)) w w m01_enc m02_enc v1 v2 m11_enc m12_enc (In.ofNat 80000000) (In.ofNat 500000)
      lyp80 (by decide +kernel) (by decide +kernel),
    scaleIs_cert (stK_enc (In.sci 90 2)) w w m01_enc m02_enc v1 v2 m11_enc m12_enc (In.ofNat 49000000) (In.ofNat 500000)
      lyp90 (by decide +kernel) (by decide +kernel),
    scaleIs_cert (stK_enc (In.sci 95 2)) w w m01_enc m02_enc v1 v2 m11_enc m12_enc (In.ofNat 38000000) (In.ofNat 500000)
      lyp95 (by decide +kernel) (by decide +kernel),
    scaleIs_cert (stK_enc (In.sci 99 2)) w w m01_enc m02_enc v1 v2 m11_enc m12_enc (In.ofNat 32000000) (In.ofNat 500000)
      lyp99 (by decide +kernel) (by decide +kernel)⟩

end Paper1Revision95F
