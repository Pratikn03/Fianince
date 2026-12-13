import PublicationRevision95f9
import PublicationRevision95f11

/-!
# Paper 1, Revision 95f12: the stakes table (Main Table tab:stakes) without its last column

The two-class pair with `κ` scaled to the budget `S` and the second economy's weights scaled so that both budgets agree.
Budgets after the halt, ceilings, the cut `θ = 0.34885`, and the stationary variances of the pricing error with unit
news
variance, as the `(0, 0)` entry of the only solution of `M = F M Fᵀ + G Gᵀ` (`Paper1Revision87.stationary_covariance`).
-/

namespace Paper1Revision95F

open Set Matrix Paper1Revision87

/-! ## The economies -/

/-- Memories of the pair. -/
noncomputable def m01 : ℝ := 0.5 - 0.05 / √3
noncomputable def m02 : ℝ := 0.5 + 0.05 / √3
noncomputable def m11 : ℝ := 0.5 - 0.05
noncomputable def m12 : ℝ := 0.5 + 0.05 / 3

/-- Activity `∑ w_i / (1 - r_i)` in economy 0, and in economy 1 before its weights are scaled. -/
noncomputable def act0 : ℝ := 0.1 / (1 - m01) + 0.1 / (1 - m02)
noncomputable def act1 : ℝ := 0.05 / (1 - m11) + 0.15 / (1 - m12)

/-- Impact for which the budget is `S`, scale of the second economy's weights, and the cut. -/
noncomputable def stK (S : ℝ) : ℝ := (S - 0.3) / act0
noncomputable def scale1 : ℝ := act0 / act1
noncomputable def postHalt0 (S : ℝ) : ℝ := 0.3 + stK S * (0.1 / (1 - m01))
noncomputable def postHalt1 (S : ℝ) : ℝ := 0.3 + stK S * (scale1 * 0.05 / (1 - m11))
noncomputable def stCeil (S : ℝ) : ℝ := (postHalt0 S + postHalt1 S) / 2
noncomputable def stCut : ℝ := (0.1 / (1 - m01) + scale1 * 0.05 / (1 - m11)) / (2 * act0)

namespace Iv

def m01 : Iv := sub (frac (5 : ℕ) (10 ^ 1)) (div (frac (5 : ℕ) (10 ^ 2)) (sqrt (frac (3 : ℕ) 1)))
def m02 : Iv := add (frac (5 : ℕ) (10 ^ 1)) (div (frac (5 : ℕ) (10 ^ 2)) (sqrt (frac (3 : ℕ) 1)))
def m11 : Iv := sub (frac (5 : ℕ) (10 ^ 1)) (frac (5 : ℕ) (10 ^ 2))
def m12 : Iv := add (frac (5 : ℕ) (10 ^ 1)) (div (frac (5 : ℕ) (10 ^ 2)) (frac (3 : ℕ) 1))
def act0 : Iv := add (div (frac (1 : ℕ) (10 ^ 1)) (sub (frac 1 1) m01)) (div (frac (1 : ℕ) (10 ^ 1)) (sub
    (frac 1 1) m02))
def act1 : Iv := add (div (frac (5 : ℕ) (10 ^ 2)) (sub (frac 1 1) m11)) (div (frac (15 : ℕ) (10 ^ 2)) (sub
    (frac 1 1) m12))
def stK (S : Iv) : Iv := div (sub S (frac (3 : ℕ) (10 ^ 1))) act0
def scale1 : Iv := div act0 act1
def stCut : Iv := div (add (div (frac (1 : ℕ) (10 ^ 1)) (sub (frac 1 1) m01))
  (div (mul scale1 (frac (5 : ℕ) (10 ^ 2))) (sub (frac 1 1) m11))) (mul (frac (2 : ℕ) 1) act0)

/-- `transition 0.3 κ w₁ w₂ r₁ r₂` and `loading w₁ w₂`. -/
def trans (K W1 W2 R1 R2 : Iv) : Fin 3 → Fin 3 → Iv := ![![frac (3 : ℕ) (10 ^ 1), K, K],
  ![mul W1 (frac (3 : ℕ) (10 ^ 1)), add R1 (mul W1 K), mul W1 K],
  ![mul W2 (frac (3 : ℕ) (10 ^ 1)), mul W2 K, add R2 (mul W2 K)]]
def load (W1 W2 : Iv) : Fin 3 → Iv := ![frac 1 1, W1, W2]

end Iv

theorem m01_enc : In m01 Iv.m01 := (In.sci 5 1).sub ((In.sci 5 2).div (In.ofNat 3).sqrt)
theorem m02_enc : In m02 Iv.m02 := (In.sci 5 1).add ((In.sci 5 2).div (In.ofNat 3).sqrt)
theorem m11_enc : In m11 Iv.m11 := (In.sci 5 1).sub (In.sci 5 2)
theorem m12_enc : In m12 Iv.m12 := (In.sci 5 1).add ((In.sci 5 2).div (In.ofNat 3))
theorem act0_enc : In act0 Iv.act0 :=
  ((In.sci 1 1).div (In.one.sub m01_enc)).add ((In.sci 1 1).div (In.one.sub m02_enc))
theorem act1_enc : In act1 Iv.act1 :=
  ((In.sci 5 2).div (In.one.sub m11_enc)).add ((In.sci 15 2).div (In.one.sub m12_enc))
theorem stK_enc {S : ℝ} {S' : Iv} (h : In S S') : In (stK S) (Iv.stK S') := (h.sub (In.sci 3 1)).div act0_enc
theorem scale1_enc : In scale1 Iv.scale1 := act0_enc.div act1_enc
theorem stCut_enc : In stCut Iv.stCut :=
  (((In.sci 1 1).div (In.one.sub m01_enc)).add ((scale1_enc.mul (In.sci 5 2)).div (In.one.sub m11_enc))).div
    ((In.ofNat 2).mul act0_enc)

theorem act_pos : 0 < act0 ∧ 0 < act1 := ⟨In.zero.lt act0_enc (by decide +kernel),
    In.zero.lt act1_enc (by decide +kernel)⟩

/-! ## Budgets -/

/-- **Identities of the construction.** Both economies have budget `S`, the halted class has the larger activity, and
the
cut `θ` puts both budgets exactly at the ceiling halfway between the two post-halt budgets, for every `S`. -/
theorem stakes_identities (S : ℝ) : 0.3 + stK S * act0 = S ∧ 0.3 + stK S * (scale1 * act1) = S ∧
    0.1 / (1 - m01) < 0.1 / (1 - m02) ∧ scale1 * 0.05 / (1 - m11) < scale1 * 0.15 / (1 - m12) ∧
    0.3 + stCut * (S - 0.3) = stCeil S := by
  have h0 := act_pos.1.ne'
  have h1 := act_pos.2.ne'
  have e1 := m01_enc
  have e2 := m02_enc
  have e3 := m11_enc
  have e4 := m12_enc
  have e5 := scale1_enc
  have k : stK S * act0 = S - 0.3 := div_mul_cancel₀ _ h0
  refine ⟨by rw [k]; ring, ?_, by cert, by cert, ?_⟩
  · rw [scale1, div_mul_cancel₀ _ h1, k]
    ring
  · unfold stCeil postHalt0 postHalt1 stCut
    rw [← k]
    field_simp
    ring

/-- **Budget columns of Table tab:stakes**: feedback share, the two post-halt budgets and the ceiling, for the five
budgets. -/
theorem stakes_budgets :
    (|((0.50 : ℝ) - 0.3) / 0.50 - 0.40| ≤ 0.005 ∧ |postHalt0 0.50 - 0.394| ≤ 0.0005 ∧ |postHalt1 0.50 - 0.345| ≤
        0.0005 ∧
      |stCeil 0.50 - 0.370| ≤ 0.0005) ∧
    (|((0.80 : ℝ) - 0.3) / 0.80 - 0.63| ≤ 0.005 ∧ |postHalt0 0.80 - 0.536| ≤ 0.0005 ∧ |postHalt1 0.80 - 0.413| ≤
        0.0005 ∧
      |stCeil 0.80 - 0.474| ≤ 0.0005) ∧
    (|((0.90 : ℝ) - 0.3) / 0.90 - 0.67| ≤ 0.005 ∧ |postHalt0 0.90 - 0.583| ≤ 0.0005 ∧ |postHalt1 0.90 - 0.436| ≤
        0.0005 ∧
      |stCeil 0.90 - 0.509| ≤ 0.0005) ∧
    (|((0.95 : ℝ) - 0.3) / 0.95 - 0.68| ≤ 0.005 ∧ |postHalt0 0.95 - 0.606| ≤ 0.0005 ∧ |postHalt1 0.95 - 0.447| ≤
        0.0005 ∧
      |stCeil 0.95 - 0.527| ≤ 0.0005) ∧
    (|((0.99 : ℝ) - 0.3) / 0.99 - 0.70| ≤ 0.005 ∧ |postHalt0 0.99 - 0.625| ≤ 0.0005 ∧ |postHalt1 0.99 - 0.456| ≤
        0.0005 ∧
      |stCeil 0.99 - 0.541| ≤ 0.0005) := by
  have e1 := m01_enc
  have e3 := m11_enc
  have e5 := scale1_enc
  have k0 := stK_enc (S := 0.50) (In.sci 50 2)
  have k1 := stK_enc (S := 0.80) (In.sci 80 2)
  have k2 := stK_enc (S := 0.90) (In.sci 90 2)
  have k3 := stK_enc (S := 0.95) (In.sci 95 2)
  have k4 := stK_enc (S := 0.99) (In.sci 99 2)
  unfold stCeil postHalt0 postHalt1
  refine ⟨⟨?_, by cert, by cert, by cert⟩, ⟨?_, by cert, by cert, by cert⟩, ⟨?_, by cert, by cert, by cert⟩,
    ⟨?_, by cert, by cert, by cert⟩, ⟨?_, by cert, by cert, by cert⟩⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- The cut `θ = 0.34885` (printed also as `0.349`), the activity shares `53%` and `77%` that the halt removes, and the
misses `0.024` at `S = 0.50` and `0.084` at `S = 0.99`. -/
theorem stakes_cut : |stCut - 0.34885| ≤ 0.000005 ∧ |stCut - 0.349| ≤ 0.0005 ∧
    |0.1 / (1 - m02) / act0 - 0.53| ≤ 0.005 ∧ |scale1 * 0.15 / (1 - m12) / act0 - 0.77| ≤ 0.005 ∧
    |postHalt0 0.50 - stCeil 0.50 - 0.024| ≤ 0.0005 ∧ |postHalt0 0.99 - stCeil 0.99 - 0.084| ≤ 0.0005 := by
  have e1 := m01_enc
  have e2 := m02_enc
  have e3 := m11_enc
  have e4 := m12_enc
  have e5 := scale1_enc
  have e6 := stCut_enc
  have e7 := act0_enc
  have k0 := stK_enc (S := 0.50) (In.sci 50 2)
  have k4 := stK_enc (S := 0.99) (In.sci 99 2)
  unfold stCeil postHalt0 postHalt1
  exact ⟨by cert, by cert, by cert, by cert, by cert, by cert⟩

/-! ## Variances -/

/-- The stationary variance of the pricing error is `p` within `e`: the covariance equation of the state
`(x_t, u_{1,t+1}, u_{2,t+1})` has one solution and its first entry is within `e` of `p`. -/
def VarIs (κ w1 w2 r1 r2 p e : ℝ) : Prop :=
  (∃! M : Matrix (Fin 3) (Fin 3) ℝ, M = transition 0.3 κ w1 w2 r1 r2 * M * (transition 0.3 κ w1 w2 r1 r2)ᵀ +
    vecMulVec (loading w1 w2) (loading w1 w2)) ∧
  ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M = transition 0.3 κ w1 w2 r1 r2 * M * (transition 0.3 κ w1 w2 r1 r2)ᵀ +
    vecMulVec (loading w1 w2) (loading w1 w2) → |M 0 0 - p| ≤ e

theorem varIs_cert {κ w1 w2 r1 r2 p e : ℝ} {K W1 W2 R1 R2 P' E : Iv} (hκ : In κ K) (h1 : In w1 W1) (h2 : In w2 W2)
    (h3 : In r1 R1) (h4 : In r2 R2) (hp : In p P') (he : In e E) (L : Iv.Lyap 3)
    (h : L.ok (Iv.trans K W1 W2 R1 R2) (Iv.load W1 W2) = true)
    (hc : (Iv.abs (Iv.sub (L.sol 0 0) P')).below E = true) : VarIs κ w1 w2 r1 r2 p e := by
  have a := In.sci 3 1
  have hF : ∀ i j, In (transition 0.3 κ w1 w2 r1 r2 i j) (Iv.trans K W1 W2 R1 R2 i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact a
    · exact hκ
    · exact hκ
    · exact h1.mul a
    · exact h3.add (h1.mul hκ)
    · exact h1.mul hκ
    · exact h2.mul a
    · exact h2.mul hκ
    · exact h4.add (h2.mul hκ)
  have hG : ∀ i, In (loading w1 w2 i) (Iv.load W1 W2 i) := by
    intro i
    fin_cases i
    · exact In.one
    · exact h1
    · exact h2
  obtain ⟨k1, k2⟩ := lyap_cert hF hG L h
  exact ⟨k1, fun M hM => ((k2 M hM 0 0).sub hp).abs.le he hc⟩

def ly_n50 : Iv.Lyap 3 := ⟨![![1233329628941154, 157585808395377, 163728261019393], ![157585808395377, 24656841408373,
    26368182888433], ![163728261019393, 26368182888433, 28338719854910]], 10 ^ 15,
    ![1000000000, 189083272, 212254520], 10 ^ 9, 764435, 10 ^ 6, 1, 10 ^ 11⟩

def ly_h0_50 : Iv.Lyap 3 := ⟨![![1150598853117897, 139780426728931, 0], ![139780426728931, 21143154420208, 0], ![0, 0,
    0]], 10 ^ 15,
    ![1000000000, 189083272, 100000000], 10 ^ 9, 705983, 10 ^ 6, 1, 10 ^ 11⟩

def ly_h1_50 : Iv.Lyap 3 := ⟨![![1121922446894842, 66101665730960, 0], ![66101665730960, 4771873955211, 0], ![0, 0,
    0]], 10 ^ 15,
    ![1000000000, 90928094, 100000000], 10 ^ 9, 667332, 10 ^ 6, 1, 10 ^ 11⟩

def ly_u50 : Iv.Lyap 3 := ⟨![![1133366232787732, 47442806732468, 48694589896080], ![47442806732468, 2481659142890,
    2629723123372], ![48694589896080, 2629723123372, 2801824646542]], 10 ^ 15,
    ![1000000000, 65961226, 74044457], 10 ^ 9, 703079, 10 ^ 6, 1, 10 ^ 11⟩

def ly_n80 : Iv.Lyap 3 := ⟨![![2067473035637775, 320984010037146, 346733648207870], ![320984010037146, 55938508567830,
    61394497848778], ![346733648207870, 61394497848778, 67571923510503]], 10 ^ 15,
    ![1000000000, 189083272, 212254520], 10 ^ 9, 905775, 10 ^ 6, 1, 10 ^ 11⟩

def ly_h0_80 : Iv.Lyap 3 := ⟨![![1281745054880008, 167432073690624, 0], ![167432073690624, 26565624900918, 0], ![0, 0,
    0]], 10 ^ 15,
    ![1000000000, 189083272, 100000000], 10 ^ 9, 820266, 10 ^ 6, 1, 10 ^ 11⟩

def ly_h1_80 : Iv.Lyap 3 := ⟨![![1165962009349996, 70795520899266, 0], ![70795520899266, 5222455389208, 0], ![0, 0,
    0]], 10 ^ 15,
    ![1000000000, 90928094, 100000000], 10 ^ 9, 745827, 10 ^ 6, 1, 10 ^ 11⟩

def ly_u80 : Iv.Lyap 3 := ⟨![![1208862556583639, 53179627363168, 55110209361112], ![53179627363168, 2878017269373,
    3071978258316], ![55110209361112, 3071978258316, 3295702256628]], 10 ^ 15,
    ![1000000000, 65961226, 74044457], 10 ^ 9, 752385, 10 ^ 6, 1, 10 ^ 11⟩

def ly_n90 : Iv.Lyap 3 := ⟨![![3516875519225886, 596801416243277, 656137345065869], ![596801416243277,
    108210577641648, 120033457409974], ![656137345065869, 120033457409974, 133359470704924]], 10 ^ 15,
    ![1000000000, 189083272, 212254520], 10 ^ 9, 952888, 10 ^ 6, 1, 10 ^ 11⟩

def ly_h0_90 : Iv.Lyap 3 := ⟨![![1349128458141803, 181078527953721, 0], ![181078527953721, 29207484182304, 0], ![0, 0,
    0]], 10 ^ 15,
    ![1000000000, 189083272, 100000000], 10 ^ 9, 858360, 10 ^ 6, 1, 10 ^ 11⟩

def ly_h1_90 : Iv.Lyap 3 := ⟨![![1183758163017202, 72637653654547, 0], ![72637653654547, 5397681465543, 0], ![0, 0,
    0]], 10 ^ 15,
    ![1000000000, 90928094, 100000000], 10 ^ 9, 771992, 10 ^ 6, 1, 10 ^ 11⟩

def ly_u90 : Iv.Lyap 3 := ⟨![![1242983676767127, 55675209942492, 57901045158589], ![55675209942492, 3048436509420,
    3262289239285], ![57901045158589, 3262289239285, 3508380089209]], 10 ^ 15,
    ![1000000000, 65961226, 74044457], 10 ^ 9, 768821, 10 ^ 6, 1, 10 ^ 11⟩

def ly_n95 : Iv.Lyap 3 := ⟨![![6435601168014796, 1149542636269613, 1276490959020637], ![1149542636269613,
    212783088201771, 237399353405830], ![1276490959020637, 237399353405830, 265087331109297]], 10 ^ 15,
    ![1000000000, 189083272, 212254520], 10 ^ 9, 976445, 10 ^ 6, 1, 10 ^ 11⟩

def ly_h0_95 : Iv.Lyap 3 := ⟨![![1389605095638964, 189176516849170, 0], ![189176516849170, 30768895538192, 0], ![0, 0,
    0]], 10 ^ 15,
    ![1000000000, 189083272, 100000000], 10 ^ 9, 877407, 10 ^ 6, 1, 10 ^ 11⟩

def ly_h1_95 : Iv.Lyap 3 := ⟨![![1193344187140188, 73620209123527, 0], ![73620209123527, 5490848870022, 0], ![0, 0,
    0]], 10 ^ 15,
    ![1000000000, 90928094, 100000000], 10 ^ 9, 785075, 10 ^ 6, 1, 10 ^ 11⟩

def ly_u95 : Iv.Lyap 3 := ⟨![![1262266948469620, 57068289948871, 59459071402201], ![57068289948871, 3143198153890,
    3368147494337], ![59459071402201, 3368147494337, 3626714276137]], 10 ^ 15,
    ![1000000000, 65961226, 74044457], 10 ^ 9, 777038, 10 ^ 6, 1, 10 ^ 11⟩

def ly_n99 : Iv.Lyap 3 := ⟨![![29831144377912599, 5573926542905362, 6242954628569881], ![5573926542905362,
    1049406164481830, 1176528310812517], ![6242954628569881, 1176528310812517, 1319284463550541]], 10 ^ 15,
    ![1000000000, 189083272, 212254520], 10 ^ 9, 995290, 10 ^ 6, 1, 10 ^ 11⟩

def ly_h0_99 : Iv.Lyap 3 := ⟨![![1426012305408411, 196412312251994, 0], ![196412312251994, 32160977030929, 0], ![0, 0,
    0]], 10 ^ 15,
    ![1000000000, 189083272, 100000000], 10 ^ 9, 892645, 10 ^ 6, 1, 10 ^ 11⟩

def ly_h1_99 : Iv.Lyap 3 := ⟨![![1201368541192657, 74438076705479, 0], ![74438076705479, 5568259003469, 0], ![0, 0,
    0]], 10 ^ 15,
    ![1000000000, 90928094, 100000000], 10 ^ 9, 795541, 10 ^ 6, 1, 10 ^ 11⟩

def ly_u99 : Iv.Lyap 3 := ⟨![![1278911729567490, 58262483187933, 60794755530634], ![58262483187933, 3224251750016,
    3458711324413], ![60794755530634, 3458711324413, 3727969728541]], 10 ^ 15,
    ![1000000000, 65961226, 74044457], 10 ^ 9, 783613, 10 ^ 6, 1, 10 ^ 11⟩

/-- Variance with no action, after the halt in economies 0 and 1, and under the uniform cut in economy 0. -/
def VarRow (S n h0 h1 u : ℝ) : Prop :=
  VarIs (stK S) 0.1 0.1 m01 m02 n 0.005 ∧ VarIs (stK S) 0.1 0 m01 m02 h0 0.0005 ∧
    VarIs (stK S) (scale1 * 0.05) 0 m11 m12 h1 0.0005 ∧ VarIs (stK S) (stCut * 0.1) (stCut * 0.1) m01 m02 u 0.0005

/-- Variance columns of Table tab:stakes at `S = 0.50`. -/
theorem stakes_variance_50 : VarRow 0.50 1.23 1.151 1.122 1.133 := by
  have k := stK_enc (S := 0.50) (In.sci 50 2)
  have w := In.sci 1 1
  exact ⟨varIs_cert k w w m01_enc m02_enc (In.sci 123 2) (In.sci 5 3) ly_n50 (by decide +kernel) (by decide +kernel),
    varIs_cert k w In.zero m01_enc m02_enc (In.sci 1151 3) (In.sci 5 4) ly_h0_50 (by decide +kernel)
        (by decide +kernel),
    varIs_cert k (scale1_enc.mul (In.sci 5 2)) In.zero m11_enc m12_enc (In.sci 1122 3) (In.sci 5 4) ly_h1_50
      (by decide +kernel) (by decide +kernel),
    varIs_cert k (stCut_enc.mul w) (stCut_enc.mul w) m01_enc m02_enc (In.sci 1133 3) (In.sci 5 4) ly_u50
      (by decide +kernel) (by decide +kernel)⟩

/-- Variance columns of Table tab:stakes at `S = 0.80`. -/
theorem stakes_variance_80 : VarRow 0.80 2.07 1.282 1.166 1.209 := by
  have k := stK_enc (S := 0.80) (In.sci 80 2)
  have w := In.sci 1 1
  exact ⟨varIs_cert k w w m01_enc m02_enc (In.sci 207 2) (In.sci 5 3) ly_n80 (by decide +kernel) (by decide +kernel),
    varIs_cert k w In.zero m01_enc m02_enc (In.sci 1282 3) (In.sci 5 4) ly_h0_80 (by decide +kernel)
        (by decide +kernel),
    varIs_cert k (scale1_enc.mul (In.sci 5 2)) In.zero m11_enc m12_enc (In.sci 1166 3) (In.sci 5 4) ly_h1_80
      (by decide +kernel) (by decide +kernel),
    varIs_cert k (stCut_enc.mul w) (stCut_enc.mul w) m01_enc m02_enc (In.sci 1209 3) (In.sci 5 4) ly_u80
      (by decide +kernel) (by decide +kernel)⟩

/-- Variance columns of Table tab:stakes at `S = 0.90`. -/
theorem stakes_variance_90 : VarRow 0.90 3.52 1.349 1.184 1.243 := by
  have k := stK_enc (S := 0.90) (In.sci 90 2)
  have w := In.sci 1 1
  exact ⟨varIs_cert k w w m01_enc m02_enc (In.sci 352 2) (In.sci 5 3) ly_n90 (by decide +kernel) (by decide +kernel),
    varIs_cert k w In.zero m01_enc m02_enc (In.sci 1349 3) (In.sci 5 4) ly_h0_90 (by decide +kernel)
        (by decide +kernel),
    varIs_cert k (scale1_enc.mul (In.sci 5 2)) In.zero m11_enc m12_enc (In.sci 1184 3) (In.sci 5 4) ly_h1_90
      (by decide +kernel) (by decide +kernel),
    varIs_cert k (stCut_enc.mul w) (stCut_enc.mul w) m01_enc m02_enc (In.sci 1243 3) (In.sci 5 4) ly_u90
      (by decide +kernel) (by decide +kernel)⟩

/-- Variance columns of Table tab:stakes at `S = 0.95`. -/
theorem stakes_variance_95 : VarRow 0.95 6.44 1.390 1.193 1.262 := by
  have k := stK_enc (S := 0.95) (In.sci 95 2)
  have w := In.sci 1 1
  exact ⟨varIs_cert k w w m01_enc m02_enc (In.sci 644 2) (In.sci 5 3) ly_n95 (by decide +kernel) (by decide +kernel),
    varIs_cert k w In.zero m01_enc m02_enc (In.sci 1390 3) (In.sci 5 4) ly_h0_95 (by decide +kernel)
        (by decide +kernel),
    varIs_cert k (scale1_enc.mul (In.sci 5 2)) In.zero m11_enc m12_enc (In.sci 1193 3) (In.sci 5 4) ly_h1_95
      (by decide +kernel) (by decide +kernel),
    varIs_cert k (stCut_enc.mul w) (stCut_enc.mul w) m01_enc m02_enc (In.sci 1262 3) (In.sci 5 4) ly_u95
      (by decide +kernel) (by decide +kernel)⟩

/-- Variance columns of Table tab:stakes at `S = 0.99`. -/
theorem stakes_variance_99 : VarRow 0.99 29.83 1.426 1.201 1.279 := by
  have k := stK_enc (S := 0.99) (In.sci 99 2)
  have w := In.sci 1 1
  exact ⟨varIs_cert k w w m01_enc m02_enc (In.sci 2983 2) (In.sci 5 3) ly_n99 (by decide +kernel) (by decide +kernel),
    varIs_cert k w In.zero m01_enc m02_enc (In.sci 1426 3) (In.sci 5 4) ly_h0_99 (by decide +kernel)
        (by decide +kernel),
    varIs_cert k (scale1_enc.mul (In.sci 5 2)) In.zero m11_enc m12_enc (In.sci 1201 3) (In.sci 5 4) ly_h1_99
      (by decide +kernel) (by decide +kernel),
    varIs_cert k (stCut_enc.mul w) (stCut_enc.mul w) m01_enc m02_enc (In.sci 1279 3) (In.sci 5 4) ly_u99
      (by decide +kernel) (by decide +kernel)⟩

end Paper1Revision95F
