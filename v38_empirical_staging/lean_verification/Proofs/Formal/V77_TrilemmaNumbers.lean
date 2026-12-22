import Proofs.Formal.V77_ClassL
import Proofs.Formal.V77_GaussianNetting

/-!
# cor:h1_trilemma_derived — the closing numerical claims

The main statement of the corollary is `V77_Copycat.cor_h1_trilemma_derived`.  This file proves the
numbers in its last sentences with exact rational bounds (from Mathlib's 20-digit bounds on `π`).

**The `f = 0` witness** (class `𝔏`: `λ = 1`, `μF = 0`, `b = z`, `s₁ = -z`, `s₂ = -sgn z`, `z ~ N(0,1)`,
`σ_η = 1`), gross quadratic fee `(γ/2)u²` on both sleeves.  `V77TrilemmaNumbers.eqA`, `eqB`: at EVERY
equilibrium `W_x(P_A) = WA γ` and `W_x(P_B) = WB γ` in closed form, and the twin is active.
* `sign_threshold`: awakening raises `W_x` iff `γ < γ*`, with `0.31628 < γ* < 0.31629`;
* `peak_rise`: the largest relative rise is `0.66%` (between `0.655%` and `0.665%`), attained at a
  `γ` in `[0.1602, 0.1603]`;
* `change_at_one`: `-5.2%` at `γ = 1` (between `-5.225%` and `-5.215%`);
* `kappa_act`, `activation_cost`: `κ*_act = sup_{γ>0} (WA - WB)₊` lies in `(0.12255, 0.12265)`, is
  attained at a `γ` in `[3.2236, 3.2237]`, and `WA γ < WB γ + κ` for all `γ > 0` iff `κ > κ*_act`.

**The ordering `1.1320 < 1.4053 + κ < 1.6366 + κ`**: `ordering`, with the exact values
`1 + (1-2/π)²`, `1 + 4/π²`, `1 + 2/π`.

REPORT ON PRINT.  The corollary attributes all three numbers to the anticipatory-fundamental
benchmark.  There `1.1320` is `W_x(P_A; ḡ|u|)` (`kink_informed`) and `1.6366` is the floor
(`floor_informed`).  The value `1 + 4/π² ≈ 1.4053` is `W_x(P_A; ḡ|u|)` in the OTHER economy, the
`f = 0` witness (`kink_witness`); no population outcome equal to `1.4053` is defined in the
anticipatory benchmark, where `4/π²` is only the return predictability `W_ρ` under the kink
(`predictability_informed`).
-/

open Set MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace V77TrilemmaNumbers
open V77ClassL

/-! ## Polynomial sign lemmas (Bernstein form) -/

lemma bern7 {b0 b1 b2 b3 b4 b5 b6 u v : ℝ} (h0 : 0 < b0) (h1 : 0 < b1) (h2 : 0 < b2) (h3 : 0 < b3)
    (h4 : 0 < b4) (h5 : 0 < b5) (h6 : 0 < b6) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u + v) :
    0 < b0 * (u ^ 0 * v ^ 6) + b1 * (u ^ 1 * v ^ 5) + b2 * (u ^ 2 * v ^ 4) + b3 * (u ^ 3 * v ^ 3) +
      b4 * (u ^ 4 * v ^ 2) + b5 * (u ^ 5 * v ^ 1) + b6 * (u ^ 6 * v ^ 0) := by
  rcases hu.eq_or_lt with rfl | h
  · have : 0 < v := by linarith
    simp; positivity
  · positivity

lemma poly7 {b0 b1 b2 b3 b4 b5 b6 u : ℝ} (h0 : 0 < b0) (h1 : 0 < b1) (h2 : 0 < b2) (h3 : 0 < b3)
    (h4 : 0 < b4) (h5 : 0 < b5) (h6 : 0 < b6) (hu : 0 ≤ u) :
    0 < b0 * u ^ 0 + b1 * u ^ 1 + b2 * u ^ 2 + b3 * u ^ 3 + b4 * u ^ 4 + b5 * u ^ 5 +
      b6 * u ^ 6 := by
  rw [pow_zero, mul_one]; positivity

/-- Numerator of the derivative of `WA - WB`. -/
def Np (c x : ℝ) : ℝ :=
  c ^ 2 + 3 * c * x ^ 4 - 2 * c * x ^ 3 - 3 * c * x ^ 2 + x ^ 6 - 6 * x ^ 5 + 6 * x ^ 4

/-- Numerator of the derivative of `(WB - WA)/WA`. -/
def Mp (c x : ℝ) : ℝ :=
  c ^ 2 + 6 * c * x ^ 4 - 12 * c * x ^ 3 + 9 * c * x ^ 2 - 6 * c * x + c + 2 * x ^ 6 - 12 * x ^ 5 +
    18 * x ^ 4 - 10 * x ^ 3 + 3 * x ^ 2

lemma Np_neg {c x : ℝ} (h1 : 6366196 / 10000000 < c) (h2 : c < 6366199 / 10000000)
    (hx : x ∈ Icc (131/100 : ℝ) (10559/2500)) : Np c x < 0 := by
  have h3 : (6366196 / 10000000 : ℝ) ^ 2 < c ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have h4 : c ^ 2 < (6366199 / 10000000 : ℝ) ^ 2 := pow_lt_pow_left₀ h2 (by linarith) (by norm_num)
  obtain ⟨u, hu⟩ : ∃ u, u = x - 131/100 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = 10559/2500 - x := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; linarith [hx.1]
  have hv0 : 0 ≤ v := by rw [hv]; linarith [hx.2]
  have b0 : 0 < ((-1) * c ^ 2 + (80948437/100000000) * c + (423785386319/1000000000000)) := by linarith
  have b1 : 0 < ((-6) * c ^ 2 + (-26053099089/1250000000) * c + (441439651686273/12500000000000)) := by linarith
  have b2 : 0 < ((-15) * c ^ 2 + (-17899308452613/62500000000) * c + (51976891295476197/125000000000000)) := by linarith
  have b3 : 0 < ((-20) * c ^ 2 + (-492300066051847/390625000000) * c + (1543450015962532211/781250000000000)) := by linarith
  have b4 : 0 < ((-15) * c ^ 2 + (-97628540069321733/39062500000000) * c + (337769504373329022237/78125000000000000)) := by linarith
  have b5 : 0 < ((-6) * c ^ 2 + (-44027405911373433/19531250000000) * c + (18646197575497673870193/4882812500000000000)) := by linarith
  have b6 : 0 < ((-1) * c ^ 2 + (-29314990405461083/39062500000000) * c + (116754396084628949364359/244140625000000000000)) := by linarith
  have key : -(Np c x) * (1821/625) ^ 6 =
      ((-1) * c ^ 2 + (80948437/100000000) * c + (423785386319/1000000000000)) * (u ^ 0 * v ^ 6) +
      ((-6) * c ^ 2 + (-26053099089/1250000000) * c + (441439651686273/12500000000000)) * (u ^ 1 * v ^ 5) +
      ((-15) * c ^ 2 + (-17899308452613/62500000000) * c + (51976891295476197/125000000000000)) * (u ^ 2 * v ^ 4) +
      ((-20) * c ^ 2 + (-492300066051847/390625000000) * c + (1543450015962532211/781250000000000)) * (u ^ 3 * v ^ 3) +
      ((-15) * c ^ 2 + (-97628540069321733/39062500000000) * c + (337769504373329022237/78125000000000000)) * (u ^ 4 * v ^ 2) +
      ((-6) * c ^ 2 + (-44027405911373433/19531250000000) * c + (18646197575497673870193/4882812500000000000)) * (u ^ 5 * v ^ 1) +
      ((-1) * c ^ 2 + (-29314990405461083/39062500000000) * c + (116754396084628949364359/244140625000000000000)) * (u ^ 6 * v ^ 0) := by
    rw [hu, hv]; unfold Np; ring
  have hs : 0 < u + v := by rw [hu, hv]; norm_num
  have pos := bern7 b0 b1 b2 b3 b4 b5 b6 hu0 hv0 hs
  have := (mul_pos_iff_of_pos_right (by norm_num)).1 (key.symm ▸ pos)
  linarith

lemma Mp_pos {c x : ℝ} (h1 : 6366196 / 10000000 < c) (h2 : c < 6366199 / 10000000)
    (hx : x ∈ Icc (1 : ℝ) (5801/5000)) : 0 < Mp c x := by
  have h3 : (6366196 / 10000000 : ℝ) ^ 2 < c ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have h4 : c ^ 2 < (6366199 / 10000000 : ℝ) ^ 2 := pow_lt_pow_left₀ h2 (by linarith) (by norm_num)
  obtain ⟨u, hu⟩ : ∃ u, u = x - 1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = 5801/5000 - x := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; linarith [hx.1]
  have hv0 : 0 ≤ v := by rw [hv]; linarith [hx.2]
  have b0 : 0 < ((1) * c ^ 2 + (-2) * c + (1)) := by linarith
  have b1 : 0 < ((6) * c ^ 2 + (-12) * c + (6)) := by linarith
  have b2 : 0 < ((15) * c ^ 2 + (-744225591/25000000) * c + (369225591/25000000)) := by linarith
  have b3 : 0 < ((20) * c ^ 2 + (-1219586187797/31250000000) * c + (1187630608391/62500000000)) := by linarith
  have b4 : 0 < ((15) * c ^ 2 + (-8894431353380397/312500000000000) * c + (2091284944902897/156250000000000)) := by linarith
  have b5 : 0 < ((6) * c ^ 2 + (-1706278311425397/156250000000000) * c + (377990050936647/78125000000000)) := by linarith
  have b6 : 0 < ((1) * c ^ 2 + (-536167259940397/312500000000000) * c + (5368350826129099604801/7812500000000000000000)) := by linarith
  have key : (Mp c x) * (801/5000) ^ 6 =
      ((1) * c ^ 2 + (-2) * c + (1)) * (u ^ 0 * v ^ 6) +
      ((6) * c ^ 2 + (-12) * c + (6)) * (u ^ 1 * v ^ 5) +
      ((15) * c ^ 2 + (-744225591/25000000) * c + (369225591/25000000)) * (u ^ 2 * v ^ 4) +
      ((20) * c ^ 2 + (-1219586187797/31250000000) * c + (1187630608391/62500000000)) * (u ^ 3 * v ^ 3) +
      ((15) * c ^ 2 + (-8894431353380397/312500000000000) * c + (2091284944902897/156250000000000)) * (u ^ 4 * v ^ 2) +
      ((6) * c ^ 2 + (-1706278311425397/156250000000000) * c + (377990050936647/78125000000000)) * (u ^ 5 * v ^ 1) +
      ((1) * c ^ 2 + (-536167259940397/312500000000000) * c + (5368350826129099604801/7812500000000000000000)) * (u ^ 6 * v ^ 0) := by
    rw [hu, hv]; unfold Mp; ring
  have hs : 0 < u + v := by rw [hu, hv]; norm_num
  have pos := bern7 b0 b1 b2 b3 b4 b5 b6 hu0 hv0 hs
  exact (mul_pos_iff_of_pos_right (by norm_num)).1 (key.symm ▸ pos)

lemma Mp_neg {c x : ℝ} (h1 : 6366196 / 10000000 < c) (h2 : c < 6366199 / 10000000)
    (hx : x ∈ Icc (11603/10000 : ℝ) (33/25)) : Mp c x < 0 := by
  have h3 : (6366196 / 10000000 : ℝ) ^ 2 < c ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have h4 : c ^ 2 < (6366199 / 10000000 : ℝ) ^ 2 := pow_lt_pow_left₀ h2 (by linarith) (by norm_num)
  obtain ⟨u, hu⟩ : ∃ u, u = x - 11603/10000 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = 33/25 - x := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; linarith [hx.1]
  have hv0 : 0 ≤ v := by rw [hv]; linarith [hx.2]
  have b0 : 0 < ((-1) * c ^ 2 + (8576722285141357/5000000000000000) * c + (-343351078555902352733529/500000000000000000000000)) := by linarith
  have b1 : 0 < ((-6) * c ^ 2 + (24169371948372957/2500000000000000) * c + (-266128454486274107229/78125000000000000000)) := by linarith
  have b2 : 0 < ((-15) * c ^ 2 + (111041342173187757/5000000000000000) * c + (-1948344697029981201/312500000000000000)) := by linarith
  have b3 : 0 < ((-20) * c ^ 2 + (164987058685879/6250000000000) * c + (-7038173123141521/1562500000000000)) := by linarith
  have b4 : 0 < ((-15) * c ^ 2 + (1055474734239/62500000000) * c + (1080625351341/7812500000000)) := by linarith
  have b5 : 0 < ((-6) * c ^ 2 + (52419921/9765625) * c + (10760062797/6103515625)) := by linarith
  have b6 : 0 < ((-1) * c ^ 2 + (243074/390625) * c + (155055087/244140625)) := by linarith
  have key : -(Mp c x) * (1597/10000) ^ 6 =
      ((-1) * c ^ 2 + (8576722285141357/5000000000000000) * c + (-343351078555902352733529/500000000000000000000000)) * (u ^ 0 * v ^ 6) +
      ((-6) * c ^ 2 + (24169371948372957/2500000000000000) * c + (-266128454486274107229/78125000000000000000)) * (u ^ 1 * v ^ 5) +
      ((-15) * c ^ 2 + (111041342173187757/5000000000000000) * c + (-1948344697029981201/312500000000000000)) * (u ^ 2 * v ^ 4) +
      ((-20) * c ^ 2 + (164987058685879/6250000000000) * c + (-7038173123141521/1562500000000000)) * (u ^ 3 * v ^ 3) +
      ((-15) * c ^ 2 + (1055474734239/62500000000) * c + (1080625351341/7812500000000)) * (u ^ 4 * v ^ 2) +
      ((-6) * c ^ 2 + (52419921/9765625) * c + (10760062797/6103515625)) * (u ^ 5 * v ^ 1) +
      ((-1) * c ^ 2 + (243074/390625) * c + (155055087/244140625)) * (u ^ 6 * v ^ 0) := by
    rw [hu, hv]; unfold Mp; ring
  have hs : 0 < u + v := by rw [hu, hv]; norm_num
  have pos := bern7 b0 b1 b2 b3 b4 b5 b6 hu0 hv0 hs
  have := (mul_pos_iff_of_pos_right (by norm_num)).1 (key.symm ▸ pos)
  linarith

lemma Np_pos {c x : ℝ} (h1 : 6366196 / 10000000 < c) (h2 : c < 6366199 / 10000000)
    (hx : (42237 / 10000 : ℝ) ≤ x) : 0 < Np c x := by
  have h3 : (6366196 / 10000000 : ℝ) ^ 2 < c ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  obtain ⟨u, hu⟩ : ∃ u, u = x - 42237 / 10000 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have b0 : 0 < ((1) * c ^ 2 + (7505409326006521683/10000000000000000) * c + (-478193412802127293833181191/1000000000000000000000000)) := by linarith
  have b1 : 0 < ((0) * c ^ 2 + (192952871283159/250000000000) * c + (16301255295755083394871/50000000000000000000)) := by linarith
  have b2 : 0 < ((0) * c ^ 2 + (14638567521/50000000) * c + (1790123317781221683/2000000000000000)) := by linarith
  have b3 : 0 < ((0) * c ^ 2 + (121711/2500) * c + (26898809536053/50000000000)) := by linarith
  have b4 : 0 < ((0) * c ^ 2 + (3) * c + (2937672507/20000000)) := by linarith
  have b5 : 0 < ((0) * c ^ 2 + (0) * c + (96711/5000)) := by linarith
  have b6 : 0 < ((0) * c ^ 2 + (0) * c + (1)) := by linarith
  have key : Np c x = ((1) * c ^ 2 + (7505409326006521683/10000000000000000) * c + (-478193412802127293833181191/1000000000000000000000000)) * u ^ 0 +
      ((0) * c ^ 2 + (192952871283159/250000000000) * c + (16301255295755083394871/50000000000000000000)) * u ^ 1 +
      ((0) * c ^ 2 + (14638567521/50000000) * c + (1790123317781221683/2000000000000000)) * u ^ 2 +
      ((0) * c ^ 2 + (121711/2500) * c + (26898809536053/50000000000)) * u ^ 3 +
      ((0) * c ^ 2 + (3) * c + (2937672507/20000000)) * u ^ 4 +
      ((0) * c ^ 2 + (0) * c + (96711/5000)) * u ^ 5 +
      ((0) * c ^ 2 + (0) * c + (1)) * u ^ 6 := by
    rw [hu]; unfold Np; ring
  rw [key]
  exact poly7 b0 b1 b2 b3 b4 b5 b6 hu0


/-! ## The two outcomes as functions of `x = 1 + γ` -/

/-- `2/π`. -/
noncomputable def c : ℝ := 2 / Real.pi

lemma c_lo : 6366196 / 10000000 < c := by
  unfold c; rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d20]
lemma c_hi : c < 6366199 / 10000000 := by
  unfold c; rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d20]

/-- `W_x(P_A)` under the quadratic fee `γ`. -/
noncomputable def WA (γ : ℝ) : ℝ := 1 + γ ^ 2 / (1 + γ) ^ 2

/-- `W_x(P_B)` under the quadratic fee `γ`. -/
noncomputable def WB (γ : ℝ) : ℝ :=
  1 + γ ^ 2 * ((1 + γ) ^ 2 - 2 * c * (1 + γ) + c) / ((1 + γ) ^ 2 - c) ^ 2

/-- `W_x(P_A) - W_x(P_B)`, in `x = 1 + γ`. -/
noncomputable def D (x : ℝ) : ℝ :=
  c * (x - 1) ^ 2 * (c + 2 * x ^ 3 - 3 * x ^ 2) / (x ^ 2 * (x ^ 2 - c) ^ 2)

/-- Relative change `(W_x(P_B) - W_x(P_A))/W_x(P_A)`, in `x = 1 + γ`. -/
noncomputable def R (x : ℝ) : ℝ :=
  -(c * (x - 1) ^ 2 * (c + 2 * x ^ 3 - 3 * x ^ 2)) / ((x ^ 2 - c) ^ 2 * (2 * x ^ 2 - 2 * x + 1))

lemma den_pos {x : ℝ} (hx : 1 ≤ x) : 0 < x ^ 2 - c := by nlinarith [c_hi]
lemma q_pos (x : ℝ) : 0 < 2 * x ^ 2 - 2 * x + 1 := by nlinarith [sq_nonneg (x - 1), sq_nonneg x]

lemma WA_sub_WB {γ : ℝ} (hγ : 0 ≤ γ) : WA γ - WB γ = D (1 + γ) := by
  have h1 := (den_pos (x := 1 + γ) (by linarith)).ne'
  have h2 : (1 + γ) ≠ 0 := by positivity
  unfold WA WB D; field_simp; ring

lemma rel_eq {γ : ℝ} (hγ : 0 ≤ γ) : (WB γ - WA γ) / WA γ = R (1 + γ) := by
  have h1 := (den_pos (x := 1 + γ) (by linarith)).ne'
  have h2 : (1 + γ) ≠ 0 := by positivity
  have h3 := (q_pos (1 + γ)).ne'
  have hA : WA γ = (2 * (1 + γ) ^ 2 - 2 * (1 + γ) + 1) / (1 + γ) ^ 2 := by
    unfold WA; field_simp; ring
  rw [← neg_sub, WA_sub_WB hγ, hA]
  unfold D R
  rw [← neg_div, div_div_div_eq, div_eq_div_iff (by positivity) (by positivity)]
  ring

lemma WA_pos (γ : ℝ) : 0 < WA γ := by unfold WA; positivity

lemma D_deriv {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt D (-(2 * c * (x - 1) * Np c x / (x ^ 3 * (x ^ 2 - c) ^ 3))) x := by
  have h1 := (den_pos hx).ne'
  have h2 : x ≠ 0 := by positivity
  have hn : HasDerivAt (fun x => c * (x - 1) ^ 2 * (c + 2 * x ^ 3 - 3 * x ^ 2))
      (c * (2 * (x - 1)) * (c + 2 * x ^ 3 - 3 * x ^ 2) +
        c * (x - 1) ^ 2 * (2 * (3 * x ^ 2) - 3 * (2 * x))) x := by
    have a1 := (((hasDerivAt_id' x).sub_const 1).fun_pow 2).const_mul c
    have a2 := (((hasDerivAt_pow 3 x).const_mul 2).const_add c).fun_sub
      ((hasDerivAt_pow 2 x).const_mul 3)
    refine (a1.fun_mul a2).congr_deriv ?_
    push_cast; ring
  have hd : HasDerivAt (fun x => x ^ 2 * (x ^ 2 - c) ^ 2)
      (2 * x * (x ^ 2 - c) ^ 2 + x ^ 2 * (2 * (x ^ 2 - c) * (2 * x))) x := by
    have a1 := hasDerivAt_pow 2 x
    have a2 := ((hasDerivAt_pow 2 x).sub_const c).fun_pow 2
    refine (a1.fun_mul a2).congr_deriv ?_
    push_cast; ring
  refine (hn.fun_div hd (by positivity)).congr_deriv ?_
  unfold Np; field_simp; ring

lemma R_deriv {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt R (2 * c * x * (x - 1) * Mp c x /
      ((x ^ 2 - c) ^ 3 * (2 * x ^ 2 - 2 * x + 1) ^ 2)) x := by
  have h1 := (den_pos hx).ne'
  have h3 := (q_pos x).ne'
  have hn : HasDerivAt (fun x => -(c * (x - 1) ^ 2 * (c + 2 * x ^ 3 - 3 * x ^ 2)))
      (-(c * (2 * (x - 1)) * (c + 2 * x ^ 3 - 3 * x ^ 2) +
        c * (x - 1) ^ 2 * (2 * (3 * x ^ 2) - 3 * (2 * x)))) x := by
    have a1 := (((hasDerivAt_id' x).sub_const 1).fun_pow 2).const_mul c
    have a2 := (((hasDerivAt_pow 3 x).const_mul 2).const_add c).fun_sub
      ((hasDerivAt_pow 2 x).const_mul 3)
    refine (a1.fun_mul a2).fun_neg.congr_deriv ?_
    push_cast; ring
  have hd : HasDerivAt (fun x => (x ^ 2 - c) ^ 2 * (2 * x ^ 2 - 2 * x + 1))
      (2 * (x ^ 2 - c) * (2 * x) * (2 * x ^ 2 - 2 * x + 1) + (x ^ 2 - c) ^ 2 * (4 * x - 2)) x := by
    have a1 := (((hasDerivAt_pow 2 x).const_mul 2).fun_sub
      ((hasDerivAt_id' x).const_mul 2)).add_const 1
    have a2 := ((hasDerivAt_pow 2 x).sub_const c).fun_pow 2
    refine (a2.fun_mul a1).congr_deriv ?_
    push_cast; ring
  refine (hn.fun_div hd (by positivity)).congr_deriv ?_
  unfold Mp; field_simp; ring

/-! ## The sign threshold -/

/-- Awakening raises `W_x` iff `3x² - 2x³ > c`, `x = 1 + γ`. -/
lemma raises_iff {γ : ℝ} (hγ : 0 < γ) :
    (WA γ < WB γ ↔ c < 3 * (1 + γ) ^ 2 - 2 * (1 + γ) ^ 3) ∧
    (WB γ < WA γ ↔ 3 * (1 + γ) ^ 2 - 2 * (1 + γ) ^ 3 < c) := by
  have h := WA_sub_WB hγ.le
  have h1 := den_pos (x := 1 + γ) (by linarith)
  have hc := c_lo
  have hp : 0 < c * (1 + γ - 1) ^ 2 / ((1 + γ) ^ 2 * ((1 + γ) ^ 2 - c) ^ 2) := by
    have : 0 < 1 + γ - 1 := by linarith
    have : 0 < c := by linarith
    positivity
  have e : D (1 + γ) = c * (1 + γ - 1) ^ 2 / ((1 + γ) ^ 2 * ((1 + γ) ^ 2 - c) ^ 2) *
      (c + 2 * (1 + γ) ^ 3 - 3 * (1 + γ) ^ 2) := by unfold D; ring
  rw [e] at h
  constructor <;> constructor <;> intro h2
  · by_contra h3
    have := mul_nonneg hp.le (by linarith : 0 ≤ c + 2 * (1 + γ) ^ 3 - 3 * (1 + γ) ^ 2)
    linarith
  · have := mul_neg_of_pos_of_neg hp (by linarith : c + 2 * (1 + γ) ^ 3 - 3 * (1 + γ) ^ 2 < 0)
    linarith
  · by_contra h3
    have := mul_nonpos_of_nonneg_of_nonpos hp.le
      (by linarith : c + 2 * (1 + γ) ^ 3 - 3 * (1 + γ) ^ 2 ≤ 0)
    linarith
  · have := mul_pos hp (by linarith : 0 < c + 2 * (1 + γ) ^ 3 - 3 * (1 + γ) ^ 2)
    linarith

lemma cubic_anti {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    3 * (1 + b) ^ 2 - 2 * (1 + b) ^ 3 < 3 * (1 + a) ^ 2 - 2 * (1 + a) ^ 3 := by
  have h1 : 0 < (b - a) * (3 * (a + b) + 2 * (a ^ 2 + a * b + b ^ 2)) := by
    have : 0 < b - a := by linarith
    have : 0 < b := by linarith
    positivity
  nlinarith

/-- **`γ* ≈ 0.3163`.** Awakening raises `W_x` iff `γ < γ*`, and lowers it iff `γ > γ*`. -/
theorem sign_threshold : ∃ γs : ℝ, 31628 / 100000 < γs ∧ γs < 31629 / 100000 ∧
    ∀ γ, 0 < γ → (WA γ < WB γ ↔ γ < γs) ∧ (WB γ < WA γ ↔ γs < γ) := by
  have hf : ContinuousOn (fun γ : ℝ => 3 * (1 + γ) ^ 2 - 2 * (1 + γ) ^ 3)
      (Icc (31628 / 100000) (31629 / 100000)) := by fun_prop
  obtain ⟨g, hg, hgc⟩ := intermediate_value_Ioo' (by norm_num) hf
    (show c ∈ Ioo _ _ by constructor <;> norm_num <;> linarith [c_lo, c_hi])
  simp only at hgc
  refine ⟨g, hg.1, hg.2, fun γ hγ => ?_⟩
  have hg0 : 0 ≤ g := by linarith [hg.1]
  rw [(raises_iff hγ).1, (raises_iff hγ).2, ← hgc]
  constructor <;> constructor <;> intro h
  · by_contra h2
    rcases (not_lt.1 h2).eq_or_lt with rfl | h3
    · exact lt_irrefl _ h
    · linarith [cubic_anti hg0 h3]
  · exact cubic_anti hγ.le h
  · by_contra h2
    rcases (not_lt.1 h2).eq_or_lt with rfl | h3
    · exact lt_irrefl _ h
    · linarith [cubic_anti hγ.le h3]
  · exact cubic_anti hg0 h

lemma D_nonpos {x : ℝ} (hx : 1 ≤ x) (hx2 : x ≤ 131 / 100) : D x ≤ 0 := by
  have hc := c_lo
  unfold D
  refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ?_ ?_) (by positivity)
  · have : 0 < c := by linarith
    positivity
  · have h := c_hi
    rcases hx2.eq_or_lt with rfl | h2
    · norm_num; linarith
    · have := cubic_anti (a := x - 1) (b := 131 / 100 - 1) (by linarith) (by linarith)
      norm_num at this; linarith

lemma R_nonpos {x : ℝ} (hx : 132 / 100 ≤ x) : R x ≤ 0 := by
  have hc := c_lo
  have hq := q_pos x
  unfold R
  refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg ?_ ?_)) (by positivity)
  · have : 0 < c := by linarith
    positivity
  · rcases hx.eq_or_lt with rfl | h2
    · norm_num; linarith
    · have := cubic_anti (a := 132 / 100 - 1) (b := x - 1) (by norm_num) (by linarith)
      norm_num at this; linarith

/-! ## The activation cost -/

lemma cont_D : ContinuousOn D (Ici 1) := fun x hx => (D_deriv hx).continuousAt.continuousWithinAt
lemma cont_R : ContinuousOn R (Ici 1) := fun x hx => (R_deriv hx).continuousAt.continuousWithinAt

lemma D_mono : MonotoneOn D (Icc (131 / 100) (10559 / 2500)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (cont_D.mono fun x hx => mem_Ici.2 (show (1 : ℝ) ≤ x by linarith [hx.1])) (fun x hx => ?_) fun x hx => ?_
  all_goals
    rw [interior_Icc] at hx
    have hx1 : 1 ≤ x := by linarith [hx.1]
  · exact (D_deriv hx1).differentiableAt.differentiableWithinAt
  · rw [(D_deriv hx1).deriv]
    have h := Np_neg c_lo c_hi (Ioo_subset_Icc_self hx)
    have hc := c_lo
    have hd := den_pos hx1
    rw [neg_nonneg]
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ?_ h.le) ?_
    · have : 0 ≤ x - 1 := by linarith
      have : 0 < c := by linarith
      positivity
    · positivity

lemma D_anti : AntitoneOn D (Ici (42237 / 10000)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (cont_D.mono fun x hx => mem_Ici.2 (by linarith [mem_Ici.1 hx])) (fun x hx => ?_) fun x hx => ?_
  all_goals
    rw [interior_Ici] at hx
    have hx1 : 1 ≤ x := by linarith [mem_Ioi.1 hx]
  · exact (D_deriv hx1).differentiableAt.differentiableWithinAt
  · rw [(D_deriv hx1).deriv]
    have h := Np_pos c_lo c_hi (le_of_lt hx)
    have hc := c_lo
    have hd := den_pos hx1
    have : 0 ≤ x - 1 := by linarith
    have : 0 < c := by linarith
    rw [neg_nonpos]; positivity

/-- Bounds for `D` on the window `[4.2236, 4.2237]`. -/
lemma D_window {x : ℝ} (hx : x ∈ Icc (10559 / 2500 : ℝ) (42237 / 10000)) :
    12255 / 100000 < D x ∧ D x < 12265 / 100000 := by
  have c1 := c_lo
  have c2 := c_hi
  obtain ⟨h1, h2⟩ := hx
  have x0 : 0 < x := by linarith
  have hd := den_pos (x := x) (by linarith)
  have s1 : (10559 / 2500 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have s2 : x ^ 2 ≤ (42237 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ x0.le h2 2
  have t1 : (10559 / 2500 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  have t2 : x ^ 3 ≤ (42237 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ x0.le h2 3
  have u1 : (10559 / 2500 - 1 : ℝ) ^ 2 ≤ (x - 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have u2 : (x - 1) ^ 2 ≤ (42237 / 10000 - 1 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have v1 : ((10559 / 2500 : ℝ) ^ 2 - 6366199 / 10000000) ^ 2 ≤ (x ^ 2 - c) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have v2 : (x ^ 2 - c) ^ 2 ≤ ((42237 / 10000 : ℝ) ^ 2 - 6366196 / 10000000) ^ 2 :=
    pow_le_pow_left₀ hd.le (by linarith) 2
  have hpos : 0 < x ^ 2 * (x ^ 2 - c) ^ 2 := by positivity
  have c0 : 0 < c := by linarith
  unfold D
  constructor
  · rw [lt_div_iff₀ hpos]
    calc 12255 / 100000 * (x ^ 2 * (x ^ 2 - c) ^ 2)
        ≤ 12255 / 100000 * ((42237 / 10000 : ℝ) ^ 2 *
          ((42237 / 10000 : ℝ) ^ 2 - 6366196 / 10000000) ^ 2) := by gcongr
      _ < 6366196 / 10000000 * (10559 / 2500 - 1 : ℝ) ^ 2 *
          (6366196 / 10000000 + 2 * (10559 / 2500 : ℝ) ^ 3 - 3 * (42237 / 10000 : ℝ) ^ 2) := by
          norm_num
      _ ≤ c * (x - 1) ^ 2 * (c + 2 * x ^ 3 - 3 * x ^ 2) := by
          refine mul_le_mul (mul_le_mul c1.le u1 (by positivity) c0.le) (by linarith)
            (by norm_num) (by positivity)
  · rw [div_lt_iff₀ hpos]
    calc c * (x - 1) ^ 2 * (c + 2 * x ^ 3 - 3 * x ^ 2)
        ≤ 6366199 / 10000000 * (42237 / 10000 - 1 : ℝ) ^ 2 *
          (6366199 / 10000000 + 2 * (42237 / 10000 : ℝ) ^ 3 - 3 * (10559 / 2500 : ℝ) ^ 2) := by
          refine mul_le_mul (mul_le_mul c2.le u2 (by positivity) (by norm_num)) (by linarith)
            ?_ (by positivity)
          norm_num at s2 t1 ⊢; linarith
      _ < 12265 / 100000 * ((10559 / 2500 : ℝ) ^ 2 *
          ((10559 / 2500 : ℝ) ^ 2 - 6366199 / 10000000) ^ 2) := by norm_num
      _ ≤ 12265 / 100000 * (x ^ 2 * (x ^ 2 - c) ^ 2) := by gcongr

lemma D_max : ∃ x ∈ Icc (10559 / 2500 : ℝ) (42237 / 10000), ∀ y, 1 ≤ y → D y ≤ D x := by
  have hcont : ContinuousOn D (Icc (10559 / 2500 : ℝ) (42237 / 10000)) :=
    cont_D.mono fun x hx => mem_Ici.2 (show (1 : ℝ) ≤ x by linarith [hx.1])
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num)) hcont
  refine ⟨x, hx, fun y hy => ?_⟩
  rcases le_total y (131 / 100) with h1 | h1
  · linarith [D_nonpos hy h1, (D_window hx).1]
  rcases le_total y (10559 / 2500) with h2 | h2
  · exact (D_mono ⟨h1, h2⟩ (right_mem_Icc.2 (by norm_num)) h2).trans
      (hmax (left_mem_Icc.2 (by norm_num)))
  rcases le_total y (42237 / 10000) with h3 | h3
  · exact hmax ⟨h2, h3⟩
  · exact (D_anti (mem_Ici.2 le_rfl) (mem_Ici.2 h3) h3).trans
      (hmax (right_mem_Icc.2 (by norm_num)))

/-- `κ*_act = sup_{γ>0} (W_x(P_A) - W_x(P_B))₊`. -/
noncomputable def κact : ℝ := sSup ((fun γ => max (WA γ - WB γ) 0) '' Ioi 0)

/-- **`κ*_act ≈ 0.1226`, attained at `γ ≈ 3.224`.** -/
theorem kappa_act : 12255 / 100000 < κact ∧ κact < 12265 / 100000 ∧
    ∃ γ, 32236 / 10000 ≤ γ ∧ γ ≤ 32237 / 10000 ∧ WA γ - WB γ = κact ∧
      IsGreatest ((fun γ => max (WA γ - WB γ) 0) '' Ioi 0) κact := by
  obtain ⟨x, hx, hmax⟩ := D_max
  have hw := D_window hx
  have hx0 : 0 < x - 1 := by linarith [hx.1]
  have ex : WA (x - 1) - WB (x - 1) = D x := by rw [WA_sub_WB hx0.le]; congr 1; ring
  have hg : IsGreatest ((fun γ => max (WA γ - WB γ) 0) '' Ioi 0) (D x) := by
    refine ⟨⟨x - 1, hx0, ?_⟩, ?_⟩
    · simp only; rw [ex, max_eq_left (by linarith [hw.1])]
    · rintro _ ⟨γ, hγ, rfl⟩
      have hγ' : 0 < γ := hγ
      refine max_le ?_ (by linarith [hw.1])
      rw [WA_sub_WB hγ'.le]; exact hmax _ (by linarith)
  have e : κact = D x := hg.csSup_eq
  rw [e]
  exact ⟨hw.1, hw.2, x - 1, by linarith [hx.1], by linarith [hx.2], ex, hg⟩

/-- **A per-activation cost `κ` makes awakening raise the outcome at every `γ > 0` iff
`κ > κ*_act`.** -/
theorem activation_cost (κ : ℝ) : (∀ γ, 0 < γ → WA γ < WB γ + κ) ↔ κact < κ := by
  obtain ⟨_, _, g, hg1, _, hg, hgr⟩ := kappa_act
  constructor
  · intro h; linarith [h g (by linarith)]
  · intro h γ hγ
    have := hgr.2 ⟨γ, hγ, rfl⟩
    have := (le_max_left (WA γ - WB γ) 0).trans this
    linarith

/-! ## The peak rise and the change at `γ = 1` -/

lemma R_mono : MonotoneOn R (Icc 1 (5801 / 5000)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (cont_R.mono fun x hx => hx.1) (fun x hx => ?_) fun x hx => ?_
  all_goals rw [interior_Icc] at hx
  · exact (R_deriv hx.1.le).differentiableAt.differentiableWithinAt
  · rw [(R_deriv hx.1.le).deriv]
    have h := Mp_pos c_lo c_hi (Ioo_subset_Icc_self hx)
    have hc := c_lo
    have hd := den_pos hx.1.le
    have : 0 ≤ x - 1 := by linarith [hx.1]
    have : 0 < x := by linarith [hx.1]
    have : 0 < c := by linarith
    have := q_pos x
    positivity

lemma R_anti : AntitoneOn R (Icc (11603 / 10000) (33 / 25)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (cont_R.mono fun x hx => mem_Ici.2 (show (1 : ℝ) ≤ x by linarith [hx.1])) (fun x hx => ?_) fun x hx => ?_
  all_goals
    rw [interior_Icc] at hx
    have hx1 : 1 ≤ x := by linarith [hx.1]
  · exact (R_deriv hx1).differentiableAt.differentiableWithinAt
  · rw [(R_deriv hx1).deriv]
    have h := Mp_neg c_lo c_hi (Ioo_subset_Icc_self hx)
    have hc := c_lo
    have hd := den_pos hx1
    have : 0 ≤ x - 1 := by linarith
    have : 0 < c := by linarith
    have := q_pos x
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le) (by positivity)

lemma R_window {x : ℝ} (hx : x ∈ Icc (5801 / 5000 : ℝ) (11603 / 10000)) :
    655 / 100000 < R x ∧ R x < 665 / 100000 := by
  have c1 := c_lo
  have c2 := c_hi
  obtain ⟨h1, h2⟩ := hx
  have x0 : 0 < x := by linarith
  have hd := den_pos (x := x) (by linarith)
  have s1 : (5801 / 5000 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have s2 : x ^ 2 ≤ (11603 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ x0.le h2 2
  have t1 : (5801 / 5000 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  have t2 : x ^ 3 ≤ (11603 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ x0.le h2 3
  have u1 : (5801 / 5000 - 1 : ℝ) ^ 2 ≤ (x - 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have u2 : (x - 1) ^ 2 ≤ (11603 / 10000 - 1 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have v1 : ((5801 / 5000 : ℝ) ^ 2 - 6366199 / 10000000) ^ 2 ≤ (x ^ 2 - c) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have v2 : (x ^ 2 - c) ^ 2 ≤ ((11603 / 10000 : ℝ) ^ 2 - 6366196 / 10000000) ^ 2 :=
    pow_le_pow_left₀ hd.le (by linarith) 2
  have q0 := q_pos x
  have hpos : 0 < (x ^ 2 - c) ^ 2 * (2 * x ^ 2 - 2 * x + 1) := by positivity
  have c0 : 0 < c := by linarith
  have e : -(c * (x - 1) ^ 2 * (c + 2 * x ^ 3 - 3 * x ^ 2)) =
      c * (x - 1) ^ 2 * (3 * x ^ 2 - 2 * x ^ 3 - c) := by ring
  unfold R
  rw [e]
  constructor
  · rw [lt_div_iff₀ hpos]
    calc 655 / 100000 * ((x ^ 2 - c) ^ 2 * (2 * x ^ 2 - 2 * x + 1))
        ≤ 655 / 100000 * (((11603 / 10000 : ℝ) ^ 2 - 6366196 / 10000000) ^ 2 *
          (2 * (11603 / 10000 : ℝ) ^ 2 - 2 * (5801 / 5000) + 1)) := by gcongr
      _ < 6366196 / 10000000 * (5801 / 5000 - 1 : ℝ) ^ 2 *
          (3 * (5801 / 5000 : ℝ) ^ 2 - 2 * (11603 / 10000 : ℝ) ^ 3 - 6366199 / 10000000) := by
          norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul c1.le u1 (by positivity) c0.le) (by linarith)
            (by norm_num) (by positivity)
  · rw [div_lt_iff₀ hpos]
    calc c * (x - 1) ^ 2 * (3 * x ^ 2 - 2 * x ^ 3 - c)
        ≤ 6366199 / 10000000 * (11603 / 10000 - 1 : ℝ) ^ 2 *
          (3 * (11603 / 10000 : ℝ) ^ 2 - 2 * (5801 / 5000 : ℝ) ^ 3 - 6366196 / 10000000) := by
          refine mul_le_mul (mul_le_mul c2.le u2 (by positivity) (by norm_num)) (by linarith)
            ?_ (by positivity)
          norm_num at s1 t2 ⊢; linarith
      _ < 665 / 100000 * (((5801 / 5000 : ℝ) ^ 2 - 6366199 / 10000000) ^ 2 *
          (2 * (5801 / 5000 : ℝ) ^ 2 - 2 * (11603 / 10000) + 1)) := by norm_num
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul v1 (by linarith) (by norm_num)
            (by positivity)) (by norm_num)

/-- **Peak `+0.66%` at `γ ≈ 0.16`.** -/
theorem peak_rise : ∃ γp, 1602 / 10000 ≤ γp ∧ γp ≤ 1603 / 10000 ∧
    (∀ γ, 0 < γ → (WB γ - WA γ) / WA γ ≤ (WB γp - WA γp) / WA γp) ∧
    655 / 100000 < (WB γp - WA γp) / WA γp ∧ (WB γp - WA γp) / WA γp < 665 / 100000 := by
  have hcont : ContinuousOn R (Icc (5801 / 5000 : ℝ) (11603 / 10000)) :=
    cont_R.mono fun x hx => mem_Ici.2 (show (1 : ℝ) ≤ x by linarith [hx.1])
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num)) hcont
  have hw := R_window hx
  have ex : (WB (x - 1) - WA (x - 1)) / WA (x - 1) = R x := by
    rw [rel_eq (by linarith [hx.1])]; congr 1; ring
  refine ⟨x - 1, by linarith [hx.1], by linarith [hx.2], fun γ hγ => ?_, by rw [ex]; exact hw.1,
    by rw [ex]; exact hw.2⟩
  rw [ex, rel_eq hγ.le]
  set y := 1 + γ
  have hy : 1 ≤ y := by simp only [y]; linarith
  rcases le_total y (5801 / 5000) with h1 | h1
  · exact (R_mono ⟨hy, h1⟩ (right_mem_Icc.2 (by norm_num)) h1).trans
      (hmax (left_mem_Icc.2 (by norm_num)))
  rcases le_total y (11603 / 10000) with h2 | h2
  · exact hmax ⟨h1, h2⟩
  rcases le_total y (33 / 25) with h3 | h3
  · exact (R_anti (left_mem_Icc.2 (by norm_num)) ⟨h2, h3⟩ h2).trans
      (hmax (right_mem_Icc.2 (by norm_num)))
  · linarith [R_nonpos (x := y) (by linarith), hw.1]

/-- **`-5.2%` at `γ = 1`.** -/
theorem change_at_one : -(5225 / 100000) < (WB 1 - WA 1) / WA 1 ∧
    (WB 1 - WA 1) / WA 1 < -(5215 / 100000) := by
  have c1 := c_lo
  have c2 := c_hi
  rw [rel_eq zero_le_one]
  have hd := den_pos (x := 1 + 1) (by norm_num)
  have e : R (1 + 1) = -(c * (c + 4) / (5 * (4 - c) ^ 2)) := by
    unfold R; rw [← neg_div]; congr 1 <;> ring
  have hp : 0 < 5 * (4 - c) ^ 2 := by have : 0 < 4 - c := by linarith
                                      positivity
  rw [e, neg_lt_neg_iff, neg_lt_neg_iff, div_lt_iff₀ hp, lt_div_iff₀ hp]
  constructor <;> nlinarith

/-! ## The economies -/

section econ
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*} [Fintype ι]

/-- `λ = 1`, sleeve cost `a w + (γ/2) w²` (the expected gross fees below have this form). -/
noncomputable def econ (μF b : V) (s : ι → V) (a γ : ℝ) (hγ : 0 ≤ γ) : Econ V ι where
  μF := μF
  b := b
  lam := 1
  lam_pos := one_pos
  s := s
  C := fun _ w => a * w + γ / 2 * w ^ 2
  C_zero := fun _ => by simp
  C_convex := fun _ => by
    have h1 : ConvexOn ℝ (Ici (0 : ℝ)) fun w => a * w :=
      (LinearMap.convexOn (LinearMap.mulLeft ℝ a) (convex_Ici 0))
    have h2 : ConvexOn ℝ (Ici (0 : ℝ)) fun w => γ / 2 * w ^ 2 := by
      simpa using (convexOn_pow 2).smul (by positivity : 0 ≤ γ / 2)
    exact h1.add h2
  C_diff0 := fun _ => by fun_prop

lemma econ_deriv (a γ x : ℝ) : HasDerivAt (fun w : ℝ => a * w + γ / 2 * w ^ 2) (a + γ * x) x := by
  refine (((hasDerivAt_id' x).const_mul a).fun_add ((hasDerivAt_pow 2 x).const_mul (γ / 2))).congr_deriv ?_
  push_cast; ring

/-- An interior solution of the first-order conditions is an equilibrium. -/
lemma econ_isEq (μF b : V) (s : ι → V) (a γ : ℝ) (hγ : 0 ≤ γ) {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hfoc : ∀ k, (econ μF b s a γ hγ).g w k = a + γ * w k) : (econ μF b s a γ hγ).IsEq w := by
  intro k
  refine ⟨hw k, ?_, fun _ => ?_⟩
  · rw [hfoc]; unfold Econ.CR
    exact ((econ_deriv a γ (w k)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)).ge
  · rw [hfoc]; unfold Econ.CL
    exact ((econ_deriv a γ (w k)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _)).le

variable {z q : V}

/-- **`W_x(P_A)` in the `f = 0` witness**: at every equilibrium under the quadratic fee `γ`. -/
theorem eqA (hz : ⟪z, z⟫_ℝ = 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∃ w, (econ (0 : V) z (fun _ : Fin 1 => -z) 0 γ hγ).IsEq w) ∧
    ∀ w, (econ (0 : V) z (fun _ : Fin 1 => -z) 0 γ hγ).IsEq w →
      Wx 1 1 ((econ (0 : V) z (fun _ : Fin 1 => -z) 0 γ hγ).m w) = WA γ := by
  set E := econ (0 : V) z (fun _ : Fin 1 => -z) 0 γ hγ
  have h1 : 0 < 1 + γ := by linarith
  have hm : ∀ w : Fin 1 → ℝ, E.m w = (1 - w 0) • z := fun w => by
    show z + ∑ k : Fin 1, w k • -z = _
    rw [Fin.sum_univ_one]; module
  have heq : E.IsEq fun _ => 1 / (1 + γ) := by
    refine econ_isEq _ _ _ _ _ hγ (fun _ => by positivity) fun k => ?_
    show ⟪-z, (0 : V) - (1 : ℝ) • E.m _⟫_ℝ = _
    rw [hm, one_smul, zero_sub, inner_neg_neg, real_inner_smul_right, hz]
    field_simp; ring
  refine ⟨⟨_, heq⟩, fun w hw => ?_⟩
  rw [E.m_unique hw heq, hm]
  unfold Wx WA
  rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, hz]
  field_simp; ring

/-- **`W_x(P_B)` in the `f = 0` witness**: at every equilibrium under the quadratic fee `γ > 0` the
outcome is `WB γ` and the appended twin (index `1`) is active. -/
theorem eqB (hz : ⟪z, z⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (hzq : ⟪z, q⟫_ℝ = √(2 / Real.pi)) {γ : ℝ}
    (hγ : 0 < γ) :
    (∃ w, (econ (0 : V) z ![-z, -q] 0 γ hγ.le).IsEq w) ∧
    ∀ w, (econ (0 : V) z ![-z, -q] 0 γ hγ.le).IsEq w →
      Wx 1 1 ((econ (0 : V) z ![-z, -q] 0 γ hγ.le).m w) = WB γ ∧ 0 < w 1 := by
  set E := econ (0 : V) z ![-z, -q] 0 γ hγ.le
  set r := √(2 / Real.pi)
  have hr : r ^ 2 = c := Real.sq_sqrt (by positivity)
  have hr0 : 0 < r := by simp only [r]; positivity
  have hqz : ⟪q, z⟫_ℝ = r := by rw [real_inner_comm]; exact hzq
  have hd := den_pos (x := 1 + γ) (by linarith)
  have hc := c_lo
  have hc2 := c_hi
  have h1 : 0 < 1 + γ := by linarith
  have hm : ∀ w : Fin 2 → ℝ, E.m w = (1 - w 0) • z - w 1 • q := fun w => by
    show z + ∑ k : Fin 2, w k • (![-z, -q] : Fin 2 → V) k = _
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_neg, sub_smul, one_smul]; abel
  -- the interior solution
  set u := γ * (1 + γ) / ((1 + γ) ^ 2 - c) with hu
  set y := r * γ / ((1 + γ) ^ 2 - c) with hy
  have hy0 : 0 < y := by positivity
  have e1 : u * (1 + γ) - r * y = γ := by
    have : r * y = c * γ / ((1 + γ) ^ 2 - c) := by rw [hy, ← hr]; ring
    rw [this, hu]; field_simp
  have e2 : r * u = (1 + γ) * y := by rw [hu, hy]; ring
  have hu1 : u ≤ 1 := by rw [hu, div_le_one hd]; nlinarith
  have g0 : ∀ w : Fin 2 → ℝ, E.g w 0 = (1 - w 0) - w 1 * r := fun w => by
    show ⟪-z, (0 : V) - (1 : ℝ) • E.m w⟫_ℝ = _
    rw [hm, one_smul, zero_sub, inner_neg_neg, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, hz, hzq, mul_one]
  have g1 : ∀ w : Fin 2 → ℝ, E.g w 1 = (1 - w 0) * r - w 1 := fun w => by
    show ⟪-q, (0 : V) - (1 : ℝ) • E.m w⟫_ℝ = _
    rw [hm, one_smul, zero_sub, inner_neg_neg, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, hq, hqz, mul_one]
  have heq : E.IsEq ![1 - u, y] := by
    refine econ_isEq _ _ _ _ _ hγ.le (fun k => ?_) fun k => ?_
    · fin_cases k
      · show 0 ≤ 1 - u; linarith
      · exact hy0.le
    · fin_cases k
      · show E.g _ 0 = 0 + γ * (1 - u)
        rw [g0]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
      · show E.g _ 1 = 0 + γ * y
        rw [g1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  refine ⟨⟨_, heq⟩, fun w hw => ⟨?_, ?_⟩⟩
  · rw [E.m_unique hw heq, hm]
    unfold Wx WB
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_sub_cancel]
    have hn : ‖u • z - y • q‖ ^ 2 = u ^ 2 - 2 * u * (r * y) + y ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hz,
        hq, hzq, hqz]
      ring
    have hy2 : y ^ 2 = c * γ ^ 2 / ((1 + γ) ^ 2 - c) ^ 2 := by
      rw [hy, div_pow, mul_pow, hr]
    have hry : r * y = c * γ / ((1 + γ) ^ 2 - c) := by rw [hy, ← hr]; ring
    rw [hn, hy2, hry, hu]; field_simp; ring
  · -- the predicted return is unique, so the twin's gross margin is `γ y > 0`
    have hg : E.g w 1 = E.g ![1 - u, y] 1 := by
      unfold Econ.g Econ.ρ; rw [E.m_unique hw heq]
    have hg2 : E.g ![1 - u, y] 1 = γ * y := by
      rw [g1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    refine lt_of_le_of_ne (hw 1).1 fun h0 => ?_
    have h2 := (hw 1).2.1
    rw [hg, hg2, ← h0] at h2
    have h3 : E.CR 1 0 = 0 + γ * 0 :=
      (econ_deriv 0 γ 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)
    rw [h3] at h2
    have : 0 < γ * y := by positivity
    linarith

/-- **`W_x(P_A; ḡ|u|) = 1 + 4/π²` in the `f = 0` witness** (`ḡ = √(2/π)`, so the expected fee of
the incumbent is `ḡ E|z| w = (2/π) w`). -/
theorem kink_witness (hz : ⟪z, z⟫_ℝ = 1) :
    (∃ w, (econ (0 : V) z (fun _ : Fin 1 => -z) (2 / Real.pi) 0 le_rfl).IsEq w) ∧
    ∀ w, (econ (0 : V) z (fun _ : Fin 1 => -z) (2 / Real.pi) 0 le_rfl).IsEq w →
      Wx 1 1 ((econ (0 : V) z (fun _ : Fin 1 => -z) (2 / Real.pi) 0 le_rfl).m w) =
        1 + (2 / Real.pi) ^ 2 := by
  set E := econ (0 : V) z (fun _ : Fin 1 => -z) (2 / Real.pi) 0 le_rfl
  have hc := c_hi
  unfold c at hc
  have hm : ∀ w : Fin 1 → ℝ, E.m w = (1 - w 0) • z := fun w => by
    show z + ∑ k : Fin 1, w k • -z = _
    rw [Fin.sum_univ_one]; module
  have heq : E.IsEq fun _ => 1 - 2 / Real.pi := by
    refine econ_isEq _ _ _ _ _ le_rfl (fun _ => by linarith) fun k => ?_
    show ⟪-z, (0 : V) - (1 : ℝ) • E.m _⟫_ℝ = _
    rw [hm, one_smul, zero_sub, inner_neg_neg, real_inner_smul_right, hz]; ring
  refine ⟨⟨_, heq⟩, fun w hw => ?_⟩
  rw [E.m_unique hw heq, hm]
  unfold Wx
  rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, hz]; ring

/-- **`W_x(P_A; ḡ|u|) = 1 + (1-2/π)² ≈ 1.1320` in the anticipatory benchmark** (`μF = z`, `b = 0`,
`s₁ = z`); **there `W_ρ = (2/π)²`** (`predictability_informed`). -/
theorem kink_informed (hz : ⟪z, z⟫_ℝ = 1) :
    (∃ w, (econ z (0 : V) (fun _ : Fin 1 => z) (2 / Real.pi) 0 le_rfl).IsEq w) ∧
    ∀ w, (econ z (0 : V) (fun _ : Fin 1 => z) (2 / Real.pi) 0 le_rfl).IsEq w →
      Wx 1 1 ((econ z (0 : V) (fun _ : Fin 1 => z) (2 / Real.pi) 0 le_rfl).m w) =
        1 + (1 - 2 / Real.pi) ^ 2 ∧
      Wρ z 1 ((econ z (0 : V) (fun _ : Fin 1 => z) (2 / Real.pi) 0 le_rfl).m w) =
        (2 / Real.pi) ^ 2 := by
  set E := econ z (0 : V) (fun _ : Fin 1 => z) (2 / Real.pi) 0 le_rfl
  have hc := c_hi
  unfold c at hc
  have hm : ∀ w : Fin 1 → ℝ, E.m w = w 0 • z := fun w => by
    show (0 : V) + ∑ k : Fin 1, w k • z = _
    simp
  have hρ : ∀ x : ℝ, z - (1 : ℝ) • x • z = (1 - x) • z := fun x => by rw [one_smul, sub_smul, one_smul]
  have heq : E.IsEq fun _ => 1 - 2 / Real.pi := by
    refine econ_isEq _ _ _ _ _ le_rfl (fun _ => by linarith) fun k => ?_
    show ⟪z, z - (1 : ℝ) • E.m _⟫_ℝ = _
    rw [hm, hρ, real_inner_smul_right, hz]; ring
  refine ⟨⟨_, heq⟩, fun w hw => ?_⟩
  rw [E.m_unique hw heq, hm]
  unfold Wx Wρ
  rw [hρ, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hz]
  constructor <;> ring

/-- **The floor of (F) in the anticipatory benchmark is `1 + 2/π ≈ 1.6366`** (`s₂ = sgn z`,
`ι₂ = ⟪s₂, μF⟫`). -/
theorem floor_informed (hq : ⟪q, q⟫_ℝ = 1) (hzq : ⟪z, q⟫_ℝ = √(2 / Real.pi)) :
    (1 : ℝ) ^ 2 * 1 + max ⟪q, z⟫_ℝ 0 ^ 2 / ‖q‖ ^ 2 = 1 + 2 / Real.pi := by
  rw [real_inner_comm, hzq, max_eq_left (by positivity), Real.sq_sqrt (by positivity),
    ← real_inner_self_eq_norm_sq, hq]; ring

end econ

/-! ## The Gaussian instance -/

section gauss

noncomputable abbrev P1 : Measure ℝ := gaussianReal 0 1

lemma abs_mean : ∫ x, |x| ∂P1 = √(2 / Real.pi) := by
  have := V77Gaussian.integral_abs_gaussianReal 1
  simpa using this

lemma sign_meas : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma sign_memLp : MemLp Real.sign 2 P1 := by
  refine MemLp.of_bound sign_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

lemma id_memLp : MemLp (fun x : ℝ => x) 2 P1 := memLp_id_gaussianReal' 2 (by norm_num)

lemma sq_mean : ∫ x : ℝ, x * x ∂P1 = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at h
  simpa [sq] using h

lemma sign_mean : ∫ x, Real.sign x ∂P1 = 0 := by
  have h : P1.map (fun x => -x) = P1 := by rw [gaussianReal_map_neg]; simp
  have h1 : ∫ x, Real.sign x ∂P1 = ∫ x, Real.sign (-x) ∂P1 := by
    conv_lhs => rw [← h]
    exact integral_map (by fun_prop) sign_meas.aestronglyMeasurable
  simp only [Real.sign_neg, integral_neg] at h1
  linarith

/-- **The vectors of the paper exist**: `z` and `sgn z` for `z ~ N(0,1)`, in the space `L` of
mean-zero square-integrable functions of the state, have the inner products used above; and the
expected gross fees are the costs `econ` uses: `E[(γ/2)(w s)²] = (γ/2)w²` for both signals and
`E[ḡ |w z|] = (2/π) w` for `ḡ = √(2/π)`, `w ≥ 0`. -/
theorem gaussian_instance :
    (∃ z q : meanZeroL2 P1, ((z : Lp ℝ 2 P1) =ᵐ[P1] fun x => x) ∧
      ((q : Lp ℝ 2 P1) =ᵐ[P1] Real.sign) ∧
      ⟪z, z⟫_ℝ = 1 ∧ ⟪q, q⟫_ℝ = 1 ∧ ⟪z, q⟫_ℝ = √(2 / Real.pi)) ∧
    (∀ γ w : ℝ, ∫ x, γ / 2 * (w * -x) ^ 2 ∂P1 = 0 * w + γ / 2 * w ^ 2) ∧
    (∀ γ w : ℝ, ∫ x, γ / 2 * (w * -Real.sign x) ^ 2 ∂P1 = 0 * w + γ / 2 * w ^ 2) ∧
    (∀ w : ℝ, 0 ≤ w → ∫ x, √(2 / Real.pi) * |w * x| ∂P1 = 2 / Real.pi * w + 0 / 2 * w ^ 2) := by
  have hne : ∀ᵐ x ∂P1, x ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact compl_mem_ae_iff.2 (measure_singleton 0)
  have hs : ∫ x, Real.sign x * Real.sign x ∂P1 = 1 := by
    rw [integral_congr_ae (g := fun _ => (1 : ℝ))]
    · simp
    · filter_upwards [hne] with x hx
      rcases lt_or_gt_of_ne hx with h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
  refine ⟨⟨⟨id_memLp.toLp _, ?_⟩, ⟨sign_memLp.toLp _, ?_⟩, id_memLp.coeFn_toLp,
    sign_memLp.coeFn_toLp, ?_, ?_, ?_⟩, fun γ w => ?_, fun γ w => ?_, fun w hw => ?_⟩
  · show ∫ x, (id_memLp.toLp _ : Lp ℝ 2 P1) x ∂P1 = 0
    rw [integral_congr_ae id_memLp.coeFn_toLp]; simp
  · show ∫ x, (sign_memLp.toLp _ : Lp ℝ 2 P1) x ∂P1 = 0
    rw [integral_congr_ae sign_memLp.coeFn_toLp]; exact sign_mean
  · rw [inner_eq_expectation, ← sq_mean]
    refine integral_congr_ae ?_
    filter_upwards [id_memLp.coeFn_toLp] with x h; simp only [h]
  · rw [inner_eq_expectation, ← hs]
    refine integral_congr_ae ?_
    filter_upwards [sign_memLp.coeFn_toLp] with x h; simp only [h]
  · rw [inner_eq_expectation, ← abs_mean]
    refine integral_congr_ae ?_
    filter_upwards [id_memLp.coeFn_toLp, sign_memLp.coeFn_toLp] with x h h'
    simp only [h, h']
    rcases lt_trichotomy x 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [h]; simp
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  · have : ∀ x : ℝ, γ / 2 * (w * -x) ^ 2 = γ / 2 * w ^ 2 * (x * x) := fun x => by ring
    simp only [this]; rw [integral_const_mul, sq_mean]; ring
  · have : ∀ x : ℝ, γ / 2 * (w * -Real.sign x) ^ 2 =
        γ / 2 * w ^ 2 * (Real.sign x * Real.sign x) := fun x => by ring
    simp only [this]; rw [integral_const_mul, hs]; ring
  · have : ∀ x : ℝ, √(2 / Real.pi) * |w * x| = √(2 / Real.pi) * w * |x| := fun x => by
      rw [abs_mul, abs_of_nonneg hw]; ring
    simp only [this]; rw [integral_const_mul, abs_mean]
    have := Real.mul_self_sqrt (show 0 ≤ 2 / Real.pi by positivity)
    linear_combination w * this

end gauss

/-! ## The ordering -/

/-- **`1.1320 < 1.4053 + κ < 1.6366 + κ` for every `κ ≥ 0`**, for the exact values, together with
their four-decimal roundings. -/
theorem ordering :
    |1 + (1 - 2 / Real.pi) ^ 2 - 1.1320| < 0.00005 ∧ |1 + (2 / Real.pi) ^ 2 - 1.4053| < 0.00005 ∧
    |1 + 2 / Real.pi - 1.6366| < 0.00005 ∧
    ∀ κ : ℝ, 0 ≤ κ → 1 + (1 - 2 / Real.pi) ^ 2 < 1 + (2 / Real.pi) ^ 2 + κ ∧
      1 + (2 / Real.pi) ^ 2 + κ < 1 + 2 / Real.pi + κ := by
  have h1 := c_lo
  have h2 := c_hi
  unfold c at h1 h2
  generalize 2 / Real.pi = t at *
  refine ⟨?_, ?_, ?_, fun κ hκ => ⟨?_, ?_⟩⟩
  · rw [abs_lt]; constructor <;> norm_num <;> nlinarith
  · rw [abs_lt]; constructor <;> norm_num <;> nlinarith
  · rw [abs_lt]; constructor <;> norm_num <;> linarith
  · nlinarith
  · nlinarith

end V77TrilemmaNumbers

