import PublicationRevision95c7
import PublicationRevision70

/-!
# Paper 1, revision 95c, part 8: Propositions S11.2 (`prop:endogenous_supervisor`) and T19.3 (`prop:deterrence`), and
Theorem S22.2 (`n:crowding`)

The statements of revisions 42, 49, 54 and 70 in the printed form, with what was missing: the expansion of the
two-sided power with an error of order `J²`, the negative committed payoff, the signs of the two distances of the
mixed equilibrium, the simultaneous game without the condition on the cost for the claims that do not need it, and the
deterrence result from the optimal distance itself.
-/

namespace Paper1Revision95C

open Filter Topology Set MeasureTheory ProbabilityTheory InformationTheory Paper1Revision42 Paper1Revision49
  Paper1Revision54 Paper1Revision80 Paper1Revision52

/-! ### The two-sided power near zero -/

theorem abs_third_le (x : ℝ) : |(3*x-x^3)*stdPDF x| ≤ 2 := by
  have h1 : |3*x-x^3| ≤ 2*Real.exp (x^2/2) := by
    have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x^2/2 by positivity)
    have h3 : |3*x-x^3| ≤ 2*(1+x^2/2+(x^2/2)^2/2) := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x^2/2-x), sq_nonneg (x^2/2+x), sq_nonneg (x-1), sq_nonneg (x+1),
        sq_nonneg (x^2-1), sq_nonneg (x-3/2), sq_nonneg (x+3/2), sq_nonneg (x^2)]
    linarith
  have h2 : stdPDF x ≤ Real.exp (-(x^2/2)) := by
    rw [stdPDF_eq, show -x^2/2 = -(x^2/2) by ring]
    exact div_le_self (Real.exp_pos _).le one_le_sqrt_two_pi
  rw [abs_mul, abs_of_pos (stdPDF_pos x)]
  calc |3*x-x^3| * stdPDF x ≤ 2*Real.exp (x^2/2)*Real.exp (-(x^2/2)) :=
        mul_le_mul h1 h2 (stdPDF_pos x).le (by positivity)
    _ = 2 := by rw [mul_assoc, ← Real.exp_add]; simp

/-- A function whose derivative is at most `C u^m` in absolute value on `[0, s]` changes by at most `C s^(m+1)`. -/
theorem step_bound {f f' : ℝ → ℝ} {C s : ℝ} {m : ℕ} (hC : 0 ≤ C) (hs : 0 ≤ s) (hf : ∀ u, HasDerivAt f (f' u) u)
    (hb : ∀ u, 0 ≤ u → |f' u| ≤ C*u^m) : |f s-f 0| ≤ C*s^(m+1) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 s) (x := 0) (y := s) (C := C*s^m)
    (fun u _ => (hf u).hasDerivWithinAt)
    (fun u hu => (hb u hu.1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 m) hC)) (convex_Icc 0 s)
    ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs] at h
  calc |f s-f 0| ≤ C*s^m*s := h
    _ = _ := by ring

theorem stdPDF_second (x : ℝ) : HasDerivAt (fun x => (x^2-1)*stdPDF x) ((3*x-x^3)*stdPDF x) x := by
  have h1 : HasDerivAt (fun x : ℝ => x^2-1) (2*x) x := by simpa using ((hasDerivAt_id' x).pow 2).sub_const 1
  exact (h1.mul (stdPDF_hasDerivAt x)).congr_deriv (by ring)

theorem stdPDF_first (x : ℝ) : HasDerivAt (fun x => -x*stdPDF x) ((x^2-1)*stdPDF x) x :=
  ((hasDerivAt_neg' x).mul (stdPDF_hasDerivAt x)).congr_deriv (by ring)

/-- **The two-sided normal test near zero information**: `P_d(J) - α = c₂J + O(J²)` with `c₂ = 2z_{α/2}φ(z_{α/2}) >
0`. -/
theorem twoSided_expansion {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    0 < c2 α ∧ ∀ J, 0 ≤ J → |Pd2 α J-α-c2 α*J| ≤ 16*J^2 := by
  set z := zq (α/2) with hz
  have hz0 : 0 < z := zq_pos (by linarith) (by linarith)
  refine ⟨mul_pos (by positivity) (stdPDF_pos _), fun J hJ => ?_⟩
  -- second derivative of the slope of the power, then the slope, then the power
  let g2 : ℝ → ℝ := fun u => ((u-z)^2-1)*stdPDF (u-z)-((u+z)^2-1)*stdPDF (u+z)
  have d2 (u : ℝ) : HasDerivAt g2 ((3*(u-z)-(u-z)^3)*stdPDF (u-z)-(3*(u+z)-(u+z)^3)*stdPDF (u+z)) u := by
    have a := (stdPDF_second (u-z)).comp u ((hasDerivAt_id' u).sub_const z)
    have b := (stdPDF_second (u+z)).comp u ((hasDerivAt_id' u).add_const z)
    exact (a.sub b).congr_deriv (by ring)
  have g20 : g2 0 = 0 := by simp only [g2, zero_sub, zero_add, stdPDF_neg]; ring
  have b2 (u : ℝ) (hu : 0 ≤ u) : |g2 u| ≤ 4*u^1 := by
    have := step_bound (f := g2) (C := 4) (m := 0) (by norm_num) hu d2 (fun x _ => by
      have e1 := abs_third_le (x-z)
      have e2 := abs_third_le (x+z)
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 4*x^0 := by rw [pow_zero]; linarith)
    rwa [g20, sub_zero, zero_add] at this
  let g1 : ℝ → ℝ := fun u => -(u-z)*stdPDF (u-z)-(-(u+z)*stdPDF (u+z))-2*z*stdPDF z
  have d1 (u : ℝ) : HasDerivAt g1 (g2 u) u := by
    have a := (stdPDF_first (u-z)).comp u ((hasDerivAt_id' u).sub_const z)
    have b := (stdPDF_first (u+z)).comp u ((hasDerivAt_id' u).add_const z)
    exact ((a.sub b).sub_const (2*z*stdPDF z)).congr_deriv (by simp only [g2]; ring)
  have g10 : g1 0 = 0 := by simp only [g1, zero_sub, zero_add, stdPDF_neg]; ring
  have b1 (u : ℝ) (hu : 0 ≤ u) : |g1 u| ≤ 4*u^2 := by
    have := step_bound (m := 1) (by norm_num) hu d1 b2; rwa [g10, sub_zero] at this
  let g0 : ℝ → ℝ := fun u => stdPDF (u-z)-stdPDF (u+z)-2*z*stdPDF z*u
  have d0 (u : ℝ) : HasDerivAt g0 (g1 u) u := by
    have a := (stdPDF_hasDerivAt (u-z)).comp u ((hasDerivAt_id' u).sub_const z)
    have b := (stdPDF_hasDerivAt (u+z)).comp u ((hasDerivAt_id' u).add_const z)
    exact ((a.sub b).sub ((hasDerivAt_id' u).const_mul (2*z*stdPDF z))).congr_deriv (by simp only [g1]; ring)
  have g00 : g0 0 = 0 := by simp only [g0, zero_sub, zero_add, stdPDF_neg]; ring
  have b0 (u : ℝ) (hu : 0 ≤ u) : |g0 u| ≤ 4*u^3 := by
    have := step_bound (m := 2) (by norm_num) hu d0 b1; rwa [g00, sub_zero] at this
  have dT (u : ℝ) : HasDerivAt (fun u => T2 z u-z*stdPDF z*u^2) (g0 u) u :=
    ((T2_hasDerivAt z u).sub (((hasDerivAt_id' u).pow 2).const_mul (z*stdPDF z))).congr_deriv
      (by simp only [g0]; push_cast; ring)
  have h2 := step_bound (m := 3) (by norm_num) (Real.sqrt_nonneg (2*J)) dT b0
  have hs : Real.sqrt (2*J)^2 = 2*J := Real.sq_sqrt (by linarith)
  have hs4 : Real.sqrt (2*J)^(3+1) = 4*J^2 := by
    rw [show 3+1 = 2*2 by rfl, pow_mul, hs]; ring
  have hl : T2 z 0 = α := twoSided_level h0 h1
  simp only [hl, hs, hs4] at h2
  have e : Pd2 α J-α-c2 α*J = T2 z (Real.sqrt (2*J))-z*stdPDF z*(2*J)-(α-z*stdPDF z*0^2) := by
    show T2 z (Real.sqrt (2*J))-α-2*z*stdPDF z*J = _
    ring
  rw [e]; linarith

/-! ### Proposition S11.2(i) -/

section Endogenous

variable {αmin αbar k L d₀ c n V cmin : ℝ} {C : ℝ → ℝ}

theorem scale_order {F Js : ℕ → ℝ → Prop} {K c p : ℝ} (hK : 0 < K) (hc : 0 < c)
    (h : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ d, F N d → ∀ J, Js N J → |J/(K*(c*N)^p)-1| < ε) :
    ∃ b1 b2 : ℝ, 0 < b1 ∧ 0 < b2 ∧ ∀ᶠ N : ℕ in atTop, ∀ d, F N d → ∀ J, Js N J →
      b1*(N:ℝ)^p ≤ J ∧ J ≤ b2*(N:ℝ)^p := by
  refine ⟨K*c^p/2, 2*(K*c^p), by positivity, by positivity, ?_⟩
  filter_upwards [h (1/2) (by norm_num), eventually_gt_atTop 0] with N hN hN0 d hd J hJ
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  have h1 := abs_lt.mp (hN d hd J hJ)
  have e : K*(c*N)^p = K*c^p*(N:ℝ)^p := by rw [Real.mul_rpow hc.le hN'.le]; ring
  have hpos : 0 < K*c^p*(N:ℝ)^p := by positivity
  rw [e] at h1
  have h2 : 1/2 < J/(K*c^p*(N:ℝ)^p) := by linarith [h1.1]
  have h3 : J/(K*c^p*(N:ℝ)^p) < 2 := by linarith [h1.2]
  rw [lt_div_iff₀ hpos] at h2
  rw [div_lt_iff₀ hpos] at h3
  constructor <;> linarith

/-- **Proposition S11.2(i), high stakes, one-sided test.** Let `L(1-ᾱ) > c_dδ₀²`. For every `ε` and all large `N`,
uniformly over `α ∈ [α_min, ᾱ]`, the group has exactly one optimal distance; it is interior and within a factor `1 ±
ε` of `(4c_dδ₀/(nϖL))^{2/(n-2)}(cN)^{-1/(n-2)}`, `ϖ = √2φ(z_α)`; the power is within `ε` of `α` and the distortion
cost within `ε` of `c_dδ₀²`. `P1meas α s` is the probability that `N(s, 1)` exceeds `z_α`, with `s = √(2J)`. -/
theorem supp_S11_2_i_high (hαmin : 0 < αmin) (hαα : αmin ≤ αbar) (hαbar : αbar < 1/2) (hk : 0 < k) (hL : 0 < L)
    (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n) (hstake : k*d₀^2 < L*(1-αbar)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∃! d, IsBestResponse (P1meas α) k L d₀ c n N d ∧ 0 < d ∧ d < d₀ ∧
      |d/((4*k*d₀/(n*(Real.sqrt 2*stdPDF (zq α))*L))^(2/(n-2))*(c*N)^(-1/(n-2)))-1| < ε ∧
      |P1meas α (snr c n N d)-α| < ε ∧ |k*(d₀-d)^2-k*d₀^2| < ε := by
  filter_upwards [S11_2_i_theMinimizer hαmin hαα hαbar hk hL hd₀ hc hn hstake hε] with N hN α hα
  obtain ⟨d, h1, h2, h3, h4, h5, -, h7, h8⟩ := hN α hα
  exact ⟨d, ⟨h1, h3, h4, h5, h7, h8⟩, fun d' hd' => h2 d' hd'.1⟩

/-- **Proposition S11.2(i), the order of `J*`.** At a fixed `α` under high stakes, `J* = cN(δ*)ⁿ` is of exact order
`N^{-2/(n-2)}` for the one-sided test and `N^{-1/(n-1)}` for the two-sided test, whose optimal distance is of exact
order `N^{-1/(n-1)}`; both `J*` tend to zero. At `n = 4` the two-sided exponent is `-1/3`. -/
theorem supp_S11_2_i_orders {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1/2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀)
    (hc : 0 < c) (hn : 2 < n) (hstake : k*d₀^2 < L*(1-α)) :
    (∃ b1 b2 : ℝ, 0 < b1 ∧ 0 < b2 ∧ ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P1meas α) k L d₀ c n N d →
      b1*(N:ℝ)^(-2/(n-2)) ≤ c*N*d^n ∧ c*N*d^n ≤ b2*(N:ℝ)^(-2/(n-2))) ∧
    (∃ b1 b2 : ℝ, 0 < b1 ∧ 0 < b2 ∧ ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P2meas α) k L d₀ c n N d →
      b1*(N:ℝ)^(-1/(n-1)) ≤ d ∧ d ≤ b2*(N:ℝ)^(-1/(n-1))) ∧
    (∃ b1 b2 : ℝ, 0 < b1 ∧ 0 < b2 ∧ ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P2meas α) k L d₀ c n N d →
      b1*(N:ℝ)^(-1/(n-1)) ≤ c*N*d^n ∧ c*N*d^n ≤ b2*(N:ℝ)^(-1/(n-1))) ∧
    Tendsto (fun N : ℕ => (N:ℝ)^(-2/(n-2))) atTop (𝓝 0) ∧ Tendsto (fun N : ℕ => (N:ℝ)^(-1/(n-1))) atTop (𝓝 0) ∧
    -1/((4:ℝ)-1) = -(1/3) := by
  have hmem : α ∈ Icc α α := ⟨le_rfl, le_rfl⟩
  have hn0 : 0 < n := by linarith
  have hK1 : 0 < K1 k L d₀ n α := by have := stdPDF_pos (zq α); unfold K1; positivity
  have hc2 : 0 < c2 α := (twoSided_expansion hα0 (by linarith)).1
  have hK2 : 0 < K2 k L d₀ n α := by unfold K2; positivity
  have hdec (p : ℝ) (hp : p < 0) : Tendsto (fun N : ℕ => (N:ℝ)^p) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  refine ⟨?_, ?_, ?_, hdec _ (div_neg_of_neg_of_pos (by norm_num) (by linarith)),
    hdec _ (div_neg_of_neg_of_pos (by norm_num) (by linarith)), by norm_num⟩
  · obtain ⟨b1, b2, h1, h2, h3⟩ := scale_order (F := fun N d => IsBestResponse (P1meas α) k L d₀ c n N d ∧ True)
      (Js := fun N J => ∃ d, IsBestResponse (P1meas α) k L d₀ c n N d ∧ J = c*N*d^n) (K := K1 k L d₀ n α^n)
      (p := -2/(n-2)) (by positivity) hc (fun ε hε => by
        filter_upwards [(S11_2_i_oneSided hα0 hα1 hk hL hd₀ hc hn hstake hε).2] with N hN _ _ J ⟨d, hd, hJ⟩
        rw [hJ]; exact (hN α hmem d hd).2.2.2.1)
    exact ⟨b1, b2, h1, h2, h3.mono fun N hN d hd => hN d ⟨hd, trivial⟩ _ ⟨d, hd, rfl⟩⟩
  · obtain ⟨b1, b2, h1, h2, h3⟩ := scale_order (F := fun N d => IsBestResponse (P2meas α) k L d₀ c n N d ∧ True)
      (Js := fun N J => IsBestResponse (P2meas α) k L d₀ c n N J) (K := K2 k L d₀ n α)
      (p := -1/(n-1)) hK2 hc (fun ε hε => by
        filter_upwards [(S11_2_i_twoSided hα0 le_rfl hα1 hk hL hd₀ hc hn hstake hε).2, eventually_gt_atTop 0]
          with N hN hN0 _ _ J hJ
        have hcN : 0 < c*(N:ℝ) := by have : (0:ℝ) < N := by exact_mod_cast hN0
                                     positivity
        have := (hN α hmem J hJ).2.2.1
        rwa [← dstar2_eq hk hL hd₀ hn hcN hc2] at this)
    exact ⟨b1, b2, h1, h2, h3.mono fun N hN d hd => hN d ⟨hd, trivial⟩ _ hd⟩
  · obtain ⟨b1, b2, h1, h2, h3⟩ := scale_order (F := fun N d => IsBestResponse (P2meas α) k L d₀ c n N d ∧ True)
      (Js := fun N J => ∃ d, IsBestResponse (P2meas α) k L d₀ c n N d ∧ J = c*N*d^n) (K := K2 k L d₀ n α^n)
      (p := -1/(n-1)) (by positivity) hc (fun ε hε => by
        filter_upwards [(S11_2_i_twoSided hα0 le_rfl hα1 hk hL hd₀ hc hn hstake hε).2] with N hN _ _ J ⟨d, hd, hJ⟩
        rw [hJ]; exact (hN α hmem d hd).2.2.2.1)
    exact ⟨b1, b2, h1, h2, h3.mono fun N hN d hd => hN d ⟨hd, trivial⟩ _ ⟨d, hd, rfl⟩⟩

/-- **Proposition S11.2(i), low stakes**, for both tests: every optimal distance tends to `δ₀` and the power to one. -/
theorem supp_S11_2_i_low {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1/2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c)
    (hn : 0 < n) (hlow : L*(1-α) < k*d₀^2) :
    ∀ T ∈ ({P1meas α, P2meas α} : Set (ℝ → ℝ)),
      (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse T k L d₀ c n N d → d₀-ε < d ∧ d ≤ d₀) ∧
      (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse T k L d₀ c n N d → 1-ε < T (snr c n N d)) := by
  have h1 := S11_2_i_lowStakes hα0 hα1 hk hL hd₀ hc hn hlow
  have h2 := Paper1Revision70.S11_2_i_lowStakes_twoSided hα0 hα1 hk hL hd₀ hc hn hlow
  rintro T (rfl | rfl)
  · exact ⟨fun ε hε => (h1.1 ε hε).mono fun N hN d hd => ⟨hN d hd, hd.1.2⟩, h1.2⟩
  · exact ⟨fun ε hε => (h2.1 ε hε).mono fun N hN d hd => ⟨hN d hd, hd.1.2⟩, h2.2⟩

/-! ### Proposition S11.2(ii) -/

/-- **Commitment.** Under high stakes, for both tests and all large `N`, the committed payoff of every monitoring
level in `[α_min, ᾱ]` is negative at every best response of the group; not monitoring pays zero. -/
theorem supp_S11_2_ii_commitment (hαmin : 0 < αmin) (hαα : αmin ≤ αbar) (hαbar : αbar < 1/2) (hk : 0 < k) (hL : 0 < L)
    (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n) (hstake : k*d₀^2 < L*(1-αbar)) (hV : 0 ≤ V) (hcmin : 0 < cmin)
    (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0) :
    ∀ T ∈ ({P1meas, P2meas} : Set (ℝ → ℝ → ℝ)), (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d,
        IsTraderBR T k L d₀ c n N α d → |T α (snr c n N d)-α| < ε) ∧
      ∀ᶠ N : ℕ in atTop, (∀ α ∈ Icc αmin αbar, ∀ d, IsTraderBR T k L d₀ c n N α d → supPay T V C c n N α d < 0) ∧
        ∀ d, supPay T V C c n N 0 d = 0 := by
  have hsmall (T : ℝ → ℝ → ℝ) (h : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d,
      IsBestResponse (T α) k L d₀ c n N d → |T α (snr c n N d)-α| < ε) :
      (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d,
        IsTraderBR T k L d₀ c n N α d → |T α (snr c n N d)-α| < ε) ∧
      ∀ᶠ N : ℕ in atTop, (∀ α ∈ Icc αmin αbar, ∀ d, IsTraderBR T k L d₀ c n N α d → supPay T V C c n N α d < 0) ∧
        ∀ d, supPay T V C c n N 0 d = 0 := by
    have h' (ε : ℝ) (hε : ε > 0) : ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d,
        IsTraderBR T k L d₀ c n N α d → |T α (snr c n N d)-α| < ε := by
      filter_upwards [h ε hε] with N hN α hα d hd
      exact hN α hα d ((isTraderBR_iff (hαmin.trans_le hα.1).ne' d).mp hd)
    refine ⟨h', ?_⟩
    filter_upwards [h' (cmin/(V+1)) (by positivity)] with N hN
    refine ⟨fun α hα d hd => ?_, fun d => supPay_zero hC0 d⟩
    have h1 := (abs_lt.mp (hN α hα d hd)).2
    rw [supPay_of_ne (hαmin.trans_le hα.1).ne']
    rw [lt_div_iff₀ (by linarith)] at h1
    have h2 := hC α hα
    have h3 : V*(T α (snr c n N d)-α) < cmin := by
      rcases le_total (T α (snr c n N d)-α) 0 with h4 | h4
      · exact (mul_nonpos_of_nonneg_of_nonpos hV h4).trans_lt hcmin
      · nlinarith
    have h4 : V*(T α (Real.sqrt (2*info c n N d))-α) < cmin := h3
    linarith
  rintro T (rfl | rfl)
  · exact hsmall _ fun ε hε => (S11_2_i_oneSided hαmin hαbar hk hL hd₀ hc hn hstake hε).2.mono fun N hN α hα d hd =>
      (hN α hα d hd).2.2.2.2.1
  · exact hsmall _ fun ε hε => (S11_2_i_twoSided hαmin hαα hαbar hk hL hd₀ hc hn hstake hε).2.mono fun N hN α hα d hd =>
      (hN α hα d hd).2.2.2.2.1

/-- In the two-point equilibrium the supervisor is indifferent between its two levels, and the group between its two
distances; monitoring loses at the smaller distance and pays at the larger one. -/
theorem two_point_signs {T : ℝ → ℝ → ℝ} (hαmin : 0 < αmin) (hV : 0 < V) (hc : 0 < c) (hn : 0 < n) (hC0 : C 0 = 0)
    (hT : StrictMonoOn (T αmin) (Ici 0)) {N : ℕ} (hN : 0 < N) {μ : Mixture (Fin 2) (insert 0 (Icc αmin αbar))}
    {ν : Mixture (Fin 2) (Icc 0 d₀)} (hαα : αmin ≤ αbar)
    (hNE : IsMixedNash (insert 0 (Icc αmin αbar)) T k L d₀ c n V C N μ ν) (h0 : μ.pt 0 = 0) (h1 : μ.pt 1 = αmin)
    (hw : 0 < μ.w 1) (hw1 : μ.w 1 < 1) (hν0 : 0 < ν.w 0) (hν1 : 0 < ν.w 1) (hlt : ν.pt 0 < ν.pt 1) :
    supPay T V C c n N αmin (ν.pt 0) < 0 ∧ 0 < supPay T V C c n N αmin (ν.pt 1) ∧
    μ.exp (fun α => traderLoss T k L d₀ c n N α (ν.pt 0)) = μ.exp (fun α => traderLoss T k L d₀ c n N α (ν.pt 1)) := by
  obtain ⟨hs, hg⟩ := hNE
  have hwsum : μ.w 0+μ.w 1 = 1 := by have := μ.w_sum; rwa [Fin.sum_univ_two] at this
  have hνsum : ν.w 0+ν.w 1 = 1 := by have := ν.w_sum; rwa [Fin.sum_univ_two] at this
  have hz (d : ℝ) : supPay T V C c n N 0 d = 0 := supPay_zero hC0 d
  set G := ν.exp (fun d => supPay T V C c n N αmin d) with hG
  have hval : μ.exp (fun α => ν.exp (fun d => supPay T V C c n N α d)) = μ.w 1*G := by
    unfold Mixture.exp at hG ⊢
    rw [Fin.sum_univ_two, h0, h1, hG]
    simp [hz]
  rw [hval] at hs
  have hG0 : 0 ≤ μ.w 1*G := by
    have := hs 0 (mem_insert _ _)
    simpa only [hz, Mixture.exp_const] using this
  have hG1 : G ≤ μ.w 1*G := hs αmin (mem_insert_of_mem _ ⟨le_rfl, hαα⟩)
  have hGz : G = 0 := by
    have a1 : 0 ≤ G := nonneg_of_mul_nonneg_right hG0 hw
    nlinarith
  have hGe : ν.w 0*supPay T V C c n N αmin (ν.pt 0)+ν.w 1*supPay T V C c n N αmin (ν.pt 1) = 0 := by
    refine Eq.trans ?_ hGz
    rw [hG]; unfold Mixture.exp; rw [Fin.sum_univ_two]
  have hmono : supPay T V C c n N αmin (ν.pt 0) < supPay T V C c n N αmin (ν.pt 1) := by
    rw [supPay_of_ne hαmin.ne', supPay_of_ne hαmin.ne']
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    have a1 : (ν.pt 0)^n < (ν.pt 1)^n := Real.rpow_lt_rpow (ν.pt_mem 0).1 hlt hn
    have a2 : info c n N (ν.pt 0) < info c n N (ν.pt 1) := mul_lt_mul_of_pos_left a1 (by positivity)
    have a3 : 0 ≤ info c n N (ν.pt 0) := by
      have := Real.rpow_nonneg (ν.pt_mem 0).1 n; unfold info; positivity
    have a4 : Real.sqrt (2*info c n N (ν.pt 0)) < Real.sqrt (2*info c n N (ν.pt 1)) :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have a5 := hT (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) a4
    have a6 := mul_lt_mul_of_pos_left a5 hV
    show V*(T αmin (Real.sqrt (2*info c n N (ν.pt 0)))-αmin)-C αmin <
      V*(T αmin (Real.sqrt (2*info c n N (ν.pt 1)))-αmin)-C αmin
    linarith
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  set f : ℝ → ℝ := fun d => μ.exp (fun α => traderLoss T k L d₀ c n N α d) with hf
  have hcomm : μ.exp (fun α => ν.exp (fun d => traderLoss T k L d₀ c n N α d)) = ν.w 0*f (ν.pt 0)+ν.w 1*f (ν.pt 1) := by
    simp only [hf, Mixture.exp, Fin.sum_univ_two]; ring
  rw [hcomm] at hg
  have g0 : ν.w 0*f (ν.pt 0)+ν.w 1*f (ν.pt 1) ≤ f (ν.pt 0) := hg _ (ν.pt_mem 0)
  have g1 : ν.w 0*f (ν.pt 0)+ν.w 1*f (ν.pt 1) ≤ f (ν.pt 1) := hg _ (ν.pt_mem 1)
  have e0 : ν.w 0 = 1-ν.w 1 := by linarith
  rw [e0] at g0 g1
  show f (ν.pt 0) = f (ν.pt 1)
  apply le_antisymm <;> nlinarith

/-- **Simultaneous game.** Under high stakes and `V_det(1 - α_min) > C(α_min)` (which gives `V_det > c_min`), for both
tests and all large `N`: no pure-strategy equilibrium exists, and in every finitely supported mixed equilibrium the
monitoring level is not degenerate. If moreover `C(α_min) ≤ C(α)` on `[α_min, ᾱ]`, an equilibrium exists in which the
supervisor plays `α_min` with probability in `(0,1)` and `0` otherwise and the group mixes between two distances: at
the smaller one monitoring loses, at the larger one it pays, and the group is indifferent. -/
theorem supp_S11_2_ii_simultaneous (hαmin : 0 < αmin) (hαα : αmin ≤ αbar) (hαbar : αbar < 1/2) (hk : 0 < k) (hL : 0 < L)
    (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n) (hstake : k*d₀^2 < L*(1-αbar)) (hcmin : 0 < cmin)
    (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0) (hworth : C αmin < V*(1-αmin)) :
    cmin < V ∧ ∀ T ∈ ({P1meas, P2meas} : Set (ℝ → ℝ → ℝ)),
      (∀ᶠ N : ℕ in atTop, ¬ ∃ α ∈ insert 0 (Icc αmin αbar), ∃ d ∈ Icc 0 d₀,
        (∀ α' ∈ insert 0 (Icc αmin αbar), supPay T V C c n N α' d ≤ supPay T V C c n N α d) ∧
        (∀ d' ∈ Icc 0 d₀, traderLoss T k L d₀ c n N α d ≤ traderLoss T k L d₀ c n N α d')) ∧
      (∀ᶠ N : ℕ in atTop, ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
        (μ : Mixture ι (insert 0 (Icc αmin αbar))) (ν : Mixture κ (Icc 0 d₀)),
        IsMixedNash (insert 0 (Icc αmin αbar)) T k L d₀ c n V C N μ ν → ¬ ∃ α, ∀ i, 0 < μ.w i → μ.pt i = α) ∧
      ((∀ α ∈ Icc αmin αbar, C αmin ≤ C α) → ∀ᶠ N : ℕ in atTop,
        ∃ (μ : Mixture (Fin 2) (insert 0 (Icc αmin αbar))) (ν : Mixture (Fin 2) (Icc 0 d₀)),
          IsMixedNash (insert 0 (Icc αmin αbar)) T k L d₀ c n V C N μ ν ∧ μ.pt 0 = 0 ∧ μ.pt 1 = αmin ∧
          0 < μ.w 1 ∧ μ.w 1 < 1 ∧ 0 < ν.w 0 ∧ 0 < ν.w 1 ∧ ν.pt 0 < ν.pt 1 ∧
          supPay T V C c n N αmin (ν.pt 0) < 0 ∧ 0 < supPay T V C c n N αmin (ν.pt 1) ∧
          μ.exp (fun α => traderLoss T k L d₀ c n N α (ν.pt 0)) =
            μ.exp (fun α => traderLoss T k L d₀ c n N α (ν.pt 1))) := by
  have hC1 := hC αmin ⟨le_rfl, hαα⟩
  have hV : 0 < V := by
    by_contra h
    nlinarith [not_lt.mp h]
  refine ⟨by nlinarith, ?_⟩
  have hα2 : αmin < 1/2 := by linarith
  rintro T (rfl | rfl)
  · rw [P1meas_eq]
    refine ⟨gaussian_no_pure_equilibrium hαmin hαα hαbar hk hL hd₀ hc hn hstake hV.le hcmin hC hC0 hworth,
      oneSided_equilibrium_randomizes hαmin hαα hαbar hk hL hd₀ hc hn hstake hV.le hcmin hC hC0 hworth,
          fun hcheap => ?_⟩
    filter_upwards [oneSided_mixed_equilibrium hαmin hαα hαbar hk hL hd₀ hc hn hstake hcmin hC hC0 hworth hcheap,
      eventually_gt_atTop 0] with N ⟨μ, ν, h1, h2, h3, h4, h5, h6, h7, h8⟩ hN
    have hm : StrictMonoOn (P1 αmin) (Ici 0) := fun x _ y _ hxy => Phi_strictMono (sub_lt_sub_right hxy _)
    obtain ⟨s1, s2, s3⟩ := two_point_signs hαmin hV hc (by linarith) hC0 hm hN hαα h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨μ, ν, h1, h2, h3, h4, h5, h6, h7, h8, s1, s2, s3⟩
  · rw [P2meas_eq]
    refine ⟨twoSided_no_pure_equilibrium hαmin hαα hαbar hk hL hd₀ hc hn hstake hV.le hcmin hC hC0 hworth,
      twoSided_equilibrium_randomizes hαmin hαα hαbar hk hL hd₀ hc hn hstake hV.le hcmin hC hC0 hworth,
          fun hcheap => ?_⟩
    filter_upwards [twoSided_mixed_equilibrium hαmin hαα hαbar hk hL hd₀ hc hn hstake hcmin hC hC0 hworth hcheap,
      eventually_gt_atTop 0] with N ⟨μ, ν, h1, h2, h3, h4, h5, h6, h7, h8⟩ hN
    have hm : StrictMonoOn (P2 αmin) (Ici 0) := T2_strictMonoOn (zq_pos (by linarith) (by linarith))
    obtain ⟨s1, s2, s3⟩ := two_point_signs hαmin hV hc (by linarith) hC0 hm hN hαα h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨μ, ν, h1, h2, h3, h4, h5, h6, h7, h8, s1, s2, s3⟩

/-- **The jump cost.** The printed cost satisfies every hypothesis of the simultaneous game, and against the two-sided
test no equilibrium in finitely supported mixed strategies exists for large `N`. -/
theorem supp_S11_2_ii_jump {c₀ γ : ℝ} (hαmin : 0 < αmin) (hαα : αmin < αbar) (hαbar : αbar < 1/2) (hk : 0 < k)
    (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n) (hV : 0 < V) (_hc0 : 0 < c₀) (hγ : 0 < γ) (hworth : c₀+γ < V*(1-αmin)) :
    let Cj := jumpCost αmin c₀ γ (V*(1/stdPDF (zq (αmin/2))))
    Cj 0 = 0 ∧ (∀ α ∈ Icc αmin αbar, c₀ ≤ Cj α) ∧ Cj αmin = c₀+γ ∧ Cj αmin < V*(1-αmin) ∧
    (∀ α ∈ Ioc αmin αbar, Cj α = c₀+V/stdPDF (zq (αmin/2))*(α-αmin)) ∧
    ∀ᶠ N : ℕ in atTop, ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
      (μ : Mixture ι (insert 0 (Icc αmin αbar))) (ν : Mixture κ (Icc 0 d₀)),
      ¬ IsMixedNash (insert 0 (Icc αmin αbar)) P2meas k L d₀ c n V Cj N μ ν := by
  intro Cj
  have hK : 0 ≤ V*(1/stdPDF (zq (αmin/2))) := by have := stdPDF_pos (zq (αmin/2)); positivity
  refine ⟨jumpCost_zero _ _ _ _, jumpCost_ge hαmin hγ.le hK, jumpCost_min hαmin.ne', ?_, fun α hα => ?_,
    S11_2_ii_jump_counterexample hαmin hαα hαbar hk hd₀ hc hn hV hγ hworth⟩
  · show jumpCost _ _ _ _ _ < _; rw [jumpCost_min hαmin.ne']; exact hworth
  · show jumpCost _ _ _ _ _ = _
    rw [jumpCost_other (hαmin.trans hα.1).ne' hα.1.ne']; ring

end Endogenous

/-! ### Theorem S22.2 and Proposition T19.3 -/

section Crowding

variable {P : ℝ → ℝ} {α k L δ0 c N n Jbar ϖ ϖ2 : ℝ}

/-- The one-sided Gaussian test satisfies the hypotheses of Theorems S9.4 and S22.2 with the printed
`ϖ = √2φ(z_α)` and `J̄ = z_α²/2`, and the two-sided one those of the two-sided parts. -/
theorem gaussian_tests_qualify (h0 : 0 < α) (h1 : α < 1/2) :
    PowerCurve (Pd1 α) α ∧ 0 < Real.sqrt 2*stdPDF (zq α) ∧
    (∀ J, 0 ≤ J → Real.sqrt 2*stdPDF (zq α)*min (Real.sqrt J) (Real.sqrt (zq α^2/2)) ≤ Pd1 α J-α) ∧
    PowerCurve (Pd2 α) α ∧ 0 < beta2 α ∧ 0 < Jbar2 α ∧ ∀ J, 0 ≤ J → beta2 α*min J (Jbar2 α) ≤ Pd2 α J-α := by
  have h1' : α < 1 := by linarith
  exact ⟨⟨continuous_Pd1 α, fun J _ => Pd1_ge h0 h1' J, Pd1_zero h0 h1', fun J _ => oneSided_pinsker h0 h1' J⟩,
    mul_pos (by positivity) (stdPDF_pos _), fun J _ => oneSided_power_envelope h0 h1 J,
    ⟨continuous_Pd2 α, fun J _ => Pd2_ge h0 h1' J, Pd2_zero h0 h1', fun J _ => twoSided_pinsker h0 h1' J⟩,
    beta2_pos h0 h1', Jbar2_pos h0 h1', fun J hJ => twoSided_power_envelope h0 h1' hJ⟩

/-- **Theorem S22.2(ii).** The crowding bound for every `N`; for large `N` the information is at most of order
`N^{-2/(n-2)}` and the detection probability falls to `α`. -/
theorem supp_S22_2_ii (hP : PowerCurve P α) (hn : 2 < n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hϖ : 0 < ϖ)
    (hc : 0 < c) (henv : ∀ J, 0 ≤ J → ϖ*min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J-α)
    (hstakes : k*δ0^2 < L*ϖ*Real.sqrt Jbar) :
    (∀ N, 0 < N → ∀ δ, IsOptimalDistanceR P k L δ0 c N n δ → δ^(n-2) ≤ 4*k^2*δ0^2/(L^2*ϖ^2*c*N)) ∧
    (∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℝ in atTop, ∀ δ, IsOptimalDistanceR P k L δ0 c N n δ → c*N*δ^n ≤ b*N^(-(2/(n-2)))) ∧
    (∀ ε > 0, ∀ᶠ N : ℝ in atTop, ∀ δ, IsOptimalDistanceR P k L δ0 c N n δ → |P (c*N*δ^n)-α| < ε) := by
  obtain ⟨⟨a1, a2, b1, b2, -, -, -, hb2, h1⟩, h2, -⟩ := supp_S9_4_iii hP hn hk hδ0 hL hϖ hc henv hstakes
  exact ⟨fun N hN δ => supp_S9_4_ii hn hk hδ0 hL hϖ hc hN hP.zero henv hstakes,
    ⟨b2, hb2, h1.mono fun N hN δ hδ => (hN δ hδ).2.2.2⟩, fun ε hε => (h2 ε hε).mono fun N hN δ hδ => (hN δ hδ).2.1⟩

/-- **Theorem S22.2(ii), two-sided.** Under the two-sided power envelope and its stakes condition the optimal distance
is at most a constant times `N^{-1/(n-1)}`, at every `N`. -/
theorem supp_S22_2_ii_twoSided (hn : 2 < n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hϖ : 0 < ϖ2) (hc : 0 < c)
    (hP0 : P 0 = α) (henv : ∀ J, 0 ≤ J → ϖ2*min J Jbar ≤ P J-α) (hstakes : k*δ0^2 < L*ϖ2*Jbar) :
    ∀ N, 0 < N → ∀ δ, IsOptimalDistanceR P k L δ0 c N n δ →
      δ ≤ (2*k*δ0/(L*ϖ2*c))^(1/(n-1))*N^(-(1/(n-1))) := by
  intro N hN δ hopt
  have h1 := twoSided_crowding_real hn hk hδ0 hL hϖ hc hN hP0 henv hstakes hopt
  have hn1 : 0 < n-1 := by linarith
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hopt.1.1 _) h1 (show 0 ≤ 1/(n-1) by positivity)
  rwa [root_rpow hopt.1.1 hn1, show 2*k*δ0/(L*ϖ2*c*N) = 2*k*δ0/(L*ϖ2*c)/N by rw [div_div],
      scale_rpow (by positivity) hN]
    at h2

/-- **Theorem S22.2(iv).** Against the test of (ii) and the group's best response, every policy based on prices gains
strictly less than `V*` at every `N`, at most a constant times `N^{-1/(n-2)}` (`N^{-1/2}` at `n = 4`), and less than
`V* - F_A` once `N` is large, whenever an owner-linked record costs `F_A < V*`. `supp_S9_5_ii_twoSided` gives the
two-sided order. -/
theorem supp_S22_2_iv {X : Type*} [MeasurableSpace X] {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] (hn : 2 < n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hϖ : 0 < ϖ)
    (hc : 0 < c) (hP0 : P 0 = α) (henv : ∀ J, 0 ≤ J → ϖ*min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J-α)
    (hstakes : k*δ0^2 < L*ϖ*Real.sqrt Jbar) (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (hV : 0 < valueOfState W0 W1) :
    (∃ b : ℝ, ∀ N, 0 < N → ∀ δ, IsOptimalDistanceR P k L δ0 c N n δ → ∀ (P0 P1 : Measure X) [IsProbabilityMeasure P0]
      [IsProbabilityMeasure P1], klDiv P1 P0 ≤ ENNReal.ofReal (c*N*δ^n) → ∀ pol : X → Θ, Measurable pol →
      policyGain W0 W1 P0 P1 pol < valueOfState W0 W1 ∧ policyGain W0 W1 P0 P1 pol ≤ b*N^(-(1/(n-2)))) ∧
    (∀ FA < valueOfState W0 W1, ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N, N₀ ≤ N → ∀ δ, IsOptimalDistanceR P k L δ0 c N n δ →
      ∀ (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1],
      klDiv P1 P0 ≤ ENNReal.ofReal (c*N*δ^n) → ∀ pol : X → Θ, Measurable pol →
      policyGain W0 W1 P0 P1 pol < valueOfState W0 W1-FA) ∧
    -(1/((4:ℝ)-2)) = -(1/2) := by
  refine ⟨⟨valueOfState W0 W1*Real.sqrt (c*(4*k^2*δ0^2/(L^2*ϖ^2*c))^(n/(n-2))/2), ?_⟩, fun FA hFA =>
    recordvalue_iii_real_choice hn hk hδ0 hL hϖ hc hP0 henv hstakes W0 W1 hW0 hW1 hV hFA, by norm_num⟩
  intro N hN δ hopt P0 P1 _ _ hKL pol hpol
  obtain ⟨h1, h2⟩ := recordvalue_iii_real_strict hn hk hδ0 hL hϖ hc hN hP0 henv hstakes hopt W0 W1 hW0 hW1 P0 P1 hKL pol
    hpol hV
  rw [bound_order hn hk hδ0 hL hϖ hc hN, ← mul_assoc] at h2
  exact ⟨h1, h2⟩

/-- **Proposition T19.3.** In the setting of Theorem S22.2(ii), let the supervisor's payoff from monitoring be `v_c(δ₀
- δ*) + det - C` with `v_c > 0` and a nonnegative value of detection. If `C < v_cδ₀`, there is `N₀` such that for
every `N ≥ N₀` the payoff is positive at every optimal distance. Without monitoring the group's only optimal distance
is `δ₀` and the payoff is zero, so monitoring is the strictly better commitment. -/
theorem appendix_T19_3 {vc C : ℝ} (hn : 2 < n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hϖ : 0 < ϖ) (hc : 0 < c)
    (hP0 : P 0 = α) (henv : ∀ J, 0 ≤ J → ϖ*min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J-α)
    (hstakes : k*δ0^2 < L*ϖ*Real.sqrt Jbar) (hv : 0 < vc) (hC : C < vc*δ0) :
    (∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N, N₀ ≤ N → ∀ δ, IsOptimalDistanceR P k L δ0 c N n δ → ∀ det : ℝ, 0 ≤ det →
      0 < vc*(δ0-δ)+det-C) ∧
    ∀ N δ, IsOptimalDistanceR (fun _ => 0) k L δ0 c N n δ → δ = δ0 ∧ vc*(δ0-δ) = 0 := by
  constructor
  · have hn2 : 0 < n-2 := by linarith
    set B := 4*k^2*δ0^2/(L^2*ϖ^2*c) with hB
    have hB0 : 0 < B := by positivity
    set e := (vc*δ0-C)/(2*vc) with he
    have he0 : 0 < e := div_pos (by linarith) (by positivity)
    have hen : 0 < e^(n-2) := Real.rpow_pos_of_pos he0 _
    refine ⟨B/e^(n-2)+1, by positivity, fun N hN δ hopt det hdet => ?_⟩
    have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
    have h1 := supp_S9_4_ii hn hk hδ0 hL hϖ hc hN0 hP0 henv hstakes hopt
    rw [show 4*k^2*δ0^2/(L^2*ϖ^2*c*N) = B/N by rw [hB, div_div]] at h1
    have h2 : δ < e := by
      by_contra h
      have h3 := (Real.rpow_le_rpow he0.le (not_lt.mp h) hn2.le).trans h1
      rw [le_div_iff₀ hN0] at h3
      have h4 : N ≤ B/e^(n-2) := by rw [le_div_iff₀ hen]; linarith
      linarith
    have h5 : vc*e = (vc*δ0-C)/2 := by rw [he]; field_simp
    nlinarith [mul_lt_mul_of_pos_left h2 hv]
  · intro N δ hopt
    have h := (supp_S9_4_iv hk hδ0.le 0 δ).mp hopt
    exact ⟨h, by rw [h]; ring⟩

end Crowding

end Paper1Revision95C
