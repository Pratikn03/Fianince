import PublicationRevision55b
import PublicationRevision65

/-!
# Paper 1, revision 95c, part 3: Theorems S8.3 (`thm:rents`) and S8.4 (`thm:eqhalt`)

Revisions 55b, 56b and 65 prove the two theorems under two hypotheses the paper does not print. This file derives the
integrability of the noise in S8.3(i) from the existence of the expected profits, puts the exact order in S8.3(iii) into
one statement, proves the path bound of S8.4(ii) in the Euclidean norm as well, makes its `O(|d|³)` explicit, and shows
that the printed path bound fails without `λ‖k - k̂‖₁ < 1`.
-/

namespace Paper1Revision95C

open Matrix Finset MeasureTheory ProbabilityTheory Filter Topology

section Rents

open Paper1Revision56b

variable {T : ℕ}

theorem onesLower_det : (onesLower T).det = 1 := by
  have hlow : (onesLower T).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    rw [onesLower, ite_eq_right (not_le.2 hij')]
  rw [det_of_isLowerTriangular _ hlow]
  exact Finset.prod_eq_one fun i _ => by simp [onesLower]

theorem rentA_isUnit_det {lam : ℝ} (hlam : lam ≠ 0) (dk : ℕ → ℝ) : IsUnit (rentA T lam dk).det := by
  rw [rentA, det_mul, det_smul, onesLower_det, mul_one]
  refine IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hlam)) ?_
  rw [det_nonsing_inv, rentM_det, Ring.inverse_one]
  exact isUnit_one

/-- **Theorem S8.3(i).** The insider's expected profit from the schedule `x = bv` is `Σ₀(𝟏ᵀb - bᵀAb)`, and if `Q ≻ 0`
the schedule `b* = ½Q⁻¹𝟏` is optimal (the only optimal one if `Σ₀ > 0`) with value `(Σ₀/4)𝟏ᵀQ⁻¹𝟏`. The only
integrability assumed is that the expected profits exist. -/
theorem supp_S8_3_i {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (lam : ℝ) (hlam : 0 < lam)
    (k kh : ℕ → ℝ) (Sig0 : ℝ) (v : Ω → ℝ) (z : Ω → Fin T → ℝ) (s : (Fin T → ℝ) → Ω → Fin T → ℝ)
    (hv2 : MemLp v 2 P) (hmean : ∫ ω, v ω ∂P = 0) (hvar : ∫ ω, v ω^2 ∂P = Sig0)
    (hz : ∀ t, AEStronglyMeasurable (fun ω => z ω t) P) (hind : IndepFun v z P)
    (hs : ∀ b ω, IsDealerPath lam k kh (v ω • b) (z ω) (s b ω))
    (hprofit : ∀ b, Integrable (fun ω => insiderProfit (v ω) (v ω • b) (s b ω)) P) :
    (∀ b, ∫ ω, insiderProfit (v ω) (v ω • b) (s b ω) ∂P =
        Sig0*(onesVec T ⬝ᵥ b-b ⬝ᵥ (rentA T lam (k-kh) *ᵥ b))) ∧
    ((rentQ T lam (k-kh)).PosDef →
      let bs := (1/2:ℝ) • ((rentQ T lam (k-kh))⁻¹ *ᵥ onesVec T)
      (∀ b, ∫ ω, insiderProfit (v ω) (v ω • b) (s b ω) ∂P ≤
          ∫ ω, insiderProfit (v ω) (v ω • bs) (s bs ω) ∂P) ∧
      (0 < Sig0 → ∀ b, ∫ ω, insiderProfit (v ω) (v ω • b) (s b ω) ∂P =
          ∫ ω, insiderProfit (v ω) (v ω • bs) (s bs ω) ∂P → b = bs) ∧
      ∫ ω, insiderProfit (v ω) (v ω • bs) (s bs ω) ∂P =
        Sig0/4*(onesVec T ⬝ᵥ ((rentQ T lam (k-kh))⁻¹ *ᵥ onesVec T))) := by
  set A := rentA T lam (k-kh) with hA
  have hpt (b : Fin T → ℝ) (ω : Ω) : insiderProfit (v ω) (v ω • b) (s b ω) =
      v ω^2*(onesVec T ⬝ᵥ b-b ⬝ᵥ (A *ᵥ b))-v ω*((b ᵥ* A) ⬝ᵥ z ω) := by
    rw [insiderProfit_eq lam k kh b (z ω) (s b ω) (v ω) (hs b ω), ← hA, dotProduct_mulVec b A (z ω)]
  have hi2 (b : Fin T → ℝ) : Integrable (fun ω => v ω^2*(onesVec T ⬝ᵥ b-b ⬝ᵥ (A *ᵥ b))) P :=
    hv2.integrable_sq.mul_const _
  have hcross (b : Fin T → ℝ) : Integrable (fun ω => v ω*((b ᵥ* A) ⬝ᵥ z ω)) P := by
    refine ((hi2 b).sub (hprofit b)).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply, hpt]; ring
  have hvz (t : Fin T) : Integrable (fun ω => v ω*z ω t) P := by
    have h := hcross (Pi.single t 1 ᵥ* A⁻¹)
    rw [vecMul_vecMul, nonsing_inv_mul _ (rentA_isUnit_det hlam.ne' _), vecMul_one] at h
    simpa using h
  have hzero (t : Fin T) : ∫ ω, v ω*z ω t ∂P = 0 := by
    have h1 : IndepFun v (fun ω => z ω t) P := hind.comp measurable_id (measurable_pi_apply t)
    rw [h1.integral_fun_mul_eq_mul_integral hv2.aestronglyMeasurable (hz t), hmean, zero_mul]
  have hJ (b : Fin T → ℝ) : ∫ ω, insiderProfit (v ω) (v ω • b) (s b ω) ∂P = rentObjective T Sig0 lam (k-kh) b := by
    simp_rw [hpt]
    rw [integral_sub (hi2 b) (hcross b), integral_mul_const, hvar]
    have e (ω : Ω) : v ω*((b ᵥ* A) ⬝ᵥ z ω) = ∑ t, (b ᵥ* A) t*(v ω*z ω t) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    simp_rw [e]
    rw [integral_finsetSum _ fun t _ => (hvz t).const_mul _]
    simp_rw [integral_const_mul, hzero, mul_zero, Finset.sum_const_zero, sub_zero]
    rfl
  refine ⟨fun b => by rw [hJ b]; rfl, fun hQ => ?_⟩
  intro bs
  have hS0 : 0 ≤ Sig0 := by rw [← hvar]; exact integral_nonneg fun ω => sq_nonneg _
  rcases hS0.eq_or_lt with h0 | h0
  · refine ⟨fun b => ?_, fun h => absurd h (by rw [← h0]; exact lt_irrefl _), ?_⟩
    · rw [hJ, hJ]; simp [rentObjective, ← h0]
    · rw [hJ]; simp [rentObjective, ← h0]
  · obtain ⟨h1, h2, h3⟩ := rents_optimum lam Sig0 (k-kh) hQ h0
    refine ⟨fun b => ?_, fun _ b hb => ?_, ?_⟩
    · rw [hJ b, hJ bs]; exact h1 b
    · rw [hJ b, hJ bs] at hb; exact h2 b hb
    · rw [hJ bs, h3, rentValue]

/-- **Theorem S8.3(iii), one sign.** Let `T ≥ 2` and `Σ₀ > 0`. There are `ε₀, c, C > 0`, depending on `(T, Σ₀, λ)` only,
such that for every kernel error of one sign with `0 < ε ≤ ε₀` the rent is between `cε` and `Cε` in absolute value; the
insider gains if `Δk ≤ 0` and loses if `Δk ≥ 0`. -/
theorem supp_S8_3_iii_exact_order (T : ℕ) (Sig0 lam : ℝ) (hSig : 0 < Sig0) (hlam : 0 < lam) :
    ∃ e0 c C : ℝ, 0 < e0 ∧ 0 < c ∧ 0 < C ∧ ∀ dk : ℕ → ℝ, kernelErr T dk ≤ e0 →
      ((∀ m ∈ range (T-1), dk m ≤ 0) →
        c*kernelErr T dk ≤ rentValue T Sig0 lam dk-rentValue T Sig0 lam 0 ∧
        rentValue T Sig0 lam dk-rentValue T Sig0 lam 0 ≤ C*kernelErr T dk) ∧
      ((∀ m ∈ range (T-1), 0 ≤ dk m) →
        c*kernelErr T dk ≤ rentValue T Sig0 lam 0-rentValue T Sig0 lam dk ∧
        rentValue T Sig0 lam 0-rentValue T Sig0 lam dk ≤ C*kernelErr T dk) := by
  have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
  set c : ℝ := Sig0/(2*((T:ℝ)+1)^2) with hc
  set B : ℝ := Sig0*lam*(25*T+5)/4 with hB
  have hc0 : 0 < c := by positivity
  have hB0 : 0 < B := by positivity
  refine ⟨min (1/(lam*(4*T+1))) (c/B), c, 5/2*Sig0*T^2+1, lt_min (by positivity) (by positivity), hc0, by positivity,
    fun dk he => ?_⟩
  have hε0 : 0 ≤ kernelErr T dk := kernelErr_nonneg dk
  have h1 : lam*(4*T+1)*kernelErr T dk ≤ 1 := by
    have := he.trans (min_le_left _ _); rw [le_div_iff₀ (by positivity)] at this; linarith
  have h2 : B*kernelErr T dk ≤ c := by
    have := he.trans (min_le_right _ _); rw [le_div_iff₀ hB0] at this; linarith
  have hcond : lam*T*kernelErr T dk ≤ (1-lam*kernelErr T dk)/4 := by linarith
  obtain ⟨g1, g2⟩ := rents_exact_order Sig0 lam dk hSig.le hlam hcond
  have hup := rents_bound_of_err_le Sig0 lam dk hSig.le hlam _ le_rfl h1
  have e1 : Sig0*kernelErr T dk/((T:ℝ)+1)^2 = 2*(c*kernelErr T dk) := by rw [hc]; field_simp
  have e2 : Sig0*lam*(25*T+5)/4*kernelErr T dk^2 ≤ c*kernelErr T dk := by
    have := mul_le_mul_of_nonneg_right h2 hε0
    calc _ = B*kernelErr T dk*kernelErr T dk := by rw [hB]; ring
      _ ≤ _ := this
  rw [abs_le] at hup
  rw [e1] at g1 g2
  exact ⟨fun h => ⟨by linarith [g1 h], by linarith [hup.2]⟩, fun h => ⟨by linarith [g2 h], by linarith [hup.1]⟩⟩

end Rents

section Halt

open Paper1Revision55b

/-- The Gauss and Radau rules of Theorem `thm:eqinv`(iv): weights `W/2, W/2` at `±σ` with `σ² = 1/3`, and `W/4, 3W/4` at
`-1, 1/3`. **Theorem S8.4(i)**: the kernels agree at lags `0, 1, 2`; the gap at lag `m ≥ 3` and its sum over all lags
are bounded as printed. -/
theorem supp_S8_4_i (W c d σ : ℝ) (hW : 0 ≤ W) (hσ : σ^2 = 1/3) (hσ0 : 0 ≤ σ) (hρ : |c|+|d| < 1) :
    (∀ m ≤ 2, kG W c d σ m = kR W c d m) ∧
    (∀ m ≥ 3, |kG W c d σ m-kR W c d m| ≤ 2*W*(m.choose 3:ℝ)*|d|^3*(|c|+|d|)^(m-3)) ∧
    Summable (fun m => |kG W c d σ m-kR W c d m|) ∧
    ∑' m, |kG W c d σ m-kR W c d m| ≤ 2*W*|d|^3/(1-(|c|+|d|))^4 :=
  ⟨kernels_agree_low W c d σ hσ, fun m _ => kernel_gap_le_all W c d σ hW hσ hσ0 m,
    kernel_gap_tsum_le W c d σ hW hσ hσ0 hρ⟩

/-- **Theorem S8.4(ii), prices, in the Euclidean norm over dates.** The bound as printed, with
`λ‖k - k̂‖₁ < 1` in both economies. `eqhalt_ii_prices` is the same bound for the largest gap over dates. -/
theorem supp_S8_4_ii_prices_euclid {T : ℕ} (W c d σ lam : ℝ) (khat : ℕ → ℝ) (x z sG sR : Fin T → ℝ) (hlam : 0 ≤ lam)
    (hG : Paper1Revision56b.IsDealerPath lam (kG W c d σ) khat x z sG)
    (hR : Paper1Revision56b.IsDealerPath lam (kR W c d) khat x z sR)
    (hεG : lam*∑ m ∈ range (T-1), |kG W c d σ m-khat m| < 1) (hεR : lam*∑ m ∈ range (T-1), |kR W c d m-khat m| < 1) :
    Paper1Revision56b.nrm (Paper1Revision56b.pricePath sG-Paper1Revision56b.pricePath sR) ≤
      lam^2*T*(∑ m ∈ range (T-1), |kG W c d σ m-kR W c d m|)/
        ((1-lam*∑ m ∈ range (T-1), |kG W c d σ m-khat m|)*(1-lam*∑ m ∈ range (T-1), |kR W c d m-khat m|))*
        Paper1Revision56b.nrm (x+z) := by
  have hp (k : ℕ → ℝ) (s : Fin T → ℝ) (h : Paper1Revision56b.IsDealerPath lam k khat x z s) :
      Paper1Revision56b.pricePath s = Paper1Revision56b.rentA T lam (k-khat) *ᵥ (x+z) := by
    rw [Paper1Revision56b.isDealerPath_iff] at h
    rw [Paper1Revision56b.pricePath_eq, h, Paper1Revision56b.rentA, mulVec_smul, ← mulVec_mulVec, smul_mulVec]
  rw [hp _ _ hG, hp _ _ hR]
  set y := Paper1Revision56b.rentA T lam (kG W c d σ-khat) *ᵥ (x+z)-
    Paper1Revision56b.rentA T lam (kR W c d-khat) *ᵥ (x+z) with hy
  have h := Paper1Revision65.rentA_bilin_bound2 (T := T) lam (kG W c d σ-khat) (kR W c d-khat) hlam hεG hεR y (x+z)
  rw [← dotProduct_sub, ← hy, abs_of_nonneg (Paper1Revision56b.dot_self_nonneg y),
    ← Paper1Revision56b.nrm_mul_self] at h
  have e : Paper1Revision56b.kernelErr T (fun m => (kG W c d σ-khat) m-(kR W c d-khat) m) =
      ∑ m ∈ range (T-1), |kG W c d σ m-kR W c d m| := by
    unfold Paper1Revision56b.kernelErr
    exact Finset.sum_congr rfl fun m _ => by simp only [Pi.sub_apply]; congr 1; ring
  rw [e] at h
  rcases (Paper1Revision56b.nrm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]
    have d1 : 0 < 1-lam*∑ m ∈ range (T-1), |kG W c d σ m-khat m| := by linarith
    have d2 : 0 < 1-lam*∑ m ∈ range (T-1), |kR W c d m-khat m| := by linarith
    have := Paper1Revision56b.nrm_nonneg (x+z)
    positivity
  · refine le_of_mul_le_mul_left ?_ h0
    refine h.trans (le_of_eq ?_)
    simp only [Paper1Revision56b.kernelErr, Pi.sub_apply]
    ring

/-- **Theorem S8.4(ii), prices, the order in `d`.** Fix everything but the spacing, with `λ‖k⁰ - k̂‖₁ < 1` for the limit
kernel `k⁰_m = W c^m`. The price paths differ by at most `C|d|³‖x + z‖` for all small `d`. -/
theorem supp_S8_4_ii_prices_cubic (W c σ lam : ℝ) (khat : ℕ → ℝ) (T : ℕ) (hW : 0 ≤ W) (hσ : σ^2 = 1/3) (hσ0 : 0 ≤ σ)
    (hc : |c| < 1) (hlam : 0 ≤ lam) (h0 : lam*∑ m ∈ range (T-1), |W*c^m-khat m| < 1) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ d : ℝ, |d| < δ → ∀ (x z sG sR : ℕ → ℝ) (E : ℝ),
      IsDealerPath lam (kG W c d σ) khat x z T sG → IsDealerPath lam (kR W c d) khat x z T sR →
      (∀ t < T, |x t+z t| ≤ E) → ∀ t < T, |pricePath sG t-pricePath sR t| ≤ C*|d|^3*E := by
  set m0 : ℝ := 1-lam*∑ m ∈ range (T-1), |W*c^m-khat m| with hm0
  have hm : 0 < m0 := by linarith
  have hcG : Continuous fun d => 1-lam*∑ m ∈ range (T-1), |kG W c d σ m-khat m| := by unfold kG; fun_prop
  have hcR : Continuous fun d => 1-lam*∑ m ∈ range (T-1), |kR W c d m-khat m| := by unfold kR; fun_prop
  have eG : 1-lam*∑ m ∈ range (T-1), |kG W c 0 σ m-khat m| = m0 := by
    rw [hm0]; congr 3; funext m; unfold kG; ring_nf
  have eR : 1-lam*∑ m ∈ range (T-1), |kR W c 0 m-khat m| = m0 := by
    rw [hm0]; congr 3; funext m; unfold kR; ring_nf
  have h1 := hcG.continuousAt (x := 0) |>.eventually (lt_mem_nhds (a := m0/2) (by beta_reduce; rw [eG]; linarith))
  have h2 := hcR.continuousAt (x := 0) |>.eventually (lt_mem_nhds (a := m0/2) (by beta_reduce; rw [eR]; linarith))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  have hr : 0 < (1-|c|)/2 := by linarith
  refine ⟨lam^2*T*(2*W/((1-|c|)/2)^4)/(m0/2*(m0/2)), min δ ((1-|c|)/2), by positivity, lt_min hδ hr,
    fun d hd x z sG sR E hG hR hE t ht => ?_⟩
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE t ht)
  obtain ⟨b1, b2⟩ := hb (y := d) (by rw [Real.dist_eq, sub_zero]; exact hd.trans_le (min_le_left _ _))
  have hd2 : |d| < (1-|c|)/2 := hd.trans_le (min_le_right _ _)
  have b3 := (eqhalt_ii_prices W c d σ lam khat x z sG sR T E hW hσ hσ0 (by linarith) hlam hG hR hE (by linarith)
    (by linarith) t ht).2
  refine b3.trans ?_
  have e : lam^2*T*(2*W/((1-|c|)/2)^4)/(m0/2*(m0/2))*|d|^3*E =
      lam^2*T*(2*W*|d|^3/((1-|c|)/2)^4)*E/(m0/2*(m0/2)) := by ring
  rw [e]
  have hq : (1-|c|)/2 ≤ 1-(|c|+|d|) := by linarith
  refine div_le_div₀ (by positivity) ?_ (by positivity) (mul_le_mul b1.le b2.le (by positivity) (by linarith))
  gcongr

/-- **The printed path bound of S8.4(ii) needs `λ‖k - k̂‖₁ < 1`.** With `W = 1`, `c = 0`, `d = 1/2`, `λ = 1`, five dates
and a dealer whose kernel is off by `100` at lag `0`, a unit insider order at date `0` moves the date-`4` prices of the
two economies apart by `1/36`, and the printed right side is below `1/7000`. -/
theorem supp_S8_4_ii_counterexample :
    ∃ (W c d σ lam : ℝ) (khat x z sG sR : ℕ → ℝ) (T : ℕ), 0 < W ∧ σ^2 = 1/3 ∧ 0 ≤ σ ∧ |c|+|d| < 1 ∧ 0 < lam ∧
      IsDealerPath lam (kG W c d σ) khat x z T sG ∧ IsDealerPath lam (kR W c d) khat x z T sR ∧
      (∀ t, |x t+z t| ≤ 1) ∧ ∃ t < T,
      lam^2*T*(∑ m ∈ range (T-1), |kG W c d σ m-kR W c d m|)*1/
        ((1-lam*∑ m ∈ range (T-1), |kG W c d σ m-khat m|)*(1-lam*∑ m ∈ range (T-1), |kR W c d m-khat m|)) <
      |pricePath sG t-pricePath sR t| := by
  have hσ : (Real.sqrt (1/3))^2 = 1/3 := Real.sq_sqrt (by norm_num)
  set σ := Real.sqrt (1/3) with hσd
  have g0 : kG 1 0 (1/2) σ 0 = 1 := by unfold kG; norm_num
  have g1 : kG 1 0 (1/2) σ 1 = 0 := by unfold kG; ring
  have g2 : kG 1 0 (1/2) σ 2 = 1/12 := by unfold kG; linear_combination (1/4)*hσ
  have g3 : kG 1 0 (1/2) σ 3 = 0 := by unfold kG; ring
  have r0 : kR 1 0 (1/2) 0 = 1 := by unfold kR; norm_num
  have r1 : kR 1 0 (1/2) 1 = 0 := by unfold kR; norm_num
  have r2 : kR 1 0 (1/2) 2 = 1/12 := by unfold kR; norm_num
  have r3 : kR 1 0 (1/2) 3 = -1/36 := by unfold kR; norm_num
  let kh : ℕ → ℝ := fun m => if m = 0 then 101 else if m = 2 then 1/12 else 0
  let x : ℕ → ℝ := fun t => if t = 0 then 1 else 0
  let sG : ℕ → ℝ := fun t => (-100)^t
  let sR : ℕ → ℝ := fun t => if t = 4 then 100000000-1/36 else (-100)^t
  refine ⟨1, 0, 1/2, σ, 1, kh, x, fun _ => 0, sG, sR, 5, one_pos, hσ, Real.sqrt_nonneg _, by norm_num, one_pos, ?_, ?_,
    ?_, 4, by norm_num, ?_⟩
  · intro t ht
    interval_cases t <;> simp only [sum_range_succ, range_zero, sum_empty, g0, g1, g2, g3, kh, x, sG] <;> norm_num
  · intro t ht
    interval_cases t <;> simp only [sum_range_succ, range_zero, sum_empty, r0, r1, r2, r3, kh, x, sR] <;> norm_num
  · intro t; simp only [x]; split_ifs <;> norm_num
  · simp only [pricePath, sum_range_succ, range_zero, sum_empty, g0, g1, g2, g3, r0, r1, r2, r3, kh, sG, sR]
    norm_num [abs_of_pos, abs_of_neg]

/-- **Theorem S8.4(ii), the insider's values.** Under the condition of Theorem S8.3(ii) in both economies, `Q ≻ 0` in
both, `rentValue` is the value of the insider's problem, and the two values differ by at most the printed bound. -/
theorem supp_S8_4_ii_values {T : ℕ} (W c d σ lam Sig0 : ℝ) (khat : ℕ → ℝ) (hW : 0 ≤ W) (hσ : σ^2 = 1/3)
    (hσ0 : 0 ≤ σ) (hρ : |c|+|d| < 1) (hlam : 0 < lam) (hSig : 0 < Sig0)
    (hG : lam*T*Paper1Revision56b.kernelErr T (fun m => kG W c d σ m-khat m) ≤
      (1-lam*Paper1Revision56b.kernelErr T (fun m => kG W c d σ m-khat m))/4)
    (hR : lam*T*Paper1Revision56b.kernelErr T (fun m => kR W c d m-khat m) ≤
      (1-lam*Paper1Revision56b.kernelErr T (fun m => kR W c d m-khat m))/4) :
    IsGreatest (Set.range (Paper1Revision56b.rentObjective T Sig0 lam (fun m => kG W c d σ m-khat m)))
      (Paper1Revision56b.rentValue T Sig0 lam (fun m => kG W c d σ m-khat m)) ∧
    IsGreatest (Set.range (Paper1Revision56b.rentObjective T Sig0 lam (fun m => kR W c d m-khat m)))
      (Paper1Revision56b.rentValue T Sig0 lam (fun m => kR W c d m-khat m)) ∧
    |Paper1Revision56b.rentValue T Sig0 lam (fun m => kG W c d σ m-khat m)-
        Paper1Revision56b.rentValue T Sig0 lam (fun m => kR W c d m-khat m)| ≤
      8*Sig0*T^2*W*|d|^3/((1-(|c|+|d|))^4*(1-lam*Paper1Revision56b.kernelErr T (fun m => kG W c d σ m-khat m))*
        (1-lam*Paper1Revision56b.kernelErr T (fun m => kR W c d m-khat m))) := by
  obtain ⟨h1, h2, ⟨bG, h3, -⟩, ⟨bR, h4, -⟩, h5⟩ :=
    Paper1Revision65.eqhalt_ii_unconstrained (T := T) W c d σ lam Sig0 khat hW hσ hσ0 hρ hlam hSig hG hR
  refine ⟨⟨⟨bG, h3⟩, ?_⟩, ⟨⟨bR, h4⟩, ?_⟩, h5.trans (le_of_eq ?_)⟩
  · rintro _ ⟨b, rfl⟩; exact h1 b
  · rintro _ ⟨b, rfl⟩; exact h2 b
  · rw [mul_div_assoc', div_div, mul_assoc ((1-(|c|+|d|))^4)]; ring

/-- **Theorem S8.4(iii).** The Gauss weights tie and the group at `1/3` is the largest of the Radau pair; removing the
group at `c + dσ`, respectively at `c + d/3`, leaves the two printed kernels, whose gap at lag `0` is `W/4` for every
spacing. With the same dealer rule a unit order at date `0` then moves the date-`1` prices apart by `λ²W/4`, and the
budgets `∑ k_m` differ by at least `2W/(25(1-c))` when `|d| ≤ (1-c)/4`. -/
theorem supp_S8_4_iii (W c d σ lam : ℝ) (khat : ℕ → ℝ) (hW : 0 < W) (hσ : σ^2 = 1/3) (hσ0 : 0 ≤ σ)
    (hρ : |c|+|d| < 1) :
    W/4 < 3*W/4 ∧
    (∀ m, kG W c d σ m-W/2*(c+d*σ)^m = W/2*(c-d*σ)^m) ∧ (∀ m, kR W c d m-3*W/4*(c+d*(1/3))^m = W/4*(c-d)^m) ∧
    W/2*(c-d*σ)^0-W/4*(c-d)^0 = W/4 ∧
    (∀ sG sR : ℕ → ℝ,
      IsDealerPath lam (fun m => W/2*(c-d*σ)^m) khat (fun t => if t = 0 then 1 else 0) (fun _ => 0) 2 sG →
      IsDealerPath lam (fun m => W/4*(c-d)^m) khat (fun t => if t = 0 then 1 else 0) (fun _ => 0) 2 sR →
      pricePath sG 1-pricePath sR 1 = lam^2*(W/4)) ∧
    (|d| ≤ (1-c)/4 → 2*W/(25*(1-c)) ≤ ∑' m, W/2*(c-d*σ)^m-∑' m, W/4*(c-d)^m) := by
  have hσ1 : σ ≤ 1 := by nlinarith
  obtain ⟨h1, h2, h3, h4⟩ := eqhalt_iii_budgets W c d σ hW hσ0 hσ1 hρ
  refine ⟨by linarith, fun m => ?_, fun m => ?_, h3, eqhalt_iii_response W c d σ lam khat, fun h => ?_⟩
  · unfold kG; rw [show c+d*(-σ) = c-d*σ by ring]; ring
  · unfold kR; rw [show c+d*(-1) = c-d by ring]; ring
  · rw [h1.tsum_eq, h2.tsum_eq]; exact h4 h

end Halt

end Paper1Revision95C
