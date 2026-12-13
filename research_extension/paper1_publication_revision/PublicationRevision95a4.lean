import PublicationRevision95a3

/-!
# Paper 1, Revision 95a4: Theorem 6.1(i)-(ii) as printed

`hard_pair_exists` gives the pair: the `K`-point Gauss and Gauss-Radau rules, which are unique (`GaussRule.eq`,
`RadauRule.eq`), so "the same pair" in parts (i) and (ii), and in the supplement, is a statement about these two rules.
The economies have merged weights `W ω_i` and memory rates `r_c + Δ s_i`. The order of the quantifiers is: `K`; then
`(a, κ, W, r_c)` and the margin `m`; then the constants; then `Δ`, the noise variance, the processes and the number of
observations.
-/

open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95A

universe u v

open Paper1Revision27 Paper1Revision31 Paper1Revision40 Paper1Revision41 Paper1Revision82 Paper1Revision84
  Paper1Revision85 Paper1Revision86 CurrentMM

/-- **The hard pair of every `K ≥ 2`.** -/
theorem hard_pair_exists (K : ℕ) (hK : 2 ≤ K) :
    ∃ sG ωG sR ωR : Fin K → ℝ, GaussRule K sG ωG ∧ RadauRule K sR ωR ∧ StrictMono sG ∧ StrictMono sR ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧ (∀ i, 0 < ωG i) ∧ (∀ i, 0 < ωR i) ∧ ∑ i, ωG i = 1 ∧ ∑ i, ωR i = 1 := by
  obtain ⟨s, ω, h, -⟩ := gauss_exists K hK
  obtain ⟨s', ω', h', -⟩ := radau_exists K hK
  obtain ⟨-, h1, h2, h3⟩ := h.facts hK
  obtain ⟨-, h4, -, h5, h6, -⟩ := h'.facts hK
  exact ⟨s, ω, s', ω', h, h', h.mono, h'.mono, h1, h4, h2, h5, h3, h6⟩

variable {K : ℕ}

theorem rules_match (hK : 1 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR) (j : ℕ)
    (hj : j < 2*K-1) : ∑ i, ωG i*sG i^j = ∑ i, ωR i*sR i^j := (appendix_T2_1_gap hK hG hR).1 j (by omega)

/-- Equal moments of the rules are equal moments of the merged measures `M = ∑ W ω_i δ_{r_c + Δ s_i}`. -/
theorem merged_moments (hK : 1 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    (W rc Δ : ℝ) :
    (∀ j ≤ 2*K-2, ∑ i, W*ωG i*(rc+Δ*sG i)^j = ∑ i, W*ωR i*(rc+Δ*sR i)^j) ∧
    ∑ i, W*ωG i*(rc+Δ*sG i)^(2*K-1)-∑ i, W*ωR i*(rc+Δ*sR i)^(2*K-1) = W*momentGap K*Δ^(2*K-1) := by
  refine ⟨fun j hj => window_low (2*K-1) (rules_match hK hG hR) j (by omega), ?_⟩
  have h := window_lead (W := W) (rc := rc) (Δ := Δ) (2*K-1) (rules_match hK hG hR)
  rw [(appendix_T2_1_gap hK hG hR).2] at h
  exact h

/-- **Theorem 6.1(i), passive price observation.** For the Gauss and Gauss-Radau economies of every `K ≥ 2`: memory
rates in `r_c + Δ[-1, 1] ⊂ (0, 1)`, positive weights of total `W`, equal moments of order `0, …, 2K - 2`. For every
record of two stationary solutions of the closed loop driven by i.i.d. `N(0, σ)` news (`σ` is the variance) the
divergence per observation converges, in both directions, to a rate between `c Δ^{4K-2}` (for `Δ ≤ δ`) and `C Δ^{4K-2}`;
the divergence of `n` observations is at most `C n Δ^{4K-2}`; and a test with both errors at most `1/4` has `n ≥ c
Δ^{-(4K-2)}`. The constants do not depend on `Δ`, on the news variance or on `n`. -/
theorem main_6_1_i (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    (a κ W rc m : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hm : 0 < m) :
    ∃ c > 0, ∃ C > 0, ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → 0 < rc-Δ → rc+Δ < 1 → a+κ*(W/(1-rc-Δ)) ≤ 1-m →
      (∀ i, rc+Δ*sG i ∈ Icc (rc-Δ) (rc+Δ)) ∧ (∀ i, rc+Δ*sR i ∈ Icc (rc-Δ) (rc+Δ)) ∧
      (∀ i, 0 < W*ωG i) ∧ (∀ i, 0 < W*ωR i) ∧ ∑ i, W*ωG i = W ∧ ∑ i, W*ωR i = W ∧
      (∀ j ≤ 2*K-2, ∑ i, W*ωG i*(rc+Δ*sG i)^j = ∑ i, W*ωR i*(rc+Δ*sR i)^j) ∧
      ∀ (σ : ℝ≥0), 0 < σ → ∀ {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
        (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (x : ℤ → Ω → ℝ) (x' : ℤ → Ω' → ℝ)
            (o o' : ℤ),
        PassiveEconomy P Finset.univ (fun i => W*ωG i) (fun i => rc+Δ*sG i) a κ σ x →
        PassiveEconomy P' Finset.univ (fun i => W*ωR i) (fun i => rc+Δ*sR i) a κ σ x' →
        (∃ I I', Tendsto (fun n : ℕ => (klDiv (P.map (errorRecord x n o)) (P'.map (errorRecord x' n o'))).toReal/(n:ℝ))
            atTop (𝓝 I) ∧
          Tendsto (fun n : ℕ => (klDiv (P'.map (errorRecord x' n o')) (P.map (errorRecord x n o))).toReal/(n:ℝ))
            atTop (𝓝 I') ∧
          I ≤ C*Δ^(4*K-2) ∧ I' ≤ C*Δ^(4*K-2) ∧ (Δ ≤ δ → c*Δ^(4*K-2) ≤ I ∧ c*Δ^(4*K-2) ≤ I')) ∧
        (∀ n : ℕ, klDiv (P.map (errorRecord x n o)) (P'.map (errorRecord x' n o')) ≤ ENNReal.ofReal (C*n*Δ^(4*K-2)) ∧
          klDiv (P'.map (errorRecord x' n o')) (P.map (errorRecord x n o)) ≤ ENNReal.ofReal (C*n*Δ^(4*K-2))) ∧
        ∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A → P.real {ω | errorRecord x n o ω ∈ A} ≤ 1/4 →
          P'.real {ω | errorRecord x' n o' ω ∉ A} ≤ 1/4 → c*(Δ^(4*K-2))⁻¹ ≤ n := by
  have hK1 : 1 ≤ K := by omega
  set J := 2*K-1 with hJ
  have h2J : 2*J = 4*K-2 := by omega
  have hmom := rules_match hK1 hG hR
  have hgap := (appendix_T2_1_gap hK1 hG hR).2
  have hg := momentGap_pos hK1
  have hCpos := klConst_pos hκ hW hm J
  obtain ⟨-, -, gp, gs⟩ := hG.facts hK
  obtain ⟨-, -, -, rp, rs, -⟩ := hR.facts hK
  have uG := hG.unit hK
  have uR := hR.unit hK
  refine ⟨min (m^2/64*(κ*(W*momentGap K))^2) (1/2/klConst κ W m J), by positivity, klConst κ W m J, hCpos,
    klThreshold κ W m (momentGap K) J, lt_min one_pos (by positivity), fun Δ hΔ hlo h1 hS => ?_⟩
  have h0 : Δ ≤ rc := by linarith
  have hmem {s : Fin K → ℝ} (hs : ∀ i, |s i| ≤ 1) (i : Fin K) : rc+Δ*s i ∈ Icc (rc-Δ) (rc+Δ) := by
    obtain ⟨h3, h4⟩ := abs_le.mp (hs i)
    constructor <;> nlinarith
  refine ⟨hmem uG.node, hmem uR.node, fun i => mul_pos hW (gp i), fun i => mul_pos hW (rp i),
    by rw [← Finset.mul_sum, gs, mul_one], by rw [← Finset.mul_sum, rs, mul_one], (merged_moments hK1 hG hR W rc Δ).1,
        ?_⟩
  intro σ hσ Ω Ω' _ _ P P' _ _ x x' o o' hx hx'
  obtain ⟨⟨I, i1, i2, i3⟩, i4, i5⟩ := window_passive uG uR J (by omega) hmom ha hκ hW hm hΔ h0 h1 hS hσ P P' hx hx' o o'
  obtain ⟨⟨I', j1, j2, j3⟩, j4, -⟩ := window_passive uR uG J (by omega) (fun j hj => (hmom j hj).symm)
      ha hκ hW hm hΔ h0 h1
    hS hσ P' P hx' hx o' o
  rw [hgap] at i3
  rw [show ∑ i, ωR i*sR i^J-∑ i, ωG i*sG i^J = -momentGap K by rw [← hgap]; ring] at j3
  have e1 : (κ*(W*-momentGap K))^2 = (κ*(W*momentGap K))^2 := by ring
  have e2 : klThreshold κ W m (-momentGap K) J = klThreshold κ W m (momentGap K) J := by
    unfold klThreshold; rw [abs_neg]
  rw [e1, e2] at j3
  rw [h2J] at i2 i3 i4 i5 j2 j3 j4
  have hD : 0 < Δ^(4*K-2) := pow_pos hΔ _
  refine ⟨⟨I, I', i1, j1, i2, j2, fun hs => ⟨?_, ?_⟩⟩, fun n => ⟨i4 n, j4 n⟩, fun n A hA hP hP' => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hD.le).trans (i3 hs)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hD.le).trans (j3 hs)
  · refine le_trans ?_ (i5 n (1/4) (1/4) (by norm_num) A hA hP hP')
    refine mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (le_of_eq ?_)) (by positivity)
    norm_num

/-- The responses and the reset records of the pair at one spacing, with explicit constants; only the budgets of the two
economies enter. -/
theorem reset_pair (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    {a κ W rc m Δ : ℝ} (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hm : 0 < m) (hΔ : 0 < Δ) (hlo : 0 < rc-Δ)
    (h1 : rc+Δ < 1) (hwm : κ*W ≤ 1-(rc+Δ)) (hb₁ : a+κ*∑ i, W*ωG i/(1-(rc+Δ*sG i)) ≤ 1-m)
    (hb₂ : a+κ*∑ i, W*ωR i/(1-(rc+Δ*sR i)) ≤ 1-m) :
    let c := min (κ^2*(W*momentGap K)) (1/respConst κ W m (2*K-1)^2)
    let C := respConst κ W m (2*K-1)
    let υG := resetResponse a κ (fun i => W*ωG i) fun i => rc+Δ*sG i
    let υR := resetResponse a κ (fun i => W*ωR i) fun i => rc+Δ*sR i
    (∀ t ≤ 2*K-1, υG t = υR t) ∧ υG (2*K)-υR (2*K) = κ^2*(W*momentGap K)*Δ^(2*K-1) ∧
    (∀ T, Real.sqrt (∑ t ∈ Finset.range T, (υG t-υR t)^2) ≤ C*Δ^(2*K-1)) ∧
    (∀ T, 2*K+1 ≤ T → c*Δ^(2*K-1) ≤ Real.sqrt (∑ t ∈ Finset.range T, (υG t-υR t)^2)) ∧
    Summable (fun t => (υG t-υR t)^2) ∧ Real.sqrt (∑' t, (υG t-υR t)^2) ≤ C*Δ^(2*K-1) ∧
    c*Δ^(2*K-1) ≤ Real.sqrt (∑' t, (υG t-υR t)^2) ∧
    ∀ (N : ℕ) (T : ℕ∞) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ), MeasurableSet A →
      (resetRecord N T υG v).real A ≤ 1/4 → (resetRecord N T υR v).real Aᶜ ≤ 1/4 → c*v*(Δ^(4*K-2))⁻¹ ≤ N := by
  have hK1 : 1 ≤ K := by omega
  set J := 2*K-1 with hJ
  have h2J : 2*J = 4*K-2 := by omega
  have hJ1 : J+1 = 2*K := by omega
  have hmom := rules_match hK1 hG hR
  have hgap := (appendix_T2_1_gap hK1 hG hR).2
  have hg := momentGap_pos hK1
  have hCpos := respConst_pos hκ hW hm J
  intro c C υG υR
  obtain ⟨g1, g2, -, g4, g5⟩ := window_reset_budget (hG.unit hK) (hR.unit hK) J hmom ha hκ hW hm hΔ (by linarith)
    h1 hwm hb₁ hb₂
  rw [hgap, hJ1] at g2
  have hDJ : 0 < Δ^J := pow_pos hΔ _
  have hsum : Summable fun t => (υG t-υR t)^2 := summable_of_sum_range_le (fun _ => sq_nonneg _) g4
  have hone : (c : ℝ) → c ≤ κ^2*(W*momentGap K) → c*Δ^J ≤ |υG (2*K)-υR (2*K)| := fun c hc => by
    rw [g2, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_right hc hDJ.le
  refine ⟨g1, g2, fun T => ?_, fun T hT => ?_, hsum, ?_, ?_, fun N T v hv A hA e1 e2 => ?_⟩
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, g4 T⟩
  · refine (hone _ (min_le_left _ _)).trans (Real.abs_le_sqrt ?_)
    exact Finset.single_le_sum (f := fun t => (υG t-υR t)^2) (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) g4⟩
  · exact (hone _ (min_le_left _ _)).trans (Real.abs_le_sqrt (hsum.le_tsum (2*K) fun _ _ => sq_nonneg _))
  · refine le_trans ?_ (g5 N T v hv (1/4) (1/4) (by norm_num) A hA e1 e2)
    rw [h2J]
    have hv' : (0:ℝ) ≤ v := v.2
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (le_of_eq ?_)) hv')
      (by positivity)
    norm_num

/-- **Theorem 6.1(ii), active probing is no cheaper.** The impulse responses `υ` of the same pair agree through lag
`2K - 1`; at lag `2K` they differ by exactly `κ² W g_K Δ^{2K-1}`; over every horizon their `ℓ²` distance is at most
`C Δ^{2K-1}`, and at least `c Δ^{2K-1}` when the lag `2K` is among the recorded ones. From `N` independent reset
experiments of any depth `T`, `T = ∞` included, with `N(0, v)` errors (`v` is the variance), a test with both errors at
most `1/4` has `N ≥ c v Δ^{-(4K-2)}`. -/
theorem main_6_1_ii (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    (a κ W rc m : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hm : 0 < m) :
    ∃ c > 0, ∃ C > 0, ∀ Δ : ℝ, 0 < Δ → 0 < rc-Δ → rc+Δ < 1 → a+κ*(W/(1-rc-Δ)) ≤ 1-m →
      let υG := resetResponse a κ (fun i => W*ωG i) fun i => rc+Δ*sG i
      let υR := resetResponse a κ (fun i => W*ωR i) fun i => rc+Δ*sR i
      (∀ t ≤ 2*K-1, υG t = υR t) ∧ υG (2*K)-υR (2*K) = κ^2*(W*momentGap K)*Δ^(2*K-1) ∧
      (∀ T, Real.sqrt (∑ t ∈ Finset.range T, (υG t-υR t)^2) ≤ C*Δ^(2*K-1)) ∧
      (∀ T, 2*K+1 ≤ T → c*Δ^(2*K-1) ≤ Real.sqrt (∑ t ∈ Finset.range T, (υG t-υR t)^2)) ∧
      Summable (fun t => (υG t-υR t)^2) ∧ Real.sqrt (∑' t, (υG t-υR t)^2) ≤ C*Δ^(2*K-1) ∧
      c*Δ^(2*K-1) ≤ Real.sqrt (∑' t, (υG t-υR t)^2) ∧
      ∀ (N : ℕ) (T : ℕ∞) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ), MeasurableSet A →
        (resetRecord N T υG v).real A ≤ 1/4 → (resetRecord N T υR v).real Aᶜ ≤ 1/4 → c*v*(Δ^(4*K-2))⁻¹ ≤ N := by
  have hCpos := respConst_pos hκ hW hm (2*K-1)
  have hg := momentGap_pos (by omega : 1 ≤ K)
  refine ⟨min (κ^2*(W*momentGap K)) (1/respConst κ W m (2*K-1)^2), by positivity, respConst κ W m (2*K-1), hCpos,
    fun Δ hΔ hlo h1 hS => ?_⟩
  exact reset_pair hK hG hR ha hκ hW hm hΔ hlo h1 (window_margin ha hm h1 hS)
    (window_class hκ hW hΔ (by linarith) h1 hS (hG.unit hK)).2.2 (window_class hκ hW hΔ (by linarith)
        h1 hS (hR.unit hK)).2.2

/-- The hypotheses of both parts can be met together: one example of persistence, impact, total weight, center and
margin. -/
theorem hypotheses_met : ∃ a κ W rc m : ℝ, 0 ≤ a ∧ 0 < κ ∧ 0 < W ∧ 0 < m ∧
    ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1/4 → 0 < rc-Δ ∧ rc+Δ < 1 ∧ a+κ*(W/(1-rc-Δ)) ≤ 1-m := by
  refine ⟨3/10, 1/2, 1/5, 1/2, 3/10, by norm_num, by norm_num, by norm_num, by norm_num, fun Δ h1 h2 =>
    ⟨by linarith, by linarith, ?_⟩⟩
  have h3 : (1/5:ℝ)/(1-1/2-Δ) ≤ 4/5 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

end Paper1Revision95A
