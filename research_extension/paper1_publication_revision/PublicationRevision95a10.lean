import PublicationRevision86d
import PublicationRevision95a9

/-!
# Paper 1, Revision 95a10: Supplement Theorem S4.1 and the minimax rate of Theorem S4.2

* `W1`: the Wasserstein distance of order one, in its dual form, between finite measures on the line.
* `supp_S4_1`: the hard pair, the size of the response gap and the number of reset experiments needed by every estimator
  of the weights and by every estimator of the merged measure, for depth `T ≥ 2K + 1`, `T = ∞` included.
* `supp_S4_2_minimax`: on a class that contains the pair, the smallest number of experiments is of order `σ²
  Δ^{-(4K-2)}`.
-/

open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95A

open Paper1Revision40 Paper1Revision41 Paper1Revision48 CurrentMM

section Wasserstein

/-- Wasserstein distance of order one by its dual: the supremum of `∫ f dμ - ∫ f dν` over `1`-Lipschitz `f`. -/
noncomputable def W1 (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨆ (f : ℝ → ℝ) (_ : LipschitzWith 1 f), ENNReal.ofReal (∫ x, f x ∂μ-∫ x, f x ∂ν)

theorem W1_symm (μ ν : Measure ℝ) : W1 μ ν = W1 ν μ := by
  have h (μ ν : Measure ℝ) : W1 μ ν ≤ W1 ν μ := by
    refine iSup₂_le fun f hf => ?_
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (g : ℝ → ℝ) (_ : LipschitzWith 1 g) =>
      ENNReal.ofReal (∫ x, g x ∂ν-∫ x, g x ∂μ)) (fun x => -f x) hf.neg)
    simp only [integral_neg]; congr 1; ring
  exact le_antisymm (h μ ν) (h ν μ)

theorem W1_triangle (μ ν ρ : Measure ℝ) : W1 μ ρ ≤ W1 μ ν+W1 ν ρ := by
  refine iSup₂_le fun f hf => ?_
  rw [show ∫ x, f x ∂μ-∫ x, f x ∂ρ = (∫ x, f x ∂μ-∫ x, f x ∂ν)+(∫ x, f x ∂ν-∫ x, f x ∂ρ) by ring]
  exact ENNReal.ofReal_add_le.trans (add_le_add
    (le_iSup₂ (f := fun (g : ℝ → ℝ) (_ : LipschitzWith 1 g) => ENNReal.ofReal (∫ x, g x ∂μ-∫ x, g x ∂ν)) f hf)
    (le_iSup₂ (f := fun (g : ℝ → ℝ) (_ : LipschitzWith 1 g) => ENNReal.ofReal (∫ x, g x ∂ν-∫ x, g x ∂ρ)) f hf))

/-- The measure `∑ w_i δ_{r_i}`; for an economy this is the merged measure. -/
noncomputable def atomMeasure {K : ℕ} (w r : Fin K → ℝ) : Measure ℝ := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (r i)

theorem atomMeasure_integral {K : ℕ} (w r : Fin K → ℝ) (hw : ∀ i, 0 ≤ w i) (f : ℝ → ℝ) :
    ∫ x, f x ∂(atomMeasure w r) = ∑ i, w i*f (r i) := by
  unfold atomMeasure
  rw [integral_finsetSum_measure fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]

variable {K : ℕ} {s₁ ω₁ s₂ ω₂ : Fin K → ℝ}

/-- Two rules are at finite distance. -/
theorem W1_rules_le (h₁ : UnitRule s₁ ω₁) (h₂ : UnitRule s₂ ω₂) : W1 (atomMeasure ω₁ s₁) (atomMeasure ω₂ s₂) ≤ 2 := by
  refine iSup₂_le fun f hf => ?_
  rw [atomMeasure_integral _ _ h₁.weight, atomMeasure_integral _ _ h₂.weight, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb {s ω : Fin K → ℝ} (h : UnitRule s ω) : |∑ i, ω i*f (s i)-f 0| ≤ 1 := by
    have e : ∑ i, ω i*f (s i)-f 0 = ∑ i, ω i*(f (s i)-f 0) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.mass, one_mul]
    rw [e]
    calc _ ≤ ∑ i, |ω i*(f (s i)-f 0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ω i := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (h.weight i)]
          have := hf.dist_le_mul (s i) 0
          rw [Real.dist_eq, Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] at this
          exact mul_le_of_le_one_right (h.weight i) (this.trans (h.node i))
      _ = 1 := h.mass
  have h3 := abs_le.mp (hb h₁)
  have h4 := abs_le.mp (hb h₂)
  linarith [h3.2, h4.1]

/-- The distance of two rules is at least their moment gap of order `n` divided by `n`. -/
theorem W1_rules_ge (h₁ : UnitRule s₁ ω₁) (h₂ : UnitRule s₂ ω₂) (n : ℕ) (hn : 1 ≤ n) :
    ENNReal.ofReal ((∑ i, ω₁ i*s₁ i^n-∑ i, ω₂ i*s₂ i^n)/n) ≤ W1 (atomMeasure ω₁ s₁) (atomMeasure ω₂ s₂) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let p : ℝ → ℝ := fun x => max (-1) (min 1 x)
  have hp1 (x : ℝ) : |p x| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hpL : LipschitzWith 1 p := (LipschitzWith.id.const_min 1).const_max (-1)
  let f : ℝ → ℝ := fun x => p x^n/n
  have hf : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hpL.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1 ⊢
    have h2 : |p x^n-p y^n| ≤ |p x-p y| * n*max |p x| |p y|^(n-1) := abs_pow_sub_pow_le _ _ _
    have h3 : max |p x| |p y|^(n-1) ≤ 1 := pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le (hp1 x) (hp1 y))
    simp only [f]
    rw [← sub_div, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    calc _ ≤ |p x-p y| * n*max |p x| |p y|^(n-1) := h2
      _ ≤ |p x-p y| * n*1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ |x-y| * n := by rw [mul_one]; exact mul_le_mul_of_nonneg_right h1 hn'.le
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (g : ℝ → ℝ) (_ : LipschitzWith 1 g) =>
    ENNReal.ofReal (∫ x, g x ∂(atomMeasure ω₁ s₁)-∫ x, g x ∂(atomMeasure ω₂ s₂))) f hf)
  have hps {s ω : Fin K → ℝ} (h : UnitRule s ω) : ∑ i, ω i*f (s i) = (∑ i, ω i*s i^n)/n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : p (s i) = s i := by
      obtain ⟨h3, h4⟩ := abs_le.mp (h.node i)
      simp only [p, min_eq_right h4, max_eq_right h3]
    simp only [f, this]; ring
  rw [atomMeasure_integral _ _ h₁.weight, atomMeasure_integral _ _ h₂.weight, hps h₁, hps h₂, sub_div]

/-- Distances scale with the mass `W` and the spacing `Δ`. -/
theorem W1_scale (h₁ : UnitRule s₁ ω₁) (h₂ : UnitRule s₂ ω₂) {W rc Δ : ℝ} (hW : 0 < W) (hΔ : 0 < Δ) :
    W1 (atomMeasure (fun i => W*ω₁ i) fun i => rc+Δ*s₁ i) (atomMeasure (fun i => W*ω₂ i) fun i => rc+Δ*s₂ i) =
      ENNReal.ofReal (W*Δ)*W1 (atomMeasure ω₁ s₁) (atomMeasure ω₂ s₂) := by
  have hW₁ (i : Fin K) : 0 ≤ W*ω₁ i := mul_nonneg hW.le (h₁.weight i)
  have hW₂ (i : Fin K) : 0 ≤ W*ω₂ i := mul_nonneg hW.le (h₂.weight i)
  apply le_antisymm
  · refine iSup₂_le fun f hf => ?_
    let g : ℝ → ℝ := fun x => Δ⁻¹*f (rc+Δ*x)
    have hg : LipschitzWith 1 g := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have h := hf.dist_le_mul (rc+Δ*x) (rc+Δ*y)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h ⊢
      simp only [g]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hΔ), inv_mul_le_iff₀ hΔ]
      refine h.trans (le_of_eq ?_)
      rw [show rc+Δ*x-(rc+Δ*y) = Δ*(x-y) by ring, abs_mul, abs_of_pos hΔ]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (le_iSup₂ (f := fun (g : ℝ → ℝ) (_ : LipschitzWith 1 g) =>
      ENNReal.ofReal (∫ x, g x ∂(atomMeasure ω₁ s₁)-∫ x, g x ∂(atomMeasure ω₂ s₂))) g hg) _)
    rw [← ENNReal.ofReal_mul (by positivity), atomMeasure_integral _ _ hW₁, atomMeasure_integral _ _ hW₂,
      atomMeasure_integral _ _ h₁.weight, atomMeasure_integral _ _ h₂.weight]
    congr 1
    simp only [g, mul_sub, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> field_simp
  · unfold W1
    simp only [ENNReal.mul_iSup]
    refine iSup₂_le fun g hg => ?_
    let f : ℝ → ℝ := fun x => Δ*g ((x-rc)/Δ)
    have hf : LipschitzWith 1 f := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have h := hg.dist_le_mul ((x-rc)/Δ) ((y-rc)/Δ)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h ⊢
      simp only [f]
      rw [← mul_sub, abs_mul, abs_of_pos hΔ]
      calc Δ*|g ((x-rc)/Δ)-g ((y-rc)/Δ)| ≤ Δ*|(x-rc)/Δ-(y-rc)/Δ| := mul_le_mul_of_nonneg_left h hΔ.le
        _ = |x-y| := by rw [← sub_div, abs_div, abs_of_pos hΔ]; field_simp; congr 1; ring
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (g : ℝ → ℝ) (_ : LipschitzWith 1 g) =>
      ENNReal.ofReal (∫ x, g x ∂(atomMeasure (fun i => W*ω₁ i) fun i => rc+Δ*s₁ i)-
        ∫ x, g x ∂(atomMeasure (fun i => W*ω₂ i) fun i => rc+Δ*s₂ i))) f hf)
    rw [← ENNReal.ofReal_mul (by positivity), atomMeasure_integral _ _ hW₁, atomMeasure_integral _ _ hW₂,
      atomMeasure_integral _ _ h₁.weight, atomMeasure_integral _ _ h₂.weight]
    congr 1
    have e (x : ℝ) : f (rc+Δ*x) = Δ*g x := by simp only [f]; congr 2; field_simp; ring
    simp only [e, mul_sub, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring

end Wasserstein

section Theorem

variable {K : ℕ}

/-- Half the distance between the two normalized rules: the constant `c_K` of Theorem S4.1. -/
noncomputable def cK (sG ωG sR ωR : Fin K → ℝ) : ℝ := (W1 (atomMeasure ωG sG) (atomMeasure ωR sR)).toReal/2

theorem cK_pos (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR) :
    0 < cK sG ωG sR ωR ∧ W1 (atomMeasure ωG sG) (atomMeasure ωR sR) = ENNReal.ofReal (2*cK sG ωG sR ωR) := by
  have hfin := W1_rules_le (hG.unit hK) (hR.unit hK)
  have htop : W1 (atomMeasure ωG sG) (atomMeasure ωR sR) ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hfin
  have hge := W1_rules_ge (hG.unit hK) (hR.unit hK) (2*K-1) (by omega)
  rw [(appendix_T2_1_gap (by omega) hG hR).2] at hge
  have hg := momentGap_pos (K := K) (by omega)
  have hn : (0:ℝ) < (2*K-1 : ℕ) := by exact_mod_cast (by omega : 0 < 2*K-1)
  have hpos := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (div_pos hg hn)) hge
  refine ⟨div_pos (ENNReal.toReal_pos hpos.ne' htop) two_pos, ?_⟩
  unfold cK
  rw [mul_div_cancel₀ _ (two_ne_zero), ENNReal.ofReal_toReal htop]

/-- The distance between the two largest weights; positive by Proposition T2.2. -/
noncomputable def weightGap (hK : 2 ≤ K) (ωG ωR : Fin K → ℝ) : ℝ := largest hK ωR-largest hK ωG

/-- If two weight vectors have largest weights more than `2τ` apart, no vector is within `τ` of both in every entry. -/
theorem weights_cover (hK : 2 ≤ K) {w₁ w₂ wh : Fin K → ℝ} {τ : ℝ} (hτ : 2*τ ≤ largest hK w₂-largest hK w₁) :
    (∃ i, τ ≤ |wh i-w₁ i|) ∨ ∃ i, τ ≤ |wh i-w₂ i| := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨i, hi⟩ := largest_mem hK w₂
  have h3 := le_largest hK w₁ i
  have h4 := abs_lt.mp (h1 i)
  have h5 := abs_lt.mp (h2 i)
  rw [hi] at hτ
  linarith [h4.2, h5.1]

theorem largest_smul (hK : 2 ≤ K) (ω : Fin K → ℝ) {W : ℝ} (hW : 0 ≤ W) :
    largest hK (fun i => W*ω i) = W*largest hK ω := by
  refine le_antisymm (largest_le hK fun i => mul_le_mul_of_nonneg_left (le_largest hK ω i) hW) ?_
  obtain ⟨i, hi⟩ := largest_mem hK ω
  rw [hi]; exact le_largest hK (fun i => W*ω i) i

/-- **Supplement Theorem S4.1.** Fix `K ≥ 2`, the center `r_c < 1`, the total weight `W > 0` and `(a, κ)`.
The constants hold for every spacing with `r_c + Δ[-1, 1] ⊂ (0, 1)` and `a + κ W/(1 - r_c - Δ) < 1`. The Gauss and
Gauss-Radau economies have rates in `r_c + Δ[-1, 1]`, positive weights, equal moments of order `0, …, 2K - 2` and
moments of order `2K - 1` that differ by `W g_K Δ^{2K-1}`. Their responses differ in `ℓ²` by at least `c Δ^{2K-1}` over
every depth `T ≥ 2K + 1` and by at most `C Δ^{2K-1}` over all lags. For `N` reset experiments of any depth, `T = ∞`
included: every estimator of the weights that misses by `W (max ω^R - max ω^G)/2` or more in some entry with probability
at most `1/4` under both economies, and every estimator of the merged measure that misses by `c_K W Δ` or more in
Wasserstein distance with probability at most `1/4` under both, needs `N ≥ c v Δ^{-(4K-2)}`. The estimators are
arbitrary functions of the record. -/
theorem supp_S4_1 (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    (a κ W rc : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hrc : rc < 1) :
    0 < weightGap hK ωG ωR ∧ 0 < cK sG ωG sR ωR ∧
    W1 (atomMeasure ωG sG) (atomMeasure ωR sR) = ENNReal.ofReal (2*cK sG ωG sR ωR) ∧
    ∃ c > 0, ∃ C > 0, ∀ Δ : ℝ, 0 < Δ → Δ < min rc (1-rc) → a+κ*(W/(1-rc-Δ)) < 1 →
      let wG := fun i => W*ωG i
      let wR := fun i => W*ωR i
      let rG := fun i => rc+Δ*sG i
      let rR := fun i => rc+Δ*sR i
      let υG := resetResponse a κ wG rG
      let υR := resetResponse a κ wR rR
      (∀ i, rG i ∈ Ioo 0 1 ∧ rG i ∈ Icc (rc-Δ) (rc+Δ)) ∧ (∀ i, rR i ∈ Ioo 0 1 ∧ rR i ∈ Icc (rc-Δ) (rc+Δ)) ∧
      (∀ i, 0 < wG i) ∧ (∀ i, 0 < wR i) ∧
      (∀ j ≤ 2*K-2, ∑ i, wG i*rG i^j = ∑ i, wR i*rR i^j) ∧
      ∑ i, wG i*rG i^(2*K-1)-∑ i, wR i*rR i^(2*K-1) = W*momentGap K*Δ^(2*K-1) ∧
      (∀ T, 2*K+1 ≤ T → c*Δ^(2*K-1) ≤ Real.sqrt (∑ t ∈ Finset.range T, (υG t-υR t)^2)) ∧
      Summable (fun t => (υG t-υR t)^2) ∧ Real.sqrt (∑' t, (υG t-υR t)^2) ≤ C*Δ^(2*K-1) ∧
      ∀ (N : ℕ) (T : ℕ∞) (v : ℝ≥0), v ≠ 0 →
        (∀ wh : (Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ) → Fin K → ℝ,
          (resetRecord N T υG v).real {y | ∃ i, W*weightGap hK ωG ωR/2 ≤ |wh y i-wG i|} ≤ 1/4 →
          (resetRecord N T υR v).real {y | ∃ i, W*weightGap hK ωG ωR/2 ≤ |wh y i-wR i|} ≤ 1/4 →
          c*v*(Δ^(4*K-2))⁻¹ ≤ N) ∧
        ∀ Mh : (Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ) → Measure ℝ,
          (resetRecord N T υG v).real {y | ENNReal.ofReal (cK sG ωG sR ωR*W*Δ) ≤ W1 (Mh y) (atomMeasure wG rG)} ≤ 1/4 →
          (resetRecord N T υR v).real {y | ENNReal.ofReal (cK sG ωG sR ωR*W*Δ) ≤ W1 (Mh y) (atomMeasure wR rR)} ≤ 1/4 →
          c*v*(Δ^(4*K-2))⁻¹ ≤ N := by
  obtain ⟨hc1, hc2⟩ := cK_pos hK hG hR
  have hwg : 0 < weightGap hK ωG ωR := sub_pos.mpr (appendix_T2_2 hK hG hR)
  refine ⟨hwg, hc1, hc2, ?_⟩
  obtain ⟨-, -, gp, -⟩ := hG.facts hK
  obtain ⟨-, -, -, rp, -, -⟩ := hR.facts hK
  -- one margin for all spacings at which the window budget is below one
  have hmean {s ω : Fin K → ℝ} (hu : UnitRule s ω) (hω : ∀ i, 0 < ω i) (hs : StrictMono s) : ∑ i, ω i*s i < 1 := by
    refine hu.mean_lt ⟨0, by omega⟩ (hω _) (lt_of_lt_of_le (hs (?_ : _ < (⟨1, by omega⟩ : Fin K)))
        (abs_le.mp (hu.node _)).2)
    exact Fin.mk_lt_mk.mpr one_pos
  have hμ := max_lt (hmean (hG.unit hK) gp hG.mono) (hmean (hR.unit hK) rp hR.mono)
  obtain ⟨m, hm, hbud⟩ := common_margin (a := a) hκ hW hrc hμ
  have hCpos := respConst_pos hκ hW hm (2*K-1)
  have hg := momentGap_pos (by omega : 1 ≤ K)
  refine ⟨min (κ^2*(W*momentGap K)) (1/respConst κ W m (2*K-1)^2), by positivity, respConst κ W m (2*K-1), hCpos,
    fun Δ hΔ hlt hS => ?_⟩
  obtain ⟨hlt1, hlt2⟩ := lt_min_iff.mp hlt
  intro wG wR rG rR υG υR
  have hlt3 : rc+Δ < 1 := by linarith
  have hwm : κ*W ≤ 1-(rc+Δ) :=
    window_margin (m := 1-(a+κ*(W/(1-rc-Δ)))) ha (by linarith) hlt3 (by linarith)
  obtain ⟨-, -, -, h3, h4, h5, -, h7⟩ := reset_pair hK hG hR ha hκ hW hm hΔ (by linarith) hlt3 hwm
    (hbud Δ hΔ hlt3 hS (hG.unit hK) (le_max_left _ _)) (hbud Δ hΔ hlt3 hS (hR.unit hK) (le_max_right _ _))
  have hmem {s : Fin K → ℝ} (hs : ∀ i, |s i| ≤ 1) (i : Fin K) :
      rc+Δ*s i ∈ Ioo 0 1 ∧ rc+Δ*s i ∈ Icc (rc-Δ) (rc+Δ) := by
    obtain ⟨h3, h4⟩ := abs_le.mp (hs i)
    have h5 : rc-Δ ≤ rc+Δ*s i := by nlinarith
    have h6 : rc+Δ*s i ≤ rc+Δ := by nlinarith
    exact ⟨⟨by linarith, by linarith⟩, h5, h6⟩
  have hmm := merged_moments (by omega : 1 ≤ K) hG hR W rc Δ
  refine ⟨hmem (hG.unit hK).node, hmem (hR.unit hK).node, fun i => mul_pos hW (gp i), fun i => mul_pos hW (rp i), hmm.1,
    hmm.2, h3, h4, h5, fun N T v hv => ⟨fun wh e1 e2 => ?_, fun Mh e1 e2 => ?_⟩⟩
  · refine cover_test _ _ (h7 N T v hv) (eq_univ_of_forall fun y => ?_) e1 e2
    refine weights_cover hK ?_
    simp only [wG, wR]
    rw [largest_smul hK ωG hW.le, largest_smul hK ωR hW.le]
    unfold weightGap; linarith
  · refine cover_test _ _ (h7 N T v hv) (eq_univ_of_forall fun y => ?_) e1 e2
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon
    have h8 := (W1_triangle (atomMeasure wG rG) (Mh y) (atomMeasure wR rR)).trans_lt
      (ENNReal.add_lt_add (by rw [W1_symm]; exact hcon.1) hcon.2)
    rw [W1_scale (hG.unit hK) (hR.unit hK) hW hΔ, hc2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at h8
    exact absurd h8 (not_lt.mpr (ENNReal.ofReal_le_ofReal (by nlinarith)))

/-- **Supplement Theorem S4.2, the minimax rate.** On a class `C` that contains the Gauss and Gauss-Radau rules and the
weights `W ω` of both, and for every accuracy `τ` of at most half the gap `W (max ω^R - max ω^G)` between the largest
weights: with `N` experiments of depth `T ≥ 2K + 1` some estimator has error probability at most `1/4` over the whole
class whenever `N ≥ C' v Δ^{-(4K-2)}` (Prony's method does), and no estimator does when `N < c v Δ^{-(4K-2)}`. -/
theorem supp_S4_2_minimax (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    (C : PronyClass K) (a κ W rc τ : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hrc : rc < 1)
    (hGC : sG ∈ C.S ∧ ∀ i, W*ωG i ∈ Icc C.ωmin C.ωmax) (hRC : sR ∈ C.S ∧ ∀ i, W*ωR i ∈ Icc C.ωmin C.ωmax)
    (hτ0 : 0 < τ) (hτ : τ ≤ W*weightGap hK ωG ωR/2) :
    ∃ c > 0, ∃ C' > 0, ∀ Δ : ℝ, 0 < Δ → Δ < min rc (1-rc) → a+κ*(W/(1-rc-Δ)) < 1 →
      ∀ (N : ℕ) (T : ℕ∞) (v : ℝ≥0), ((2*K:ℕ):ℕ∞) < T → 0 < v →
        (C'*v*(Δ^(4*K-2))⁻¹ ≤ N → ∀ s ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Icc C.ωmin C.ωmax) →
          (resetRecord N T (resetResponse a κ ω fun i => rc+Δ*s i) v).real
            {y | ∃ i, τ ≤ |(pronyFit K a κ rc Δ y).2 i-ω i|} ≤ 1/4) ∧
        ((∃ wh : (Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ) → Fin K → ℝ, ∀ s ∈ C.S, ∀ ω : Fin K → ℝ,
          (∀ i, ω i ∈ Icc C.ωmin C.ωmax) →
          (resetRecord N T (resetResponse a κ ω fun i => rc+Δ*s i) v).real {y | ∃ i, τ ≤ |wh y i-ω i|} ≤ 1/4) →
          c*v*(Δ^(4*K-2))⁻¹ ≤ N) := by
  obtain ⟨C', hC', hup⟩ := main_6_1_iii (by omega : 1 ≤ K) C a κ (τ/2) (1/4) hκ (by linarith) (by norm_num)
      (by norm_num)
  obtain ⟨-, -, -, c, hc, _, -, hlow⟩ := supp_S4_1 hK hG hR a κ W rc ha hκ hW hrc
  refine ⟨c, hc, C', hC', fun Δ hΔ hlt hS N T v hT hv => ⟨fun hN s hs ω hω => ?_, fun ⟨wh, hwh⟩ => ?_⟩⟩
  · obtain ⟨hlt1, hlt2⟩ := lt_min_iff.mp hlt
    refine (measureReal_mono fun y hy hcon => ?_).trans (hup rc Δ hΔ hlt1 (by linarith) s hs ω hω N T v hT hv hN)
    obtain ⟨i, hi⟩ := hy
    linarith [(hcon i).2]
  · obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := hlow Δ hΔ hlt hS
    refine (h N T v hv.ne').1 wh ((measureReal_mono ?_).trans (hwh sG hGC.1 _ hGC.2))
      ((measureReal_mono ?_).trans (hwh sR hRC.1 _ hRC.2))
    · rintro y ⟨i, hi⟩; exact ⟨i, hτ.trans hi⟩
    · rintro y ⟨i, hi⟩; exact ⟨i, hτ.trans hi⟩

/-- Such a rich class exists for every `K ≥ 2` and `W > 0`. -/
theorem rich_class_exists (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    (W : ℝ) (hW : 0 < W) : ∃ C : PronyClass K, (sG ∈ C.S ∧ ∀ i, W*ωG i ∈ Icc C.ωmin C.ωmax) ∧
      (sR ∈ C.S ∧ ∀ i, W*ωR i ∈ Icc C.ωmin C.ωmax) := by
  obtain ⟨-, g1, g2, g3⟩ := hG.facts hK
  obtain ⟨-, r1, -, r2, r3, -⟩ := hR.facts hK
  obtain ⟨C, h1, h2, h3, h4⟩ := Paper1Revision86.hard_pair_class W hW sG ωG sR ωR hG.mono hR.mono g1 r1 g2 r2 g3 r3
  exact ⟨C, ⟨h1, h3⟩, h2, h4⟩

end Theorem

end Paper1Revision95A
