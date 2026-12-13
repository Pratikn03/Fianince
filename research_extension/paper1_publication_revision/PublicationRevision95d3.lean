import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Support
import PublicationRevision95d2

/-!
# Paper 1, Revision 95D, part 3: Theorem T9.1, prices rounded by the observer

* `appendix_T9_1_i`: the rounded records of the two economies coincide path by path; their laws are equal, the
  divergence is zero, and every test from any number of records has error probabilities that add up to one.
* `appendix_T9_1_i_example`: the hypothesis of part (i) can be met.
* `appendix_T9_1_i_gaussian`, `appendix_T9_1_i_walk`: it fails for Gaussian news, and for a random-walk fundamental
  whose innovations have no atoms.
* `appendix_T9_1_ii_fisher`, `appendix_T9_1_ii_divergence`: the Fisher information of the tick of one Gaussian price is
  positive (and at most that of the price), and rounding does not raise the divergence.
-/

open Set MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped BigOperators ENNReal NNReal Topology

set_option linter.unusedSectionVars false

namespace Paper1Revision95D

/-- The nearest point of the grid of step `Δ`. -/
noncomputable def tick (Δ p : ℝ) : ℝ := Δ*⌊p/Δ+1/2⌋

theorem measurable_tick (Δ : ℝ) : Measurable (tick Δ) := by
  unfold tick
  exact measurable_const.mul ((measurable_from_top (f := fun n : ℤ => (n:ℝ))).comp
    (Int.measurable_floor.comp (by fun_prop : Measurable fun p : ℝ => p/Δ+1/2)))

/-- Two prices that differ by at most the distance of the first to every half tick have the same rounded value. -/
theorem tick_eq_of_far {Δ p q g : ℝ} (hΔ : 0 < Δ) (hg : |p-q| ≤ g) (h : ∀ m : ℤ, g < |p-((m:ℝ)+1/2)*Δ|) :
    tick Δ p = tick Δ q := by
  have hf : ⌊q/Δ+1/2⌋ = ⌊p/Δ+1/2⌋ := by
    set m := ⌊p/Δ+1/2⌋
    have h1 : (m:ℝ) ≤ p/Δ+1/2 := Int.floor_le _
    have h2 : p/Δ+1/2 < m+1 := Int.lt_floor_add_one _
    have h1' : ((m:ℝ)-1/2)*Δ ≤ p := by rw [← le_div_iff₀ hΔ]; linarith
    have h2' : p < ((m:ℝ)+1/2)*Δ := by rw [← div_lt_iff₀ hΔ]; linarith
    have h3 := h m
    have h4 := h (m-1)
    push_cast at h4
    rw [abs_of_neg (by linarith)] at h3
    rw [abs_of_nonneg (by linarith)] at h4
    obtain ⟨h5, h6⟩ := abs_le.mp hg
    rw [Int.floor_eq_iff]
    constructor
    · rw [← sub_le_iff_le_add, le_div_iff₀ hΔ]; linarith
    · rw [← lt_sub_iff_add_lt, div_lt_iff₀ hΔ]; linarith
  unfold tick; rw [hf]

section Records

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The price `p_t = F_t + ∑_j h_j v_{t-j}`: the fundamental plus the response of the pricing error to the inputs. -/
noncomputable def respPrice (F : ℕ → Ω → ℝ) (h : ℕ → ℝ) (v : ℤ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  F t ω+∑' j : ℕ, h j*v ((t:ℤ)-j) ω

theorem respPrice_sub_le (F : ℕ → Ω → ℝ) (hA hB : ℕ → ℝ) (v : ℤ → Ω → ℝ) (sA : Summable fun j => |hA j|)
    (sB : Summable fun j => |hB j|) (vbar : ℝ) (ω : Ω) (hv : ∀ t, |v t ω| ≤ vbar) (t : ℕ) :
    |respPrice F hA v t ω-respPrice F hB v t ω| ≤ (∑' j, |hA j-hB j|)*vbar := by
  have hs {h : ℕ → ℝ} (s : Summable fun j => |h j|) : Summable fun j : ℕ => h j*v ((t:ℤ)-j) ω :=
    Summable.of_norm_bounded (s.mul_right vbar) fun j => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hv _) (abs_nonneg _)
  have sd : Summable fun j => |hA j-hB j| :=
    (sA.add sB).of_nonneg_of_le (fun _ => abs_nonneg _) fun _ => abs_sub _ _
  have h1 : respPrice F hA v t ω-respPrice F hB v t ω = ∑' j : ℕ, (hA j-hB j)*v ((t:ℤ)-j) ω := by
    unfold respPrice
    rw [add_sub_add_left_eq_sub, ← (hs sA).tsum_sub (hs sB)]
    exact tsum_congr fun j => by ring
  rw [h1, ← tsum_mul_right, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (sd.mul_right vbar).hasSum fun j => by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hv _) (abs_nonneg _)

theorem respPrice_measurable (F : ℕ → Ω → ℝ) (h : ℕ → ℝ) (v : ℤ → Ω → ℝ) (hF : ∀ t, Measurable (F t))
    (hv : ∀ t, Measurable (v t)) (t : ℕ) : Measurable (respPrice F h v t) :=
  (hF t).add (Measurable.tsum fun _ => (hv _).const_mul _)

/-- **Theorem T9.1(i).** Two economies with the same fundamental path `F` and the same inputs `v`, whose responses
satisfy `‖h^A - h^B‖₁ ≤ C (Δη)^(2K-1)`. If `|v_t| ≤ v̄` and almost every baseline path stays strictly farther than
`C v̄ (Δη)^(2K-1)` from every half tick, the rounded records coincide path by path. Their laws, for the whole record,
are then equal, the divergence is zero, and a test of any number `N` of independent records has the same rejection
probability in both economies. -/
theorem appendix_T9_1_i (P : Measure Ω) [IsProbabilityMeasure P] (F : ℕ → Ω → ℝ) (v : ℤ → Ω → ℝ)
    (hF : ∀ t, Measurable (F t)) (hvm : ∀ t, Measurable (v t)) (hA hB : ℕ → ℝ) (sA : Summable fun j => |hA j|)
    (sB : Summable fun j => |hB j|) (K : ℕ) (C vbar dη Δ : ℝ) (hΔ : 0 < Δ)
    (hgap : ∑' j, |hA j-hB j| ≤ C*dη^(2*K-1)) (hv : ∀ᵐ ω ∂P, ∀ t, |v t ω| ≤ vbar)
    (hfar : ∀ᵐ ω ∂P, ∀ (t : ℕ) (m : ℤ), C*vbar*dη^(2*K-1) < |respPrice F hA v t ω-((m:ℝ)+1/2)*Δ|) :
    let A := fun (ω : Ω) (t : ℕ) => tick Δ (respPrice F hA v t ω)
    let B := fun (ω : Ω) (t : ℕ) => tick Δ (respPrice F hB v t ω)
    (∀ᵐ ω ∂P, ∀ t, A ω t = B ω t) ∧ P.map A = P.map B ∧ klDiv (P.map A) (P.map B) = 0 ∧
      ∀ (N : ℕ) (φ : (Fin N → ℕ → ℝ) → ℝ),
        (∫ x, φ x ∂(Measure.pi fun _ => P.map A)) = ∫ x, φ x ∂(Measure.pi fun _ => P.map B) := by
  intro A B
  have h1 : ∀ᵐ ω ∂P, ∀ t, A ω t = B ω t := by
    filter_upwards [hv, hfar] with ω h2 h3 t
    have hvb : 0 ≤ vbar := (abs_nonneg _).trans (h2 0)
    refine tick_eq_of_far (g := C*vbar*dη^(2*K-1)) hΔ ?_ (h3 t)
    refine (respPrice_sub_le F hA hB v sA sB vbar ω h2 t).trans ?_
    calc _ ≤ C*dη^(2*K-1)*vbar := mul_le_mul_of_nonneg_right hgap hvb
      _ = _ := by ring
  have h2 : P.map A = P.map B := Measure.map_congr (h1.mono fun ω h => funext h)
  have hm : Measurable B := Measurable.of_eval fun t =>
    (measurable_tick Δ).comp (respPrice_measurable F hB v hF hvm t)
  have : IsProbabilityMeasure (P.map B) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  exact ⟨h1, h2, by rw [h2]; exact klDiv_self _, fun N φ => by rw [h2]⟩

/-- The hypothesis of part (i) can be met: with a fundamental at the center of a cell it holds whenever the inputs are
small enough for the tick. -/
theorem appendix_T9_1_i_example (hA : ℕ → ℝ) (v : ℤ → Ω → ℝ) (vbar g Δ : ℝ) (hΔ : 0 < Δ) (ω : Ω)
    (sA : Summable fun j => |hA j|) (hv : ∀ t, |v t ω| ≤ vbar) (hsmall : (∑' j, |hA j|)*vbar+g < Δ/2) (t : ℕ) (m : ℤ) :
    g < |respPrice (fun _ _ => 0) hA v t ω-((m:ℝ)+1/2)*Δ| := by
  have h1 := respPrice_sub_le (fun _ _ => 0) hA (fun _ => 0) v sA (by simp) vbar ω hv t
  have h2 : respPrice (fun _ _ => (0:ℝ)) (fun _ => 0) v t ω = 0 := by unfold respPrice; simp
  rw [h2] at h1
  simp only [sub_zero] at h1
  have h3 : Δ/2 ≤ |((m:ℝ)+1/2)*Δ| := by
    rw [abs_mul, abs_of_pos hΔ]
    have : (1:ℝ)/2 ≤ |(m:ℝ)+1/2| := by
      rcases le_or_gt 0 m with h | h
      · have : (0:ℝ) ≤ m := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (m:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        rw [abs_of_neg (by linarith)]; linarith
    nlinarith
  have h4 := abs_sub_abs_le_abs_sub (((m:ℝ)+1/2)*Δ) (respPrice (fun _ _ => 0) hA v t ω)
  rw [abs_sub_comm] at h4
  linarith

/-- **Theorem T9.1(i), Gaussian news are excluded.** A Gaussian input of positive variance exceeds every bound with
positive probability. -/
theorem appendix_T9_1_i_gaussian (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → ℝ) (μ : ℝ) (σ : ℝ≥0) (hσ : σ ≠ 0)
    (he : HasLaw e (gaussianReal μ σ) P) (vbar : ℝ) : ¬∀ᵐ ω ∂P, |e ω| ≤ vbar := by
  intro h
  have h1 : ∀ᵐ x ∂(gaussianReal μ σ), |x| ≤ vbar := by
    rw [← he.map_eq, ae_map_iff he.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
    exact h
  have h2 : volume {x : ℝ | ¬|x| ≤ vbar} = 0 := (gaussianReal_absolutelyContinuous' μ hσ) h1
  have h3 : Ioi (max vbar 0) ⊆ {x : ℝ | ¬|x| ≤ vbar} := fun x hx => by
    have := max_lt_iff.mp (mem_Ioi.mp hx)
    simp only [mem_ofPred_eq, not_le, abs_of_pos this.2]; exact this.1
  have h4 := measure_mono_null h3 h2
  rw [Real.volume_Ioi] at h4
  exact ENNReal.top_ne_zero h4

/-- Two nearby points of the support of a law without atoms. -/
theorem support_pair (ρ : Measure ℝ) [IsProbabilityMeasure ρ] [NullSingletonClass ρ] (η : ℝ) (hη : 0 < η) :
    ∃ a b, a < b ∧ b-a < η ∧ (∀ δ > 0, 0 < ρ (Metric.ball a δ)) ∧ ∀ δ > 0, 0 < ρ (Metric.ball b δ) := by
  obtain ⟨x, hx⟩ : ρ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ρ)
  have hball {z : ℝ} (hz : z ∈ ρ.support) (δ : ℝ) (hδ : 0 < δ) : 0 < ρ (Metric.ball z δ) :=
    (Measure.mem_support_iff_forall z).mp hz _ (Metric.ball_mem_nhds z hδ)
  have h1 : ¬Metric.ball x η ∩ ρ.support ⊆ {x} := fun h => by
    have h2 : ρ (Metric.ball x η) ≤ ρ ((Metric.ball x η ∩ ρ.support) ∪ ρ.supportᶜ) :=
      measure_mono fun y hy => by by_cases h : y ∈ ρ.support <;> simp [h, hy]
    have h3 : ρ ((Metric.ball x η ∩ ρ.support) ∪ ρ.supportᶜ) = 0 :=
      measure_union_null (measure_mono_null h (measure_singleton x)) Measure.measure_compl_support
    exact (hball hx η hη).ne' (le_antisymm (h2.trans h3.le) zero_le)
  obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := not_subset.mp h1
  rw [Metric.mem_ball, Real.dist_eq] at hy1
  rcases lt_or_gt_of_ne (hy3 : y ≠ x) with h | h
  · exact ⟨y, x, h, by rw [abs_of_neg (by linarith)] at hy1; linarith, hball hy2, hball hx⟩
  · exact ⟨x, y, h, by rw [abs_of_pos (by linarith)] at hy1; linarith, hball hx, hball hy2⟩

/-- **Theorem T9.1(i), random-walk fundamentals with continuous innovations are excluded.** Let the fundamental be the
sum of independent innovations with a common law without atoms, and the pricing error `X_n` at date `n` independent of
it. For every margin `g > 0` there is a date at which the price is within `g` of a half tick with positive
probability, so the hypothesis of part (i) fails. -/
theorem appendix_T9_1_i_walk (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    [NullSingletonClass ρ] (ζ X : ℕ → Ω → ℝ) (hζ : ∀ t, HasLaw (ζ t) ρ P) (hind : iIndepFun ζ P)
    (hX : ∀ n, AEMeasurable (X n) P) (hindX : ∀ n, IndepFun (fun ω => ∑ s ∈ Finset.range n, ζ s ω) (X n) P)
    (Δ g : ℝ) (hΔ : 0 < Δ) (hg : 0 < g) :
    ¬∀ᵐ ω ∂P, ∀ (n : ℕ) (m : ℤ), g < |((∑ s ∈ Finset.range n, ζ s ω)+X n ω)-((m:ℝ)+1/2)*Δ| := by
  intro hfar
  obtain ⟨a, b, hab, hba, hpa, hpb⟩ := support_pair ρ (g/2) (by linarith)
  set d := b-a
  have hd : 0 < d := sub_pos.mpr hab
  obtain ⟨n, hn⟩ := exists_nat_ge (Δ/d)
  set δ := g/(2*(n+1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hnδ : n*δ ≤ g/2 := by
    rw [hδ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  let W : Ω → ℝ := fun ω => ∑ s ∈ Finset.range n, ζ s ω
  have hWm : AEMeasurable W P := Finset.aemeasurable_fun_sum _ fun s _ => (hζ s).aemeasurable
  let S : Set (ℝ × ℝ) := {z | ∃ m : ℤ, |z.1+z.2-((m:ℝ)+1/2)*Δ| ≤ g}
  have hS : MeasurableSet S := by
    have : S = ⋃ m : ℤ, {z : ℝ × ℝ | |z.1+z.2-((m:ℝ)+1/2)*Δ| ≤ g} := by ext; simp [S]
    rw [this]
    exact MeasurableSet.iUnion fun m => measurableSet_le (by fun_prop) measurable_const
  -- for every value `c` of the error the walk comes near a half tick
  have hpos (c : ℝ) : 0 < P.map W {f | (f, c) ∈ S} := by
    set z := n*a+c
    set m := ⌈z/Δ-1/2⌉
    set B := ((m:ℝ)+1/2)*Δ
    have hB1 : z ≤ B := by
      have := Int.le_ceil (z/Δ-1/2)
      rw [← div_le_iff₀ hΔ]; linarith
    have hB2 : B < z+Δ := by
      have := Int.ceil_lt_add_one (z/Δ-1/2)
      have h : (m:ℝ)+1/2 < z/Δ+1 := by linarith
      calc B < (z/Δ+1)*Δ := mul_lt_mul_of_pos_right h hΔ
        _ = z+Δ := by field_simp
    set k := ⌊(B-z)/d⌋₊
    have hk0 : 0 ≤ (B-z)/d := div_nonneg (by linarith) hd.le
    have hk1 : (k:ℝ)*d ≤ B-z := by rw [← le_div_iff₀ hd]; exact Nat.floor_le hk0
    have hk2 : B-z < (k+1)*d := by rw [← div_lt_iff₀ hd]; exact Nat.lt_floor_add_one _
    have hkn : k ≤ n := by
      have : (k:ℝ) ≤ n := (Nat.floor_le hk0).trans
        ((div_le_div_of_nonneg_right (by linarith) hd.le).trans hn)
      exact_mod_cast this
    let c' : ℕ → ℝ := fun s => if s < k then b else a
    have hsumc : ∑ s ∈ Finset.range n, c' s = n*a+k*d := by
      have h1 : ∀ s ∈ Finset.range n, c' s = a+if s < k then d else 0 := fun s _ => by
        simp only [c', d]; split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_filter, show (Finset.range n).filter (fun s => s < k) = Finset.range k by
          ext s; simp; omega]
      simp
    have hev : (⋂ s ∈ Finset.range n, ζ s ⁻¹' Metric.ball (c' s) δ) ⊆ W ⁻¹' {f | (f, c) ∈ S} := by
      intro ω hω
      simp only [mem_iInter, mem_preimage, Metric.mem_ball, Real.dist_eq] at hω
      refine ⟨m, ?_⟩
      have h1 : |W ω-∑ s ∈ Finset.range n, c' s| ≤ n*δ := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ s ∈ Finset.range n, δ := Finset.sum_le_sum fun s hs => (hω s hs).le
          _ = _ := by simp
      rw [hsumc] at h1
      change |W ω+c-B| ≤ g
      have h2 := abs_le.mp h1
      rw [abs_le]
      constructor <;> simp only [z] at hk1 hk2 hB1 <;> nlinarith
    have h2 : P (⋂ s ∈ Finset.range n, ζ s ⁻¹' Metric.ball (c' s) δ) =
        ∏ s ∈ Finset.range n, P (ζ s ⁻¹' Metric.ball (c' s) δ) :=
      hind.measure_inter_preimage_eq_mul _ fun s _ => Metric.isOpen_ball.measurableSet
    have h3 : 0 < P (⋂ s ∈ Finset.range n, ζ s ⁻¹' Metric.ball (c' s) δ) := by
      rw [h2, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro s _
      rw [← Measure.map_apply_of_aemeasurable (hζ s).aemeasurable Metric.isOpen_ball.measurableSet, (hζ s).map_eq]
      simp only [c']; split_ifs
      · exact (hpb δ hδ0).ne'
      · exact (hpa δ hδ0).ne'
    have h5 : MeasurableSet {f | (f, c) ∈ S} := measurable_prodMk_right hS
    rw [Measure.map_apply_of_aemeasurable hWm h5]
    exact h3.trans_le (measure_mono hev)
  have hXP : IsProbabilityMeasure (P.map (X n)) := (Measure.isProbabilityMeasure_map_iff (hX n)).mpr inferInstance
  have hWP : IsProbabilityMeasure (P.map W) := (Measure.isProbabilityMeasure_map_iff hWm).mpr inferInstance
  have hjoint : P.map (fun ω => (W ω, X n ω)) = (P.map W).prod (P.map (X n)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hWm (hX n)).mp (hindX n)
  have h4 : 0 < P.map (fun ω => (W ω, X n ω)) S := by
    rw [hjoint, Measure.prod_apply_symm hS, lintegral_pos_iff_support (measurable_measure_prodMk_right hS)]
    have : Function.support (fun y => P.map W ((fun x => (x, y)) ⁻¹' S)) = univ :=
      eq_univ_of_forall fun c => (hpos c).ne'
    rw [this]; simp
  rw [Measure.map_apply_of_aemeasurable (hWm.prodMk (hX n)) hS] at h4
  refine h4.ne' ?_
  rw [← nonpos_iff_eq_zero]
  refine (measure_mono ?_).trans (ae_iff.mp hfar).le
  rintro ω ⟨m, hm⟩
  simp only [mem_ofPred_eq, not_forall, not_lt]
  exact ⟨n, m, hm⟩

end Records

section Fisher

/-- The probability that the tick of a Gaussian price with mean `μ` and variance `v` is the grid point `Δ m`. -/
noncomputable def cellProb (Δ : ℝ) (v : ℝ≥0) (m : ℤ) (μ : ℝ) : ℝ := (gaussianReal μ v).real (tick Δ ⁻¹' {Δ*m})

/-- The Fisher information about the mean in the tick of one Gaussian price, `∑_m (∂_μ p_m)²/p_m`. -/
noncomputable def tickFisher (Δ : ℝ) (v : ℝ≥0) (μ : ℝ) : ℝ := ∑' m : ℤ, (deriv (cellProb Δ v m) μ)^2/cellProb Δ v m μ

theorem tick_cell (Δ : ℝ) (hΔ : 0 < Δ) (m : ℤ) :
    tick Δ ⁻¹' {Δ*m} = Ico (((m:ℝ)-1/2)*Δ) (((m:ℝ)+1/2)*Δ) := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, tick, mul_right_inj' hΔ.ne', Int.cast_inj, Int.floor_eq_iff, mem_Ico]
  rw [← sub_le_iff_le_add, le_div_iff₀ hΔ, ← lt_sub_iff_add_lt, div_lt_iff₀ hΔ]
  rw [show (m:ℝ)+1-1/2 = m+1/2 by ring]

/-- The centered density. -/
noncomputable def dens (v : ℝ≥0) : ℝ → ℝ := gaussianPDFReal 0 v

theorem dens_continuous (v : ℝ≥0) : Continuous (dens v) := by
  unfold dens gaussianPDFReal; fun_prop

theorem dens_hasDerivAt (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) : HasDerivAt (dens v) (-(x/v)*dens v x) x := by
  have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  have h1 : HasDerivAt (fun x : ℝ => -(x-0)^2/(2*v)) (-(2*(x-0))/(2*v)) x := by
    have h0 : HasDerivAt (fun y : ℝ => y-0) 1 x := (hasDerivAt_id x).sub_const 0
    exact ((h0.pow 2).neg.div_const (2*(v:ℝ))).congr_deriv (by push_cast; ring)
  have h2 := (h1.exp).const_mul (Real.sqrt (2*Real.pi*v))⁻¹
  refine h2.congr_deriv ?_
  unfold dens gaussianPDFReal
  field_simp; ring

theorem cellProb_eq (Δ : ℝ) (hΔ : 0 < Δ) (v : ℝ≥0) (hv : v ≠ 0) (m : ℤ) (μ : ℝ) :
    cellProb Δ v m μ = ∫ x in (((m:ℝ)-1/2)*Δ-μ)..(((m:ℝ)+1/2)*Δ-μ), dens v x := by
  have hle : ((m:ℝ)-1/2)*Δ ≤ ((m:ℝ)+1/2)*Δ := by nlinarith
  unfold cellProb
  rw [tick_cell Δ hΔ, measureReal_def, gaussianReal_apply_eq_integral μ hv, ENNReal.toReal_ofReal
    (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _), integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hle]
  have h1 := intervalIntegral.integral_comp_sub_right (a := ((m:ℝ)-1/2)*Δ) (b := ((m:ℝ)+1/2)*Δ) (dens v) μ
  rw [← h1]
  refine intervalIntegral.integral_congr fun x _ => ?_
  unfold dens
  rw [gaussianPDFReal_sub, zero_add]

theorem cellProb_hasDerivAt (Δ : ℝ) (hΔ : 0 < Δ) (v : ℝ≥0) (hv : v ≠ 0) (m : ℤ) (μ : ℝ) :
    HasDerivAt (cellProb Δ v m) (dens v (((m:ℝ)-1/2)*Δ-μ)-dens v (((m:ℝ)+1/2)*Δ-μ)) μ := by
  have hG (x : ℝ) : HasDerivAt (fun z => ∫ y in (0:ℝ)..z, dens v y) (dens v x) x :=
    intervalIntegral.integral_hasDerivAt_right ((dens_continuous v).intervalIntegrable _ _)
      (dens_continuous v).stronglyMeasurable.stronglyMeasurableAtFilter (dens_continuous v).continuousAt
  have h1 : cellProb Δ v m = fun μ => (∫ y in (0:ℝ)..(((m:ℝ)+1/2)*Δ-μ), dens v y)-
      ∫ y in (0:ℝ)..(((m:ℝ)-1/2)*Δ-μ), dens v y := by
    funext μ
    rw [cellProb_eq Δ hΔ v hv, intervalIntegral.integral_interval_sub_left
      ((dens_continuous v).intervalIntegrable _ _) ((dens_continuous v).intervalIntegrable _ _)]
  have h2 (c : ℝ) : HasDerivAt (fun μ : ℝ => c-μ) (-1) μ := by simpa using (hasDerivAt_id μ).const_sub c
  rw [h1]
  have h3 := ((hG _).comp μ (h2 (((m:ℝ)+1/2)*Δ))).sub ((hG _).comp μ (h2 (((m:ℝ)-1/2)*Δ)))
  refine (h3.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

theorem cellProb_pos (Δ : ℝ) (hΔ : 0 < Δ) (v : ℝ≥0) (hv : v ≠ 0) (m : ℤ) (μ : ℝ) : 0 < cellProb Δ v m μ := by
  rw [cellProb_eq Δ hΔ v hv]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on ((dens_continuous v).intervalIntegrable _ _)
    (fun x _ => gaussianPDFReal_pos 0 v x hv) (by nlinarith)

/-- One term of the information is at most the integral of the squared score over the cell. -/
theorem fisher_term_le (Δ : ℝ) (hΔ : 0 < Δ) (v : ℝ≥0) (hv : v ≠ 0) (m : ℤ) (μ : ℝ) :
    (deriv (cellProb Δ v m) μ)^2/cellProb Δ v m μ ≤
      ∫ x in (((m:ℝ)-1/2)*Δ-μ)..(((m:ℝ)+1/2)*Δ-μ), (x/v)^2*dens v x := by
  have hp := cellProb_pos Δ hΔ v hv m μ
  set A := ((m:ℝ)-1/2)*Δ-μ
  set B := ((m:ℝ)+1/2)*Δ-μ
  have hAB : A ≤ B := by simp only [A, B]; nlinarith
  have hdc := dens_continuous v
  have hD : deriv (cellProb Δ v m) μ = ∫ x in A..B, (x/v)*dens v x := by
    rw [(cellProb_hasDerivAt Δ hΔ v hv m μ).deriv]
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := A) (b := B) (fun x _ => dens_hasDerivAt v hv x)
      ((by fun_prop : Continuous fun x => -(x/v)*dens v x).intervalIntegrable _ _)
    have h2 : (fun x => -(x/(v:ℝ))*dens v x) = fun x => -((x/v)*dens v x) := by funext x; ring
    rw [h2, intervalIntegral.integral_neg] at h1
    linarith
  set g := deriv (cellProb Δ v m) μ
  set p := cellProb Δ v m μ
  have hpe : p = ∫ x in A..B, dens v x := cellProb_eq Δ hΔ v hv m μ
  have i0 := hdc.intervalIntegrable (μ := volume) A B
  have i1 := (by fun_prop : Continuous fun x => (x/v)*dens v x).intervalIntegrable (μ := volume) A B
  have i2 := (by fun_prop : Continuous fun x => (x/v)^2*dens v x).intervalIntegrable (μ := volume) A B
  have h3 : 0 ≤ ∫ x in A..B, (x/v-g/p)^2*dens v x :=
    intervalIntegral.integral_nonneg hAB fun x _ => mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg _ _ _)
  have h4 : ∫ x in A..B, (x/v-g/p)^2*dens v x = (∫ x in A..B, (x/v)^2*dens v x)-g^2/p := by
    have h5 : (fun x => (x/(v:ℝ)-g/p)^2*dens v x) =
        fun x => ((x/v)^2*dens v x-2*(g/p)*((x/v)*dens v x))+(g/p)^2*dens v x := by funext x; ring
    rw [h5, intervalIntegral.integral_add (i2.sub (i1.const_mul _)) (i0.const_mul _),
      intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← hD, ← hpe]
    field_simp; ring
  rw [h4] at h3; linarith

/-- **Theorem T9.1(ii), the information of a tick.** For every tick size `Δ > 0`, mean and positive variance, the Fisher
information in the rounded price converges and is strictly positive. -/
theorem appendix_T9_1_ii_fisher (Δ : ℝ) (hΔ : 0 < Δ) (v : ℝ≥0) (hv : v ≠ 0) (μ : ℝ) :
    Summable (fun m : ℤ => (deriv (cellProb Δ v m) μ)^2/cellProb Δ v m μ) ∧ 0 < tickFisher Δ v μ := by
  have hv' : (0:ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hnn (m : ℤ) : 0 ≤ (deriv (cellProb Δ v m) μ)^2/cellProb Δ v m μ :=
    div_nonneg (sq_nonneg _) (cellProb_pos Δ hΔ v hv m μ).le
  -- the squared score is integrable
  have hint : Integrable fun x => (x/(v:ℝ))^2*dens v x := by
    have h1 : Integrable (fun x : ℝ => x^2) (gaussianReal 0 v) := by
      have := (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
      simpa using this
    rw [gaussianReal_of_var_ne_zero 0 hv, gaussianPDF_def, integrable_withDensity_iff_integrable_smul₀'
      (by fun_prop) (by simp)] at h1
    have h2 := h1.const_mul (((v:ℝ)^2)⁻¹)
    refine h2.congr (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), dens]
    field_simp
  have hunion : (⋃ m : ℤ, Ioc (((m:ℝ)-1/2)*Δ-μ) (((m:ℝ)+1/2)*Δ-μ)) ⊆ univ := subset_univ _
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℤ => Ioc (((m:ℝ)-1/2)*Δ-μ) (((m:ℝ)+1/2)*Δ-μ)) := by
    have key (m n : ℤ) (h : m < n) : Disjoint (Ioc (((m:ℝ)-1/2)*Δ-μ) (((m:ℝ)+1/2)*Δ-μ))
        (Ioc (((n:ℝ)-1/2)*Δ-μ) (((n:ℝ)+1/2)*Δ-μ)) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      have h1 : (m:ℝ)+1 ≤ n := by exact_mod_cast h
      have h2 : ((m:ℝ)+1/2)*Δ ≤ ((n:ℝ)-1/2)*Δ := mul_le_mul_of_nonneg_right (by linarith) hΔ.le
      linarith [hx.2, hx'.1]
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact key m n h
    · exact (key n m h).symm
  have hs := (hasSum_integral_iUnion (fun m : ℤ => measurableSet_Ioc) hdisj (hint.integrableOn)).summable
  have hsum : Summable (fun m : ℤ => (deriv (cellProb Δ v m) μ)^2/cellProb Δ v m μ) := by
    refine hs.of_nonneg_of_le hnn fun m => ?_
    rw [← intervalIntegral.integral_of_le (by nlinarith)]
    exact fisher_term_le Δ hΔ v hv m μ
  refine ⟨hsum, ?_⟩
  -- two different cells cannot both be centered at the mean
  have hne : ∃ m : ℤ, deriv (cellProb Δ v m) μ ≠ 0 := by
    by_contra h
    push Not at h
    have hsym (m : ℤ) : (((m:ℝ)-1/2)*Δ-μ)^2 = (((m:ℝ)+1/2)*Δ-μ)^2 := by
      have h1 := h m
      rw [(cellProb_hasDerivAt Δ hΔ v hv m μ).deriv, sub_eq_zero] at h1
      unfold dens gaussianPDFReal at h1
      have h2 := Real.exp_injective (mul_left_cancel₀ (by positivity) h1)
      field_simp at h2
      have h3 : (((m:ℝ)*2-1)*Δ-2*μ)^2 = (Δ*((m:ℝ)*2+1)-2*μ)^2 := by simpa using h2
      linarith [h3, show (((m:ℝ)-1/2)*Δ-μ)^2 = (((m:ℝ)*2-1)*Δ-2*μ)^2/4 by ring,
        show (((m:ℝ)+1/2)*Δ-μ)^2 = (Δ*((m:ℝ)*2+1)-2*μ)^2/4 by ring]
    have h0 := hsym 0
    have h1 := hsym 1
    push_cast at h0 h1
    have e0 : Δ*μ = 0 := by nlinarith
    have e1 : Δ*(Δ-μ) = 0 := by nlinarith
    rcases mul_eq_zero.mp e0 with h | h
    · exact hΔ.ne' h
    · rw [h, sub_zero] at e1; exact (mul_pos hΔ hΔ).ne' e1
  obtain ⟨m, hm⟩ := hne
  exact hsum.tsum_pos hnn m (div_pos (by positivity) (cellProb_pos Δ hΔ v hv m μ))

/-- **Theorem T9.1(ii), rounding does not raise the divergence.** The records have `T` periods; if the unrounded records
satisfy `KL ≤ C' T (Δη)^(4K-2)` so do the rounded ones. -/
theorem appendix_T9_1_ii_divergence (T K : ℕ) (PA PB : Measure (Fin T → ℝ)) [IsProbabilityMeasure PA]
    [IsProbabilityMeasure PB] (Δ C' dη : ℝ) :
    let R := fun (p : Fin T → ℝ) (t : Fin T) => tick Δ (p t)
    klDiv (PA.map R) (PB.map R) ≤ klDiv PA PB ∧
      (klDiv PA PB ≤ ENNReal.ofReal (C'*T*dη^(4*K-2)) →
        klDiv (PA.map R) (PB.map R) ≤ ENNReal.ofReal (C'*T*dη^(4*K-2))) := by
  intro R
  have hR : Measurable R := Measurable.of_eval fun t => (measurable_tick Δ).comp (measurable_pi_apply t)
  have h := klDiv_map_le (μ := PA) (ν := PB) hR
  exact ⟨h, fun h' => h.trans h'⟩

end Fisher

end Paper1Revision95D
