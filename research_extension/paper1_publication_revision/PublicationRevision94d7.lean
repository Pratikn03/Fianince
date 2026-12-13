import PublicationRevision94d6
import PublicationRevision46

/-!
# Paper 1, Revision 94d7: first exits of a continuous path from the slit disk

Deterministic part of Kakutani's theorem: the values at the first grid exits converge as the mesh goes to zero, and
then, along an exhaustion of the slit disk, to the indicator of `HitsCircleFirst` (circle reached before the slit).
-/

open Set Filter Topology MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal

namespace Paper1Revision94D

open Paper1Revision35 (slitSet)
open Paper1Revision46 (slitDisk slitHarmonicMeasure)

/-! ## Continuous paths: the dyadic first exit converges -/

/-- The path at the dyadic times `k / 2^n`. -/
noncomputable def dyad (w : ℝ≥0 → ℂ) (n : ℕ) (k : ℕ) : ℂ := w ((k : ℝ≥0) * (1 / 2 ^ n))

/-- The last grid point before `t` is within one cell of `t`. -/
theorem dyadic_bounds (t : ℝ≥0) (n : ℕ) : ((⌊t * 2 ^ n⌋₊ : ℕ) : ℝ≥0) * (1 / 2 ^ n) ≤ t ∧
    t ≤ ((⌊t * 2 ^ n⌋₊ : ℕ) : ℝ≥0) * (1 / 2 ^ n) + 1 / 2 ^ n := by
  have h0 : (0 : ℝ≥0) < 2 ^ n := by positivity
  constructor
  · rw [mul_one_div, div_le_iff₀ h0]; exact Nat.floor_le zero_le
  · rw [← add_one_mul, mul_one_div, le_div_iff₀ h0]; exact (Nat.lt_floor_add_one _).le

theorem dyadic_approx (t : ℝ≥0) : Tendsto (fun n : ℕ => ((⌊t * 2 ^ n⌋₊ : ℕ) : ℝ≥0) * (1 / 2 ^ n)) atTop (𝓝 t) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0
  obtain ⟨h1, h2⟩ := dyadic_bounds t n
  rw [← NNReal.coe_le_coe] at h1 h2
  rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith), one_div_pow]
  push_cast at h2 ⊢
  linarith

/-- **The stopped dyadic values of a continuous path converge** as the mesh goes to zero, to the value of the path at a
time `σ ≤ T` such that the path is in the closure of `V` before `σ`, and outside `V` at `σ` unless `σ = T`. -/
theorem exists_exit (w : ℝ≥0 → ℂ) (hw : Continuous w) {V : Set ℂ} (hV : IsOpen V) (T : ℕ) :
    ∃ σ : ℝ≥0, σ ≤ T ∧ Tendsto (fun n => stopAt V (dyad w n) (T * 2 ^ n)) atTop (𝓝 (w σ)) ∧
      (∀ t < σ, w t ∈ closure V) ∧ (σ < T → w σ ∉ V) := by
  choose k hk he h1 h2 using fun n => stopAt_spec V (dyad w n) (T * 2 ^ n)
  set s : ℕ → ℝ≥0 := fun n => (k n : ℝ≥0) * (1 / 2 ^ n) with hs
  have hpos : ∀ n : ℕ, (0 : ℝ≥0) < 2 ^ n := fun n => by positivity
  have hanti : Antitone s := by
    refine antitone_nat_of_succ_le fun n => ?_
    have hle : k (n + 1) ≤ 2 * k n := by
      by_contra hlt
      push Not at hlt
      have h3 := h1 (n + 1) _ hlt
      have e : dyad w (n + 1) (2 * k n) = dyad w n (k n) := by
        simp only [dyad]
        congr 1
        rw [pow_succ]
        push_cast
        field_simp
      rw [e] at h3
      rcases (hk n).lt_or_eq with h | h
      · exact h2 n h h3
      · have := hk (n + 1)
        rw [h] at hlt
        rw [pow_succ] at this
        have e2 : 2 * (T * 2 ^ n) = T * (2 ^ n * 2) := by ring
        omega
    simp only [hs]
    have hc : ((k (n + 1) : ℕ) : ℝ≥0) ≤ 2 * k n := by exact_mod_cast hle
    calc ((k (n + 1) : ℕ) : ℝ≥0) * (1 / 2 ^ (n + 1)) ≤ 2 * k n * (1 / 2 ^ (n + 1)) := by gcongr
      _ = k n * (1 / 2 ^ n) := by rw [pow_succ]; field_simp
  have hbdd : BddBelow (range s) := ⟨0, by rintro _ ⟨n, rfl⟩; exact zero_le⟩
  have hlim : Tendsto s atTop (𝓝 (⨅ n, s n)) := tendsto_atTop_ciInf hanti hbdd
  set σ := ⨅ n, s n with hσ
  have hσs : ∀ n, σ ≤ s n := fun n => ciInf_le hbdd n
  have hval : ∀ n, stopAt V (dyad w n) (T * 2 ^ n) = w (s n) := fun n => he n
  refine ⟨σ, (hσs 0).trans ?_, ?_, fun t ht => ?_, fun hT => ?_⟩
  · have := hk 0
    simp only [hs, pow_zero, mul_one, div_one] at this ⊢
    exact_mod_cast this
  · simp_rw [hval]
    exact (hw.tendsto σ).comp hlim
  · refine mem_closure_of_tendsto ((hw.tendsto t).comp (dyadic_approx t)) (Eventually.of_forall fun n => ?_)
    refine h1 n ⌊t * 2 ^ n⌋₊ ?_
    have h3 : t < s n := ht.trans_le (hσs n)
    have h4 : t * 2 ^ n < k n := by
      rw [hs] at h3
      simp only [mul_one_div] at h3
      rwa [lt_div_iff₀ (hpos n)] at h3
    exact_mod_cast (Nat.floor_le (zero_le (a := t * 2 ^ n))).trans_lt h4
  · have hev : ∀ᶠ n in atTop, w (s n) ∈ Vᶜ := by
      filter_upwards [hlim.eventually (gt_mem_nhds hT)] with n hn
      have : k n < T * 2 ^ n := by
        simp only [hs, mul_one_div] at hn
        rw [div_lt_iff₀ (hpos n)] at hn
        exact_mod_cast hn
      exact h2 n this
    exact hV.isClosed_compl.mem_of_tendsto ((hw.tendsto σ).comp hlim) hev

/-! ## Exhaustion of the slit disk -/

/-- The points at distance more than `1/(m + 1)` from the complement of the slit disk. -/
def inner (b : ℝ) (m : ℕ) : Set ℂ := {p | 1 / ((m : ℝ) + 1) < Metric.infDist p (slitDisk b)ᶜ}

theorem isOpen_inner (b : ℝ) (m : ℕ) : IsOpen (inner b m) :=
  isOpen_lt continuous_const (Metric.continuous_infDist_pt _)

theorem compl_nonempty (b : ℝ) : ((slitDisk b)ᶜ).Nonempty := ⟨2, fun h => by
  have := h.1
  norm_num at this⟩

theorem mem_of_infDist_pos {b : ℝ} {p : ℂ} (h : 0 < Metric.infDist p (slitDisk b)ᶜ) : p ∈ slitDisk b := by
  by_contra hp
  rw [Metric.infDist_zero_of_mem hp] at h
  exact lt_irrefl _ h

theorem infDist_pos {b : ℝ} {p : ℂ} (hp : p ∈ slitDisk b) : 0 < Metric.infDist p (slitDisk b)ᶜ :=
  ((Paper1Revision46.isOpen_slitDisk b).isClosed_compl.notMem_iff_infDist_pos (compl_nonempty b)).1 fun h => h hp

theorem closure_inner_subset (b : ℝ) (m : ℕ) : closure (inner b m) ⊆ slitDisk b := by
  have hc : IsClosed {p : ℂ | 1 / ((m : ℝ) + 1) ≤ Metric.infDist p (slitDisk b)ᶜ} :=
    isClosed_le continuous_const (Metric.continuous_infDist_pt _)
  intro p hp
  have h := closure_minimal (show inner b m ⊆ {p : ℂ | 1 / ((m : ℝ) + 1) ≤ Metric.infDist p (slitDisk b)ᶜ} from
    fun q hq => mem_ofPred_eq.mpr (le_of_lt (show 1 / ((m : ℝ) + 1) < Metric.infDist q (slitDisk b)ᶜ from hq))) hc hp
  exact mem_of_infDist_pos (lt_of_lt_of_le (by positivity) h)

theorem ball_subset_of_inner {b : ℝ} {m : ℕ} {p : ℂ} (hp : p ∈ inner b m) {ρ : ℝ} (hρ : ρ < 1 / ((m : ℝ) + 1)) :
    Metric.closedBall p ρ ⊆ slitDisk b := by
  intro q hq
  by_contra hqc
  have h1 := Metric.infDist_le_dist_of_mem (x := p) (show q ∈ (slitDisk b)ᶜ from hqc)
  have h2 := Metric.mem_closedBall'.1 hq
  have h3 : 1 / ((m : ℝ) + 1) < Metric.infDist p (slitDisk b)ᶜ := hp
  linarith

/-- The path is eventually well inside on a compact time interval on which it is inside. -/
theorem eventually_inner {b : ℝ} {w : ℝ≥0 → ℂ} (hw : Continuous w) {a : ℝ≥0} (h : ∀ t ≤ a, w t ∈ slitDisk b) :
    ∀ᶠ m : ℕ in atTop, ∀ t ≤ a, w t ∈ inner b m := by
  have hc : IsCompact (Icc 0 a) := isCompact_Icc
  obtain ⟨t₀, ht₀, hmin⟩ := hc.exists_isMinOn ⟨0, le_rfl, zero_le⟩
    ((Metric.continuous_infDist_pt (slitDisk b)ᶜ).comp hw).continuousOn
  have hd := infDist_pos (h t₀ ht₀.2)
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hd)] with m hm t ht
  exact lt_of_lt_of_le hm (hmin ⟨zero_le, ht⟩)

/-- The path reaches the unit circle before it reaches the slit. -/
def HitsCircleFirst (b : ℝ) (w : ℝ≥0 → ℂ) : Prop := ∃ t, ‖w t‖ = 1 ∧ ∀ s ≤ t, w s ∉ slitSet b

/-- `h` on the slit disk, zero elsewhere. -/
noncomputable def hExt (b : ℝ) : ℂ → ℝ := (slitDisk b).indicator (slitHarmonicMeasure b)

open Classical in
/-- The limit of the stopped values up to time `T`. -/
noncomputable def stoppedLimit (b : ℝ) (w : ℝ≥0 → ℂ) (T : ℕ) : ℝ :=
  if ∃ t ≤ (T : ℝ≥0), w t ∉ slitDisk b then (if HitsCircleFirst b w then 1 else 0) else hExt b (w T)

theorem tendsto_stopped {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {w : ℝ≥0 → ℂ} (hw : Continuous w) (hw0 : w 0 ∈ slitDisk b)
    (T : ℕ) {σ : ℕ → ℝ≥0} (h1 : ∀ m, σ m ≤ T) (h2 : ∀ m, ∀ t < σ m, w t ∈ closure (inner b m))
    (h3 : ∀ m, σ m < T → w (σ m) ∉ inner b m) :
    Tendsto (fun m => hExt b (w (σ m))) atTop (𝓝 (stoppedLimit b w T)) := by
  classical
  by_cases hex : ∃ t ≤ (T : ℝ≥0), w t ∉ slitDisk b
  swap
  · have hin : ∀ t ≤ (T : ℝ≥0), w t ∈ slitDisk b := fun t ht => by
      by_contra h; exact hex ⟨t, ht, h⟩
    rw [stoppedLimit, ite_eq_right hex]
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_inner hw hin] with m hm
    have : σ m = T := le_antisymm (h1 m) (not_lt.1 fun hlt => h3 m hlt (hm _ (h1 m)))
    rw [this]
  obtain ⟨t₁, ht₁, hout⟩ := hex
  set S : Set ℝ≥0 := {t | w t ∉ slitDisk b} with hS
  have hSc : IsClosed S := (Paper1Revision46.isOpen_slitDisk b).isClosed_compl.preimage hw
  set τ := sInf S with hτ
  have hτS : w τ ∉ slitDisk b := hSc.csInf_mem ⟨t₁, hout⟩ (OrderBot.bddBelow _)
  have hτT : τ ≤ T := (csInf_le (OrderBot.bddBelow _) hout).trans ht₁
  have hbefore : ∀ t < τ, w t ∈ slitDisk b := fun t ht => by
    by_contra h; exact notMem_of_lt_csInf ht (OrderBot.bddBelow _) h
  have hτ0 : 0 < τ := pos_iff_ne_zero.2 fun h => hτS (h ▸ hw0)
  have hin0 : ∀ᶠ m : ℕ in atTop, w 0 ∈ inner b m := by
    filter_upwards [eventually_inner hw (a := 0) (fun t ht => by rwa [le_zero_iff.1 ht])] with m hm using hm 0 le_rfl
  have hσlt : ∀ᶠ m in atTop, σ m < τ := by
    filter_upwards [hin0] with m hm
    by_contra h
    push Not at h
    rcases h.lt_or_eq with hlt | heq
    · exact hτS (closure_inner_subset b m (h2 m τ hlt))
    · have hcl : IsClosed {t | w t ∈ closure (inner b m)} := isClosed_closure.preimage hw
      have hmem : τ ∈ closure (Iio τ) := by
        rw [closure_Iio' (a := τ) ⟨0, hτ0⟩]; exact mem_Iic.2 le_rfl
      exact hτS (closure_inner_subset b m (closure_minimal (fun t ht => h2 m t (heq ▸ ht)) hcl hmem))
  have hσgt : ∀ a < τ, ∀ᶠ m in atTop, a < σ m := by
    intro a ha
    filter_upwards [eventually_inner hw (a := a) (fun t ht => hbefore t (ht.trans_lt ha)), hσlt] with m hm hlt
    by_contra h
    push Not at h
    exact h3 m (hlt.trans_le hτT) (hm _ h)
  have hσlim : Tendsto σ atTop (𝓝 τ) :=
    tendsto_order.2 ⟨hσgt, fun a ha => hσlt.mono fun m hm => hm.trans ha⟩
  have hwlim : Tendsto (fun m => w (σ m)) atTop (𝓝[slitDisk b] (w τ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hw.tendsto τ).comp hσlim, hσlt.mono fun m hm => hbefore _ hm⟩
  have hcl : w τ ∈ closure (slitDisk b) := mem_closure_iff_nhdsWithin_neBot.2 (hwlim.neBot)
  have hspec := Paper1Revision46.slitHarmonicMeasure_spec hb hb1
  have heq : ∀ᶠ m in atTop, slitHarmonicMeasure b (w (σ m)) = hExt b (w (σ m)) :=
    hσlt.mono fun m hm => (indicator_of_mem (hbefore _ hm) _).symm
  rw [stoppedLimit, ite_eq_left ⟨τ, hτT, hτS⟩]
  rcases Paper1Revision46.mem_circle_or_slit_of_mem_closure hcl hτS with hc | hs
  · have hhit : HitsCircleFirst b w := by
      refine ⟨τ, hc, fun s hs hsl => ?_⟩
      rcases hs.lt_or_eq with h | rfl
      · exact (hbefore s h).2 hsl
      · have := Paper1Revision36.norm_le_of_mem_slitSet hsl
        linarith
    rw [ite_eq_left hhit]
    exact ((hspec.tendsto_outer _ hc).comp hwlim).congr' heq
  · have hhit : ¬ HitsCircleFirst b w := by
      rintro ⟨t, ht, hts⟩
      have : τ ≤ t := csInf_le (OrderBot.bddBelow _) fun h : w t ∈ slitDisk b => by
        have := h.1; linarith
      exact hts τ this hs
    rw [ite_eq_right hhit]
    exact ((hspec.tendsto_slit _ hs).comp hwlim).congr' heq

/-- If the path leaves the slit disk, the limits for large `T` are the indicator of the event. -/
theorem stoppedLimit_tendsto {b : ℝ} {w : ℝ≥0 → ℂ} (hex : ∃ t, w t ∉ slitDisk b) [Decidable (HitsCircleFirst b w)] :
    Tendsto (stoppedLimit b w) atTop (𝓝 (if HitsCircleFirst b w then 1 else 0)) := by
  obtain ⟨t, ht⟩ := hex
  refine Tendsto.congr' ?_ tendsto_const_nhds
  obtain ⟨N, hN⟩ := exists_nat_ge t
  filter_upwards [eventually_ge_atTop N] with T hT
  have hNT : (N : ℝ≥0) ≤ T := by exact_mod_cast hT
  have hex : ∃ s ≤ (T : ℝ≥0), w s ∉ slitDisk b := ⟨t, hN.trans hNT, ht⟩
  rw [stoppedLimit, ite_eq_left hex]
  congr

end Paper1Revision94D
