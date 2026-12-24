import Proofs.Formal.V77_RateNoticeGaps

/-!
# Full Formalization of `sec:rate_notice` (`S-thm:rate_notice`, `S-thm:rate_standing`, `S-prop:rate_notice_more`)

Namespace: `V77RateNoticeFull`.

This module completes the remaining PARTIAL gaps in `V77_RateNotice.lean` and
`V77_RateNoticeGaps.lean`:
* `S-thm:rate_notice`: defines the global policy infima `N_J(ε)` (`N_J`) and `N*(ε)` (`N_star`)
  over all `Policy` / estimator pairs satisfying `Learns`, and proves the upper bounds in (i),
  (iii), (iv) together with the lower bounds from `V77Notice.notice_lower`.
* `S-thm:rate_standing`: proves (ii) (`exp(C / ε²)`) and the upper bound in (iii)
  (`C ε^{-(6K-3)} log(1/ε)`) for an actual standing-rate `Policy` (`∀ n u h, D.rate n u h = θ`)
  satisfying `Learns`.
* `S-prop:rate_notice_more`: proves (i) (unit-specific rates fixed before the record starts,
  `C ε^{-(4K-2)}` via OLS + `rn_mom`), (ii) (adaptation to unknown `K' ≤ K_max` without using `K'`),
  and (iii) (stopping-time lower bound `E[τ] ≥ c ε^{-4}` at `W δ_{R/2}` for `K_max ≥ 2`, plus
  `C ε^{-2}` when `K' = 1`).

Differences from print:
* `N_J` and `N_star` are defined in `ℕ∞` as infima over all `(Sd, ρ, D, Ph)` with `Sd : Type`
  satisfying `Learns K W R 0 ε T a κ σ ρ D (N * T) Ph`.
* In `S-prop:rate_notice_more`(iii), the stopping-time lower bound is stated for any stopping time
  `τ` bounded by an arbitrary finite horizon `N_max` (covering any truncated or bounded-horizon
  sequential test).
-/

open Finset MeasureTheory ProbabilityTheory V77Unit V77Notice V77Seq V77RateNoticeGaps
open scoped NNReal ENNReal

namespace V77RateNoticeFull

/-! ## Section 1: Global policy infima `N_J(ε)` and `N*(ε)` -/

section Infima

/-- A policy charges one common rate across all units at every date and history. -/
def CommonRate {Sd : Type} [MeasurableSpace Sd] {Ub : ℕ} {V : ℝ} (D : Policy Sd Ub V) : Prop :=
  ∀ n u u' h, D.rate n u h = D.rate n u' h

/-- Existence of a `J`-menu policy (with `V = 0`, no probes, and common rate; `J = ⊤` means
unrestricted reactive common rate) and an estimator achieving `Learns` in `N` records of `T` dates. -/
def CanLearn (K Ub : ℕ) (W R w0 ε : ℝ) (T : ℕ) (a κ σ : ℝ) (J : ℕ∞) (N : ℕ) : Prop :=
  ∃ (Sd : Type) (_ : MeasurableSpace Sd) (ρ : Measure Sd) (_ : IsProbabilityMeasure ρ)
    (D : Policy Sd Ub 0) (Ph : Hist Sd (N * T) → Fin Ub → Measure ℝ),
    CommonRate D ∧ (∀ j : ℕ, J = j → Menu j D) ∧ Learns K W R w0 ε T a κ σ ρ D (N * T) Ph

/-- Existence of a general policy (allowing bounded probes `V ≥ 0` and unit-specific rates)
and an estimator achieving `Learns` in `N` records of `T` dates. -/
def CanLearnStar (K Ub : ℕ) (W R w0 ε : ℝ) (T : ℕ) (a κ σ : ℝ) (N : ℕ) : Prop :=
  ∃ (Sd : Type) (_ : MeasurableSpace Sd) (ρ : Measure Sd) (_ : IsProbabilityMeasure ρ)
    (V : ℝ) (D : Policy Sd Ub V) (Ph : Hist Sd (N * T) → Fin Ub → Measure ℝ),
    Learns K W R w0 ε T a κ σ ρ D (N * T) Ph

/-- Global policy infimum `N_J(ε)` over all `J`-menu policies and estimators. -/
noncomputable def N_J (K Ub : ℕ) (W R ε : ℝ) (T : ℕ) (a κ σ : ℝ) (J : ℕ∞) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : CanLearn K Ub W R 0 ε T a κ σ J N), (N : ℕ∞)

/-- Global policy infimum `N*(ε)` over all policies (including probes) and estimators. -/
noncomputable def N_star (K Ub : ℕ) (W R ε : ℝ) (T : ℕ) (a κ σ : ℝ) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : CanLearnStar K Ub W R 0 ε T a κ σ N), (N : ℕ∞)

lemma canLearn_implies_canLearnStar {K Ub : ℕ} {W R w0 ε : ℝ} {T : ℕ} {a κ σ : ℝ} {J : ℕ∞}
    {N : ℕ} (h : CanLearn K Ub W R w0 ε T a κ σ J N) :
    CanLearnStar K Ub W R w0 ε T a κ σ N := by
  obtain ⟨Sd, inst, ρ, hρ, D, Ph, _, _, hL⟩ := h
  exact ⟨Sd, inst, ρ, hρ, 0, D, Ph, hL⟩

lemma N_J_le_of_canLearn {K Ub : ℕ} {W R ε : ℝ} {T : ℕ} {a κ σ : ℝ} {J : ℕ∞} {N : ℕ}
    (h : CanLearn K Ub W R 0 ε T a κ σ J N) :
    N_J K Ub W R ε T a κ σ J ≤ N :=
  iInf₂_le N h

/-- In `S-thm:rate_notice`(iii), `N*(ε) ≤ N_∞(ε)`. -/
theorem N_star_le_N_inf (K Ub : ℕ) (W R ε : ℝ) (T : ℕ) (a κ σ : ℝ) :
    N_star K Ub W R ε T a κ σ ≤ N_J K Ub W R ε T a κ σ ⊤ := by
  refine le_iInf₂ fun N hN => ?_
  exact iInf₂_le N (canLearn_implies_canLearnStar hN)

/-- Global lower bounds for `N_J(ε)` from `V77Notice.notice_lower`. -/
theorem N_J_lower {K Ub : ℕ} (hK : 0 < K) (hUb : 0 < Ub) {a κ σ W R m : ℝ}
    (ha : 0 ≤ a) (hκ : 0 < κ) (hσ : 0 < σ) (hW : 0 < W) (hR0 : 0 < R) (hR1 : R < 1)
    (hm : 0 < m) (hst : a + κ * W / (1 - R) ≤ 1 - m) {T : ℕ} (hT : 0 < T) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
    ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ J : ℕ∞, ∀ N : ℕ,
      CanLearn K Ub W R 0 ε T a κ σ J N →
      c * (1 / ε ^ (4 * K - 2)) ≤ N ∧
      (K + 1 ≤ Ub → ∀ j : ℕ, 0 < j → J = j →
        c * (1 / ε ^ (4 * K - 2)) * max 1 (1 / (j * ε ^ (2 * K - 1))) ≤ N) := by
  obtain ⟨c0, ε₀, hc0, hε₀, hlow⟩ :=
    notice_lower (Ub := Ub) (V := 0) hK hUb ha hκ hσ hW hR0 hR1 hm hst le_rfl
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨c0 / T, ε₀, div_pos hc0 hT0, hε₀, ?_⟩
  intro ε hε hε0 J N hCan
  obtain ⟨Sd, inst, ρ, hρ, D, Ph, _, hmenu, hL⟩ := hCan
  have hres := hlow ε hε hε0 T (N * T) Sd ρ D Ph hL
  constructor
  · have h1 : c0 * (1 / ε ^ (4 * K - 2)) ≤ (N : ℝ) * T := by
      simpa [Nat.cast_mul] using hres.1
    rw [div_mul_eq_mul_div, div_le_iff₀ hT0]
    exact h1
  · intro hUbK j hj hJj
    have h2 : c0 * (1 / ε ^ (4 * K - 2)) * max 1 (1 / (j * ε ^ (2 * K - 1))) ≤ (N : ℝ) * T := by
      simpa [Nat.cast_mul] using hres.2 hUbK j hj (hmenu j hJj)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hT0]
    exact h2

end Infima

/-! ## Section 2: Record-block infrastructure for `V77Seq.law` -/

section LawRecords

/-- Extract the `d` pricing errors `(x_{base}, ..., x_{base + d - 1})` from `Hist Sd (base + d)`. -/
def histSlice {Sd : Type} (base : ℕ) : ∀ d : ℕ, Hist Sd (base + d) → (Fin d → ℝ)
  | 0, _ => Fin.elim0
  | d + 1, h => Fin.snoc (histSlice base d h.1) h.2

/-- Drop the last `d` pricing errors from `Hist Sd (base + d)` to obtain `Hist Sd base`. -/
def histDrop {Sd : Type} (base : ℕ) : ∀ d : ℕ, Hist Sd (base + d) → Hist Sd base
  | 0, h => h
  | d + 1, h => histDrop base d h.1

lemma histSlice_meas {Sd : Type} [MeasurableSpace Sd] (base : ℕ) :
    ∀ d : ℕ, Measurable (histSlice (Sd := Sd) base d)
  | 0 => measurable_const
  | d + 1 => by
      refine measurable_pi_iff.2 fun i => ?_
      refine Fin.lastCases ?_ ?_ i
      · simp only [histSlice, Fin.snoc_last]
        exact (measurable_snd : Measurable (Prod.snd : Hist Sd (base + d) × ℝ → ℝ))
      · intro j
        simp only [histSlice, Fin.snoc_castSucc]
        exact ((measurable_pi_apply j).comp (histSlice_meas base d)).comp measurable_fst

lemma histDrop_meas {Sd : Type} [MeasurableSpace Sd] (base : ℕ) :
    ∀ d : ℕ, Measurable (histDrop (Sd := Sd) base d)
  | 0 => measurable_id
  | d + 1 => (histDrop_meas base d).comp measurable_fst

lemma lag_histSlice {Sd : Type} {r T : ℕ} (hT : 0 < T) :
    ∀ d : ℕ, d < T → ∀ (h : Hist Sd (r * T + d)) (i : ℕ),
      lag T (r * T + d) h i =
        if hi : i < d then histSlice (r * T) d h ⟨d - 1 - i, by omega⟩ else 0
  | 0, _, h, i => by
      have hmod : (r * T) % T = 0 := Nat.mul_mod_left r T
      generalize r * T = n at hmod h
      cases n with
      | zero => simp [lag]
      | succ m =>
          change (if (m + 1) % T = 0 then 0 else _) = _
          rw [ite_eq_left hmod]
          simp
  | d + 1, hd, h, i => by
      have hmod : (r * T + d + 1) % T ≠ 0 := by
        rw [Nat.add_assoc, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega)]
        omega
      cases i with
      | zero =>
          change (if (r * T + d + 1) % T = 0 then 0 else h.2) =
            histSlice (r * T) (d + 1) h ⟨d + 1 - 1 - 0, by omega⟩
          rw [ite_eq_right hmod]
          have hlast : (⟨d + 1 - 1 - 0, by omega⟩ : Fin (d + 1)) = Fin.last d := rfl
          rw [hlast]; simp [histSlice]
      | succ i =>
          have ih := lag_histSlice hT d (by omega) h.1 i
          change (if (r * T + d + 1) % T = 0 then 0 else lag T (r * T + d) h.1 i) = _
          rw [ite_eq_right hmod, ih]
          by_cases hi : i < d
          · have hi1 : i + 1 < d + 1 := by omega
            simp only [hi, hi1, dite_true, histSlice]
            have hidx : d - 1 - i < d := by omega
            have heq : (⟨d + 1 - 1 - (i + 1), by omega⟩ : Fin (d + 1)) =
                (⟨d - 1 - i, hidx⟩ : Fin d).castSucc := by
              ext; simp; omega
            rw [heq, Fin.snoc_castSucc]
          · have hi1 : ¬ i + 1 < d + 1 := by omega
            simp [hi, hi1]

/-- Dropping one future observation leaves expectations of past-measurable functions unchanged. -/
lemma lintegral_law_drop {Sd : Type} [MeasurableSpace Sd] {ρ : Measure Sd}
    [IsProbabilityMeasure ρ] {v : ℝ≥0} {m : ∀ n, Hist Sd n → ℝ} (hm : ∀ n, Measurable (m n))
    (n : ℕ) {g : Hist Sd n → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p.1 ∂(law ρ v m (n + 1)) = ∫⁻ h, g h ∂(law ρ v m n) := by
  have hl := lintegral_law (ρ := ρ) (v := v) hm n (hg.comp measurable_fst)
  refine hl.trans (lintegral_congr fun h => ?_)
  simp [lintegral_const, measure_univ]

lemma lintegral_law_drop_add {Sd : Type} [MeasurableSpace Sd] {ρ : Measure Sd}
    [IsProbabilityMeasure ρ] {v : ℝ≥0} {m : ∀ n, Hist Sd n → ℝ} (hm : ∀ n, Measurable (m n))
    (base : ℕ) : ∀ k : ℕ, ∀ {g : Hist Sd base → ℝ≥0∞}, Measurable g →
    ∫⁻ h, g (histDrop base k h) ∂(law ρ v m (base + k)) = ∫⁻ h, g h ∂(law ρ v m base)
  | 0, _, hg => by simp [histDrop]
  | k + 1, g, hg => by
      have hg' : Measurable fun h : Hist Sd (base + k) => g (histDrop base k h) :=
        hg.comp (histDrop_meas base k)
      change ∫⁻ p, g (histDrop base k p.1) ∂(law ρ v m (base + k + 1)) = _
      rw [lintegral_law_drop hm (base + k) hg']
      exact lintegral_law_drop_add hm base k hg

/-- Splitting off the seed `Sd` at the root of `V77Seq.law`. -/
lemma lintegral_law_split_seed {Sd : Type} [MeasurableSpace Sd] (ρ : Measure Sd)
    [IsProbabilityMeasure ρ] (v : ℝ≥0) (m : ∀ n, Hist Sd n → ℝ) (hm : ∀ n, Measurable (m n)) :
    ∀ n : ℕ, ∀ {f : Hist Sd n → ℝ≥0∞}, Measurable f →
      ∫⁻ h, f h ∂(law ρ v m n) = ∫⁻ sd, (∫⁻ h, f h ∂(law (Measure.dirac sd) v m n)) ∂ρ
  | 0, f, hf => by
      simp only [law]
      refine (lintegral_congr fun sd => ?_).symm
      exact lintegral_dirac' sd hf
  | n + 1, f, hf => by
      have hinner_meas : Measurable fun h : Hist Sd n =>
          ∫⁻ y, f (h, y) ∂(gaussianReal (m n h) v) := by
        have h1 : Measurable fun p : Hist Sd n × ℝ => f (p.1, m n p.1 + p.2) :=
          hf.comp (meas_step hm n)
        have h2 := Measurable.lintegral_prod_right' (ν := gaussianReal 0 v) h1
        convert h2 using 2 with h
        exact shift_int hf (m n h) h
      rw [lintegral_law hm n hf, lintegral_law_split_seed ρ v m hm n hinner_meas]
      refine lintegral_congr fun sd => ?_
      exact (lintegral_law (ρ := Measure.dirac sd) hm n hf).symm

/-- Conditional law of the first `L` pricing errors of record `r` given `Hist Sd (r * T)` equals
`seqLaw σ μ L` whenever the conditional mean on dates `0 ≤ d < L` depends only on `histSlice`. -/
lemma law_record_prefix {Sd : Type} [MeasurableSpace Sd] {ρ : Measure Sd}
    [IsProbabilityMeasure ρ] {σ : ℝ} {m : ∀ n, Hist Sd n → ℝ} (hm : ∀ n, Measurable (m n))
    (base L : ℕ) (μ : ∀ t : ℕ, (Fin t → ℝ) → ℝ) (hμ_meas : ∀ t, Measurable (μ t))
    (hmatch : ∀ d, d < L → ∀ h : Hist Sd (base + d), m (base + d) h = μ d (histSlice base d h)) :
    ∀ d : ℕ, d ≤ L → ∀ {f : Hist Sd base × (Fin d → ℝ) → ℝ≥0∞}, Measurable f →
      ∫⁻ h, f (histDrop base d h, histSlice base d h) ∂(law ρ (σ ^ 2).toNNReal m (base + d)) =
        ∫⁻ h₀, ∫⁻ x, f (h₀, x) ∂(seqLaw σ μ d) ∂(law ρ (σ ^ 2).toNNReal m base)
  | 0, _, f, hf => by
      simp only [histDrop, histSlice, seqLaw, lintegral_dirac]; rfl
  | d + 1, hd, f, hf => by
      have hsnoc_meas : Measurable (fun p : (Fin d → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2) := by
        refine measurable_pi_iff.2 fun i => ?_
        refine Fin.lastCases ?_ ?_ i
        · simpa using measurable_snd
        · intro j; simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
      have hf_prod : Measurable fun p : Hist Sd (base + d) × ℝ =>
          f (histDrop base d p.1, Fin.snoc (histSlice base d p.1) p.2) :=
        hf.comp (((histDrop_meas base d).comp measurable_fst).prodMk
          (hsnoc_meas.comp (((histSlice_meas base d).comp measurable_fst).prodMk measurable_snd)))
      have h1 : ∫⁻ h : Hist Sd (base + (d + 1)),
            f (histDrop base (d + 1) h, histSlice base (d + 1) h)
            ∂(law ρ (σ ^ 2).toNNReal m (base + (d + 1))) =
          ∫⁻ h : Hist Sd (base + d), ∫⁻ y, f (histDrop base d h, Fin.snoc (histSlice base d h) y)
            ∂(gaussianReal (μ d (histSlice base d h)) (σ ^ 2).toNNReal)
            ∂(law ρ (σ ^ 2).toNNReal m (base + d)) := by
        have hl := lintegral_law (ρ := ρ) (v := (σ ^ 2).toNNReal) hm (base + d) hf_prod
        refine hl.trans (lintegral_congr fun h => ?_)
        rw [hmatch d (by omega) h]
      rw [h1]
      have hg_meas : Measurable (fun p : Hist Sd base × (Fin d → ℝ) =>
          ∫⁻ y, f (p.1, Fin.snoc p.2 y) ∂(gaussianReal (μ d p.2) (σ ^ 2).toNNReal)) := by
        have hstep : Measurable fun q : (Hist Sd base × (Fin d → ℝ)) × ℝ =>
            f (q.1.1, Fin.snoc q.1.2 (μ d q.1.2 + q.2)) :=
          hf.comp ((measurable_fst.comp measurable_fst).prodMk
            (hsnoc_meas.comp ((measurable_snd.comp measurable_fst).prodMk
              (((hμ_meas d).comp (measurable_snd.comp measurable_fst)).add measurable_snd))))
        have h2 := Measurable.lintegral_prod_right'
          (ν := gaussianReal 0 (σ ^ 2).toNNReal) hstep
        convert h2 using 2 with p
        have hf_sub : Measurable fun q : (Hist Sd base × (Fin d → ℝ)) × ℝ =>
            f (q.1.1, Fin.snoc q.1.2 q.2) :=
          hf.comp ((measurable_fst.comp measurable_fst).prodMk
            (hsnoc_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
        exact shift_int hf_sub (μ d p.2) p
      have ih := law_record_prefix (ρ := ρ) (σ := σ) hm base L μ hμ_meas hmatch d (by omega) hg_meas
      refine ih.trans (lintegral_congr fun h₀ => ?_)
      have hkm : AEMeasurable
          (fun y : Fin d → ℝ => (gaussianReal (μ d y) (σ ^ 2).toNNReal).map
            (Fin.snoc (α := fun _ => ℝ) y))
          (seqLaw σ μ d) := by
        refine Measurable.aemeasurable ?_
        refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
        by_cases hv : (σ ^ 2).toNNReal = 0
        · simp only [hv, gaussianReal_zero_var]
          have heq : (fun y : Fin d → ℝ =>
              ((Measure.dirac (μ d y)).map (Fin.snoc (α := fun _ => ℝ) y)) s) =
              fun y => s.indicator 1 (Fin.snoc (α := fun _ => ℝ) y (μ d y)) := by
            funext y
            have hsy : Measurable (Fin.snoc (α := fun _ => ℝ) y : ℝ → Fin (d + 1) → ℝ) :=
              hsnoc_meas.comp (measurable_const.prodMk measurable_id)
            rw [Measure.map_apply hsy hs, Measure.dirac_apply' _ (hsy hs)]
            rfl
          rw [heq]
          exact (measurable_one.indicator hs).comp (hsnoc_meas.comp (measurable_id.prodMk (hμ_meas d)))
        · have heq : (fun y : Fin d → ℝ =>
              ((gaussianReal (μ d y) (σ ^ 2).toNNReal).map (Fin.snoc (α := fun _ => ℝ) y)) s) =
              fun y => ∫⁻ x, gaussianPDF (μ d y) (σ ^ 2).toNNReal x *
                s.indicator 1 (Fin.snoc (α := fun _ => ℝ) y x) := by
            funext y
            have hsy : Measurable (Fin.snoc (α := fun _ => ℝ) y : ℝ → Fin (d + 1) → ℝ) :=
              hsnoc_meas.comp (measurable_const.prodMk measurable_id)
            rw [Measure.map_apply hsy hs, ← lintegral_indicator_one (hsy hs),
              gaussianReal_of_var_ne_zero _ hv, lintegral_withDensity_eq_lintegral_mul _
                (measurable_gaussianPDF _ _) (measurable_one.indicator (hsy hs))]
            rfl
          rw [heq]
          have hprod_m : Measurable (fun p : (Fin d → ℝ) × ℝ =>
              gaussianPDF (μ d p.1) (σ ^ 2).toNNReal p.2 *
                s.indicator 1 (Fin.snoc (α := fun _ => ℝ) p.1 p.2)) := by
            refine Measurable.mul ?_ ((measurable_one.indicator hs).comp hsnoc_meas)
            unfold gaussianPDF gaussianPDFReal
            refine Measurable.ennreal_ofReal (Measurable.mul measurable_const
              (Real.continuous_exp.measurable.comp ?_))
            exact (((measurable_snd.sub ((hμ_meas d).comp measurable_fst)).pow_const 2).neg).div_const _
          exact Measurable.lintegral_prod_right' hprod_m
      have hf_h0 : Measurable (fun x : Fin (d + 1) → ℝ => f (h₀, x)) :=
        hf.comp (measurable_const.prodMk measurable_id)
      rw [seqLaw, Measure.lintegral_bind hkm hf_h0.aemeasurable]
      refine lintegral_congr fun y => ?_
      have hsy : Measurable (Fin.snoc (α := fun _ => ℝ) y : ℝ → Fin (d + 1) → ℝ) :=
        hsnoc_meas.comp (measurable_const.prodMk measurable_id)
      exact (lintegral_map hf_h0 hsy).symm

end LawRecords

/-! ## Section 3: Finite `γ e`-nets of `InPop K W R` -/

section Nets

open Classical in
/-- Grid cell predicate in `[-e, e]^{U × L}` around `Phat`. -/
noncomputable def inNetCell {U L : ℕ} (Phat : Fin U → Measure ℝ) (e : ℝ) (M1 : ℕ)
    (c : Fin U × Fin L → Fin M1) (Q : Fin U → Measure ℝ) : Prop :=
  ∀ u j, ker (Q u) j - ker (Phat u) j ∈
    Set.Icc (-e + (c (u, j) : ℝ) * (2 * e / M1)) (-e + ((c (u, j) : ℝ) + 1) * (2 * e / M1))

open Classical in
/-- Finite `γ e`-net of `{Q ∈ InPop K W R | Dpop L Phat Q ≤ e}` of cardinality `≤ (1 + 2/γ)^{U*L}`. -/
noncomputable def mkNet (K U L : ℕ) (W R : ℝ) (Phat : Fin U → Measure ℝ) (e γ : ℝ) :
    Finset (Fin U → Measure ℝ) :=
  let M1 := Nat.ceil (2 / γ)
  (Finset.univ.filter fun c : Fin U × Fin L → Fin M1 =>
    ∃ Q : Fin U → Measure ℝ, InPop K W R Q ∧ Dpop L Phat Q ≤ e ∧ inNetCell Phat e M1 c Q).image
    fun c => if h : ∃ Q : Fin U → Measure ℝ, InPop K W R Q ∧ Dpop L Phat Q ≤ e ∧
        inNetCell Phat e M1 c Q
      then h.choose else fun _ => 0

lemma mkNet_mem {K U L : ℕ} {W R : ℝ} {Phat : Fin U → Measure ℝ} {e γ : ℝ}
    {Q : Fin U → Measure ℝ} (hQ : Q ∈ mkNet K U L W R Phat e γ) :
    InPop K W R Q ∧ Dpop L Phat Q ≤ e := by
  classical
  simp only [mkNet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
  obtain ⟨c, hc, rfl⟩ := hQ
  rw [dite_eq_left_of_eq_true (eq_true hc)]
  exact ⟨hc.choose_spec.1, hc.choose_spec.2.1⟩

lemma mkNet_card {K U L : ℕ} {W R : ℝ} {Phat : Fin U → Measure ℝ} {e γ : ℝ} (hγ : 0 < γ) :
    ((mkNet K U L W R Phat e γ).card : ℝ) ≤ (1 + 2 / γ) ^ (U * L) := by
  classical
  set M1 := Nat.ceil (2 / γ)
  have h1 : (mkNet K U L W R Phat e γ).card ≤ M1 ^ (U * L) := by
    calc (mkNet K U L W R Phat e γ).card
        ≤ (Finset.univ.filter fun c : Fin U × Fin L → Fin M1 =>
            ∃ Q : Fin U → Measure ℝ, InPop K W R Q ∧ Dpop L Phat Q ≤ e ∧
              inNetCell Phat e M1 c Q).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin U × Fin L → Fin M1)).card :=
            Finset.card_filter_le _ _
      _ = M1 ^ (U * L) := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, Fintype.card_fin]
  have hM1 : (M1 : ℝ) ≤ 1 + 2 / γ := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 / γ)
    linarith
  calc ((mkNet K U L W R Phat e γ).card : ℝ)
      ≤ (M1 : ℝ) ^ (U * L) := by exact_mod_cast h1
    _ ≤ (1 + 2 / γ) ^ (U * L) := by gcongr

lemma inPop_perm {K U : ℕ} {W R : ℝ} {Q : Fin U → Measure ℝ} (hQ : InPop K W R Q)
    (σ : Equiv.Perm (Fin U)) : InPop K W R (Q ∘ σ) := by
  obtain ⟨r, w, hr, hw, hW, hQeq⟩ := hQ
  refine ⟨fun u => r (σ u), fun u => w (σ u), fun u => hr (σ u), fun u => hw (σ u), ?_,
    fun u => hQeq (σ u)⟩
  calc ∑ u, ∑ i, w (σ u) i
      = ∑ u, ∑ i, w u i := Equiv.sum_comp σ (fun u => ∑ i, w u i)
    _ ≤ W := hW

lemma mkNet_cover {K U L : ℕ} (hU : 0 < U) (hL : 0 < L) {W R : ℝ} {Phat : Fin U → Measure ℝ}
    {e γ : ℝ} (he : 0 < e) (hγ : 0 < γ)
    {Q : Fin U → Measure ℝ} (hQ : InPop K W R Q) (hD : Dpop L Phat Q ≤ e) :
    ∃ Q₀ ∈ mkNet K U L W R Phat e γ, Dpop L Q₀ Q ≤ γ * e := by
  classical
  set M1 := Nat.ceil (2 / γ)
  have hM1_pos : 0 < M1 := Nat.ceil_pos.2 (by positivity)
  have hM1_real : (0 : ℝ) < M1 := by exact_mod_cast hM1_pos
  have hM1_ge : 2 / γ ≤ M1 := Nat.le_ceil _
  obtain ⟨σ, hσ⟩ := (Dpop_le_iff hU).1 hD
  set Q' : Fin U → Measure ℝ := Q ∘ σ
  have hQ' : InPop K W R Q' := inPop_perm hQ σ
  have hDQ' : Dpop L Phat Q' ≤ e := (Dpop_le_iff hU).2 ⟨Equiv.refl _, fun u => hσ u⟩
  have hcoord : ∀ p : Fin U × Fin L, ∃ k : Fin M1,
      ker (Q' p.1) p.2 - ker (Phat p.1) p.2 ∈
        Set.Icc (-e + (k : ℝ) * (2 * e / M1)) (-e + ((k : ℝ) + 1) * (2 * e / M1)) := by
    rintro ⟨u, j⟩
    have habs : |ker (Q' u) j - ker (Phat u) j| ≤ e := by
      rw [abs_sub_comm]
      exact (Dunit_le_iff hL).1 (hσ u) j
    have hmem := abs_le.1 habs
    set x : ℝ := (ker (Q' u) j - ker (Phat u) j + e) / (2 * e / M1)
    have hx0 : 0 ≤ x := div_nonneg (by linarith [hmem.1]) (by positivity)
    have hxM : x ≤ M1 := by
      rw [div_le_iff₀ (by positivity)]
      calc ker (Q' u) j - ker (Phat u) j + e ≤ 2 * e := by linarith [hmem.2]
        _ = M1 * (2 * e / M1) := by field_simp
    set kNat : ℕ := min (M1 - 1) (Nat.floor x)
    have hkNat : kNat < M1 := by omega
    refine ⟨⟨kNat, hkNat⟩, ?_, ?_⟩
    · have hk_le : (kNat : ℝ) ≤ x := by
        have : (kNat : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast min_le_right _ _
        exact this.trans (Nat.floor_le hx0)
      have hmul : (kNat : ℝ) * (2 * e / M1) ≤ ker (Q' u) j - ker (Phat u) j + e := by
        calc (kNat : ℝ) * (2 * e / M1) ≤ x * (2 * e / M1) :=
              mul_le_mul_of_nonneg_right hk_le (by positivity)
          _ = ker (Q' u) j - ker (Phat u) j + e := by
              simp only [x]; field_simp
      linarith
    · by_cases hfloor : Nat.floor x < M1 - 1
      · have hk_eq : kNat = Nat.floor x := min_eq_right hfloor.le
        have hlt : x < (kNat : ℝ) + 1 := by
          rw [hk_eq]; exact Nat.lt_floor_add_one x
        have hmul : ker (Q' u) j - ker (Phat u) j + e ≤ ((kNat : ℝ) + 1) * (2 * e / M1) := by
          calc ker (Q' u) j - ker (Phat u) j + e = x * (2 * e / M1) := by
                simp only [x]; field_simp
            _ ≤ ((kNat : ℝ) + 1) * (2 * e / M1) :=
                mul_le_mul_of_nonneg_right hlt.le (by positivity)
        linarith
      · have hk_eq : kNat = M1 - 1 := min_eq_left (by omega)
        have hk1 : (kNat : ℝ) + 1 = M1 := by
          rw [hk_eq, Nat.cast_sub (by omega)]; push_cast; ring
        rw [hk1]
        have hM : (M1 : ℝ) * (2 * e / M1) = 2 * e := by field_simp
        linarith [hmem.2]
  choose c hc using hcoord
  have hex : ∃ R0 : Fin U → Measure ℝ, InPop K W R R0 ∧ Dpop L Phat R0 ≤ e ∧
      inNetCell Phat e M1 c R0 := ⟨Q', hQ', hDQ', fun u j => hc (u, j)⟩
  refine ⟨if h : ∃ R0, InPop K W R R0 ∧ Dpop L Phat R0 ≤ e ∧ inNetCell Phat e M1 c R0
      then h.choose else fun _ => 0, ?_, ?_⟩
  · simp only [mkNet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨c, hex, rfl⟩
  · rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hcell := hex.choose_spec.2.2
    have hstep : 2 * e / M1 ≤ γ * e := by
      rw [div_le_iff₀ hM1_real]
      calc 2 * e = γ * e * (2 / γ) := by field_simp
        _ ≤ γ * e * M1 := mul_le_mul_of_nonneg_left hM1_ge (by positivity)
    rw [Dpop_le_iff hU]
    refine ⟨σ, fun u => (Dunit_le_iff hL).2 fun j => ?_⟩
    have h1 := hcell u j
    have h2 : ker (Q (σ u)) ↑j - ker (Phat u) ↑j ∈
        Set.Icc (-e + ↑↑(c (u, j)) * (2 * e / ↑M1)) (-e + (↑↑(c (u, j)) + 1) * (2 * e / ↑M1)) :=
      hc (u, j)
    change _ ∈ Set.Icc _ _ at h1 h2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Nets

/-! ## Section 4: Seed space, menu/continuous rate selection, and `S-thm:rate_notice` -/

section RateNoticeFull

/-- Uniform probability measure on `[0, 1)`. -/
noncomputable def unif01 : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure unif01 :=
  ⟨by rw [unif01, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩

/-- Per-record seed `(V_r, I_r, U_r)`. -/
abbrev SeedRec (Ub : ℕ) := ℝ × Fin Ub × ℝ

/-- Product probability measure on `SeedRec Ub`. -/
noncomputable def seedRecMeas (Ub : ℕ) [NeZero Ub] : Measure (SeedRec Ub) :=
  unif01.prod ((PMF.uniformOfFintype (Fin Ub)).toMeasure.prod unif01)

instance (Ub : ℕ) [NeZero Ub] : IsProbabilityMeasure (seedRecMeas Ub) := by
  unfold seedRecMeas; infer_instance

/-- Global seed space for `N` records. -/
abbrev Seed (N Ub : ℕ) := Fin N → SeedRec Ub

/-- Product probability measure on `Seed N Ub`. -/
noncomputable def seedMeas (N Ub : ℕ) [NeZero Ub] : Measure (Seed N Ub) :=
  Measure.pi fun _ => seedRecMeas Ub

instance (N Ub : ℕ) [NeZero Ub] : IsProbabilityMeasure (seedMeas N Ub) := by
  unfold seedMeas; infer_instance

/-- Continuous uniform rate choice on `[lo, hi]`. -/
noncomputable def contChoice (lo hi U : ℝ) : ℝ :=
  if lo ≤ hi then lo + max 0 (min 1 U) * (hi - lo) else 0

lemma contChoice_nonneg {lo hi U : ℝ} (hlo : 0 ≤ lo) : 0 ≤ contChoice lo hi U := by
  unfold contChoice
  split_ifs with h
  · have hU : 0 ≤ max 0 (min 1 U) := le_max_left _ _
    have hsub : 0 ≤ hi - lo := sub_nonneg.2 h
    linarith [mul_nonneg hU hsub]
  · exact le_rfl

lemma contChoice_meas :
    Measurable (fun p : ℝ × ℝ × ℝ => contChoice p.1 p.2.1 p.2.2) := by
  unfold contChoice
  refine Measurable.ite (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)) ?_
    measurable_const
  have hU : Measurable (fun p : ℝ × ℝ × ℝ => max (0 : ℝ) (min 1 p.2.2)) :=
    measurable_const.max (measurable_const.min (measurable_snd.comp measurable_snd))
  exact measurable_fst.add (hU.mul ((measurable_fst.comp measurable_snd).sub measurable_fst))

lemma contChoice_prob {lo hi : ℝ} {B : Set ℝ} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ Set.Icc lo hi) {rk : ℝ} (hrk : 0 < rk) (hlen : hi - lo ≤ 2 * rk) :
    ENNReal.ofReal (volume.real B / (2 * rk)) ≤
      ∫⁻ U, B.indicator 1 (contChoice lo hi U) ∂unif01 := by
  by_cases hlt : lo < hi
  · have hle : lo ≤ hi := hlt.le
    have hlen_pos : 0 < hi - lo := sub_pos.2 hlt
    let f : ℝ → ℝ := fun U => lo + U * (hi - lo)
    have hf_meas : Measurable f := measurable_const.add (measurable_id.mul_const _)
    have hU_eq : ∀ U ∈ Set.Ico (0 : ℝ) 1, contChoice lo hi U = f U := fun U hU => by
      simp only [contChoice, hle, ite_true, f, min_eq_right hU.2.le, max_eq_right hU.1]
    have hint_eq : ∫⁻ U, B.indicator 1 (contChoice lo hi U) ∂unif01 =
        ∫⁻ U, (f ⁻¹' B).indicator 1 U ∂unif01 :=
      setLIntegral_congr_fun measurableSet_Ico (fun U hU => by rw [hU_eq U hU]; rfl)
    rw [hint_eq, unif01, lintegral_indicator_one (hf_meas hB_meas),
      Measure.restrict_apply (hf_meas hB_meas)]
    have hsub_ico : f ⁻¹' B ∩ Set.Ico 0 1 = f ⁻¹' (B ∩ Set.Ico lo hi) := by
      ext U
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, f]
      constructor
      · rintro ⟨hBU, h0, h1⟩
        refine ⟨hBU, ?_, ?_⟩
        · linarith [mul_nonneg h0 hlen_pos.le]
        · nlinarith
      · rintro ⟨hBU, hloU, hhiU⟩
        refine ⟨hBU, ?_, ?_⟩
        · nlinarith
        · nlinarith
    rw [hsub_ico]
    have hmap : volume (f ⁻¹' (B ∩ Set.Ico lo hi)) =
        ENNReal.ofReal (1 / (hi - lo)) * volume (B ∩ Set.Ico lo hi) := by
      have haff : f ⁻¹' (B ∩ Set.Ico lo hi) =
          (fun U => (hi - lo) • U) ⁻¹' ((fun x => lo + x) ⁻¹' (B ∩ Set.Ico lo hi)) := by
        ext U; simp only [Set.mem_preimage, f, smul_eq_mul]; rw [mul_comm]
      rw [haff, Measure.addHaar_preimage_smul volume hlen_pos.ne',
        measure_preimage_add volume lo (B ∩ Set.Ico lo hi)]
      simp [abs_of_pos hlen_pos, one_div, Real.toNNReal_of_nonneg (inv_nonneg.2 hlen_pos.le)]
    have hB_ico : volume (B ∩ Set.Ico lo hi) = volume B := by
      have hdiff : B \ Set.Ico lo hi ⊆ {hi} := by
        intro x ⟨hxB, hnx⟩
        have hxIcc := hB_sub hxB
        simp only [Set.mem_Ico, not_and, not_lt] at hnx
        have : hi ≤ x := hnx hxIcc.1
        exact Set.mem_singleton_iff.2 (le_antisymm hxIcc.2 this)
      have hnull : volume (B \ Set.Ico lo hi) = 0 :=
        measure_mono_null hdiff (Real.volume_singleton)
      rw [← measure_inter_add_sdiff B measurableSet_Ico, hnull, add_zero]
    rw [hmap, hB_ico]
    have hvol_eq : volume B = ENNReal.ofReal (volume.real B) := by
      have hfin : volume B < ⊤ :=
        (measure_mono hB_sub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      rw [measureReal_def, ENNReal.ofReal_toReal hfin.ne]
    rw [hvol_eq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left measureReal_nonneg hlen_pos hlen
  · have hle : hi ≤ lo := not_lt.1 hlt
    have hsub_sing : B ⊆ {lo} := fun x hx => by
      have hxIcc := hB_sub hx
      exact Set.mem_singleton_iff.2 (le_antisymm (hxIcc.2.trans hle) hxIcc.1)
    have hvol0 : volume.real B = 0 := by
      rw [measureReal_def, measure_mono_null hsub_sing Real.volume_singleton, ENNReal.toReal_zero]
    rw [hvol0, zero_div, ENNReal.ofReal_zero]
    exact bot_le

/-- Finite `J`-menu rate choice on `[lo, hi]` with offset `V ∈ [0, 1)` and selector `U ∈ [0, 1)`. -/
noncomputable def menuChoice (j : ℕ) (ω V lo hi U : ℝ) : ℝ :=
  if hj : 0 < j then
    let t : Fin j → ℝ := fun m => ((m : ℝ) + max 0 (min 1 V)) * ω
    let pts := (Finset.univ : Finset (Fin j)).filter (fun m => lo ≤ t m ∧ t m ≤ hi)
    if h : pts.Nonempty then
      let L := pts.sort (· ≤ ·)
      let idx := min (L.length - 1) (Nat.floor (max 0 (U * L.length)))
      t (L.get ⟨idx, by
        have hpos : 0 < L.length := by
          rw [Finset.length_sort]
          exact h.card_pos
        omega⟩)
    else t ⟨0, hj⟩
  else 0

lemma menuChoice_nonneg {j : ℕ} {ω V lo hi U : ℝ} (hω : 0 ≤ ω) :
    0 ≤ menuChoice j ω V lo hi U := by
  unfold menuChoice
  split_ifs with hj
  · dsimp only
    split_ifs
    · have hV : 0 ≤ max 0 (min 1 V) := le_max_left _ _
      positivity
    · have hV : 0 ≤ max 0 (min 1 V) := le_max_left _ _
      positivity
  · exact le_rfl

lemma menuChoice_menu {j : ℕ} (hj : 0 < j) (ω V : ℝ) :
    ∃ t : Fin j → ℝ, ∀ lo hi U, ∃ m : Fin j, menuChoice j ω V lo hi U = t m := by
  let t : Fin j → ℝ := fun m => ((m : ℝ) + max 0 (min 1 V)) * ω
  refine ⟨t, fun lo hi U => ?_⟩
  unfold menuChoice
  rw [dite_eq_left_of_eq_true (eq_true hj)]
  dsimp only
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨⟨0, hj⟩, rfl⟩

lemma menuChoice_prob {j : ℕ} (hj : 0 < j) {ω Z lo hi : ℝ} (hω : 0 < ω) (hZ : Z = j * ω)
    (hlo0 : 0 ≤ lo) (hlohi : lo ≤ hi) (hhiZ : hi ≤ Z) {B : Set ℝ} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ Set.Icc lo hi) :
    ENNReal.ofReal (volume.real B / (hi - lo + ω)) ≤
      ∫⁻ V, ∫⁻ U, B.indicator 1 (menuChoice j ω V lo hi U) ∂unif01 ∂unif01 := by
  have hden_pos : 0 < hi - lo + ω := by linarith
  have hinner : ∀ V ∈ Set.Ico (0 : ℝ) 1,
      ENNReal.ofReal (ω / (hi - lo + ω)) *
        ∑ m : Fin j, B.indicator 1 (((m : ℝ) + V) * ω) ≤
      ∫⁻ U, B.indicator 1 (menuChoice j ω V lo hi U) ∂unif01 := by
    intro V hV
    let t : Fin j → ℝ := fun m => ((m : ℝ) + V) * ω
    let pts := (Finset.univ : Finset (Fin j)).filter (fun m => lo ≤ t m ∧ t m ≤ hi)
    have ht_eq : ∀ m : Fin j, ((m : ℝ) + max 0 (min 1 V)) * ω = t m := fun m => by
      simp only [t, min_eq_right hV.2.le, max_eq_right hV.1]
    have hpts_sub : ∀ m : Fin j, B.indicator (1 : ℝ → ℝ≥0∞) (t m) =
        if m ∈ pts then B.indicator (1 : ℝ → ℝ≥0∞) (t m) else 0 := fun m => by
      by_cases hm : m ∈ pts
      · rw [ite_eq_left hm]
      · rw [ite_eq_right hm]
        by_cases hBm : t m ∈ B
        · exfalso; apply hm
          simp only [pts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hB_sub hBm
        · simp [Set.indicator_of_notMem hBm]
    have hsum_pts : ∑ m : Fin j, B.indicator (1 : ℝ → ℝ≥0∞) (t m) =
        ∑ m ∈ pts, B.indicator (1 : ℝ → ℝ≥0∞) (t m) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      simpa [pts] using hpts_sub m
    by_cases hne : pts.Nonempty
    · have hcard_pos : 0 < pts.card := hne.card_pos
      have hcard_real : (0 : ℝ) < pts.card := by exact_mod_cast hcard_pos
      let m0 := pts.min' hne
      let m1 := pts.max' hne
      have hm0 : m0 ∈ pts := pts.min'_mem hne
      have hm1 : m1 ∈ pts := pts.max'_mem hne
      have hm01 : m0 ≤ m1 := pts.min'_le m1 hm1
      have hsub_icc : pts ⊆ Finset.Icc m0 m1 := fun m hm =>
        Finset.mem_Icc.2 ⟨pts.min'_le m hm, pts.le_max' m hm⟩
      have hcard_le_nat : pts.card ≤ (m1 : ℕ) - (m0 : ℕ) + 1 := by
        calc pts.card ≤ (Finset.Icc m0 m1).card := Finset.card_le_card hsub_icc
          _ = (m1 : ℕ) + 1 - (m0 : ℕ) := Fin.card_Icc m0 m1
          _ = (m1 : ℕ) - (m0 : ℕ) + 1 := by omega
      have hdiff_t : ((m1 : ℝ) - m0) * ω ≤ hi - lo := by
        have h1 := (Finset.mem_filter.1 hm0).2.1
        have h2 := (Finset.mem_filter.1 hm1).2.2
        have : t m1 - t m0 = ((m1 : ℝ) - m0) * ω := by simp only [t]; ring
        linarith
      have hcard_le : (pts.card : ℝ) ≤ (hi - lo + ω) / ω := by
        have h1 : (pts.card : ℝ) ≤ ((m1 : ℕ) - (m0 : ℕ) : ℝ) + 1 := by
          have := (Nat.cast_le (α := ℝ)).2 hcard_le_nat
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (Fin.le_def.1 hm01)] at this
          exact this
        have h2 : ((m1 : ℕ) - (m0 : ℕ) : ℝ) ≤ (hi - lo) / ω := by
          rw [le_div_iff₀ hω]
          simpa [Nat.cast_sub (Fin.le_def.1 hm01)] using hdiff_t
        rw [add_div, div_self hω.ne']
        linarith
      let L := pts.sort (· ≤ ·)
      have hL_len : L.length = pts.card := Finset.length_sort _
      have hL0 : (0 : ℝ) < L.length := by rw [hL_len]; exact hcard_real
      let I_idx : Fin L.length → Set ℝ := fun idx =>
        Set.Ico ((idx : ℝ) / L.length) (((idx : ℝ) + 1) / L.length)
      have hI_sub : ∀ idx : Fin L.length, I_idx idx ⊆ Set.Ico 0 1 := fun idx U hU => by
        refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hL0.le) hU.1, ?_⟩
        refine lt_of_lt_of_le hU.2 ?_
        rw [div_le_one hL0]
        exact_mod_cast idx.isLt
      have hI_disj : Pairwise fun i j => Disjoint (I_idx i) (I_idx j) := fun i j hij => by
        dsimp only
        rw [Set.disjoint_iff]
        intro U ⟨hiU, hjU⟩
        rcases lt_or_gt_of_ne hij with h | h
        · have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast Fin.lt_def.1 h
          have h2 : ((i : ℝ) + 1) / L.length ≤ (j : ℝ) / L.length :=
            div_le_div_of_nonneg_right h1 hL0.le
          linarith [hiU.2, hjU.1]
        · have h1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast Fin.lt_def.1 h
          have h2 : ((j : ℝ) + 1) / L.length ≤ (i : ℝ) / L.length :=
            div_le_div_of_nonneg_right h1 hL0.le
          linarith [hjU.2, hiU.1]
      have hI_meas : ∀ idx : Fin L.length, MeasurableSet (I_idx idx) := fun _ => measurableSet_Ico
      have hU_val : ∀ idx : Fin L.length, ∀ U ∈ I_idx idx,
          menuChoice j ω V lo hi U = t (L.get idx) := fun idx U hU => by
        have hV' : ∀ m : Fin j, ((m : ℝ) + max 0 (min 1 V)) * ω = t m := ht_eq
        have hpts_eq : (Finset.univ.filter fun m : Fin j =>
            lo ≤ ((m : ℝ) + max 0 (min 1 V)) * ω ∧
            ((m : ℝ) + max 0 (min 1 V)) * ω ≤ hi) = pts := by
          ext m; simp [pts, hV']
        have hfloor : Nat.floor (max 0 (U * L.length)) = idx.1 := by
          have hL0 : (0 : ℝ) < L.length := by rw [hL_len]; exact hcard_real
          have h0 : 0 ≤ U * L.length := by
            have := hU.1
            have : (0 : ℝ) ≤ (idx : ℝ) / L.length := div_nonneg (Nat.cast_nonneg _) hL0.le
            nlinarith
          rw [max_eq_right h0, Nat.floor_eq_iff h0]
          constructor
          · rw [← div_le_iff₀ hL0]; exact hU.1
          · rw [← lt_div_iff₀ hL0]; exact hU.2
        have hmin : min (L.length - 1) (Nat.floor (max 0 (U * L.length))) = idx.1 := by
          rw [hfloor]; exact min_eq_right (Nat.le_pred_of_lt idx.isLt)
        unfold menuChoice
        rw [dite_eq_left_of_eq_true (eq_true hj)]
        dsimp only
        have hpts_ne : (Finset.univ.filter fun m : Fin j =>
            lo ≤ ((m : ℝ) + max 0 (min 1 V)) * ω ∧
            ((m : ℝ) + max 0 (min 1 V)) * ω ≤ hi).Nonempty := by
          rw [hpts_eq]; exact hne
        rw [dite_eq_left_of_eq_true (eq_true hpts_ne)]
        simp only [hV']
        simp only [List.get_eq_getElem]
        have h1 : ∀ (L1 L2 : List (Fin j)) (hL : L1 = L2) (i1 i2 : ℕ) (hi1 : i1 < L1.length)
            (hi2 : i2 < L2.length), i1 = i2 → L1[i1] = L2[i2] := by
          rintro L1 _ rfl i1 _ hi1 hi2 rfl; rfl
        congr 1
        exact h1 _ L (congrArg (fun s : Finset (Fin j) => s.sort (· ≤ ·)) hpts_eq) _ idx.1 _ _
          (by simp only [Finset.length_sort, hpts_eq]; rw [← hL_len]; exact hmin)
      have hvol_I : ∀ idx : Fin L.length, unif01 (I_idx idx) = ENNReal.ofReal (1 / L.length) := by
        intro idx
        rw [unif01, Measure.restrict_apply (hI_meas idx), Set.inter_eq_left.2 (hI_sub idx),
          Real.volume_Ico]
        congr 1; field_simp; ring
      have hge_sum : ∑ idx : Fin L.length,
          ENNReal.ofReal (1 / L.length) * B.indicator (1 : ℝ → ℝ≥0∞) (t (L.get idx)) ≤
          ∫⁻ U, B.indicator (1 : ℝ → ℝ≥0∞) (menuChoice j ω V lo hi U) ∂unif01 := by
        have hle_union : ∑ idx : Fin L.length,
            ∫⁻ U in I_idx idx, B.indicator 1 (menuChoice j ω V lo hi U) ∂unif01 ≤
            ∫⁻ U, B.indicator 1 (menuChoice j ω V lo hi U) ∂unif01 := by
          rw [← lintegral_biUnion_finset
            (fun i _ j _ hij => hI_disj hij) (fun i _ => hI_meas i)]
          exact setLIntegral_le_lintegral _ _
        refine le_trans ?_ hle_union
        refine Finset.sum_le_sum fun idx _ => ?_
        have hcon : ∫⁻ U in I_idx idx, B.indicator 1 (menuChoice j ω V lo hi U) ∂unif01 =
            ∫⁻ _ in I_idx idx, B.indicator 1 (t (L.get idx)) ∂unif01 :=
          setLIntegral_congr_fun (hI_meas idx) (fun U hU => by rw [hU_val idx U hU])
        rw [hcon, setLIntegral_const, hvol_I idx, mul_comm]
      have hperm : ∑ idx : Fin L.length, B.indicator (1 : ℝ → ℝ≥0∞) (t (L.get idx)) =
          ∑ m ∈ pts, B.indicator (1 : ℝ → ℝ≥0∞) (t m) := by
        rw [Fin.sum_univ_def, ← List.ofFn_eq_map]
        have hLmap : (List.ofFn fun idx : Fin L.length => B.indicator (1 : ℝ → ℝ≥0∞) (t (L.get idx))).sum =
            (L.map (fun m => B.indicator (1 : ℝ → ℝ≥0∞) (t m))).sum := by
          conv_rhs => rw [← List.ofFn_get L]
          rw [List.map_ofFn]; rfl
        have hLsort : (L : Multiset (Fin j)) = pts.val := Finset.sort_eq pts (· ≤ ·)
        rw [hLmap, ← Multiset.sum_coe, ← Multiset.map_coe, hLsort, Finset.sum_eq_multiset_sum]
      calc ENNReal.ofReal (ω / (hi - lo + ω)) * ∑ m : Fin j, B.indicator 1 (t m)
          = ENNReal.ofReal (ω / (hi - lo + ω)) * ∑ m ∈ pts, B.indicator 1 (t m) := by
              rw [hsum_pts]
        _ ≤ ENNReal.ofReal (1 / L.length) * ∑ m ∈ pts, B.indicator 1 (t m) := by
              refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
              rw [hL_len, one_div, inv_eq_one_div, div_le_div_iff₀ hden_pos hcard_real]
              have hprod : (pts.card : ℝ) * ω ≤ hi - lo + ω := (le_div_iff₀ hω).1 hcard_le
              linarith
        _ = ∑ idx : Fin L.length,
              ENNReal.ofReal (1 / L.length) * B.indicator 1 (t (L.get idx)) := by
              rw [← Finset.mul_sum, hperm]
        _ ≤ ∫⁻ U, B.indicator 1 (menuChoice j ω V lo hi U) ∂unif01 := hge_sum
    · have h0 : ∑ m : Fin j, B.indicator (1 : ℝ → ℝ≥0∞) (t m) = 0 := by
        rw [hsum_pts, Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      change ENNReal.ofReal (ω / (hi - lo + ω)) *
        ∑ m : Fin j, B.indicator (1 : ℝ → ℝ≥0∞) (t m) ≤ _
      rw [h0, mul_zero]
      exact bot_le
  have hmeas_sum : ∀ m : Fin j, Measurable fun V : ℝ => B.indicator (1 : ℝ → ℝ≥0∞) (((m : ℝ) + V) * ω) :=
    fun m => (measurable_one.indicator hB_meas).comp ((measurable_const.add measurable_id).mul_const ω)
  have hV_int : ENNReal.ofReal (ω / (hi - lo + ω)) *
      ∑ m : Fin j, ∫⁻ V, B.indicator 1 (((m : ℝ) + V) * ω) ∂unif01 ≤
      ∫⁻ V, ∫⁻ U, B.indicator 1 (menuChoice j ω V lo hi U) ∂unif01 ∂unif01 := by
    rw [← lintegral_finset_sum _ (fun m _ => hmeas_sum m),
      ← lintegral_const_mul _ (Finset.measurable_sum _ fun m _ => hmeas_sum m)]
    rw [unif01]
    refine setLIntegral_mono_ae' measurableSet_Ico ?_
    exact Filter.Eventually.of_forall fun V hV => hinner V hV
  have hm_int : ∀ m : Fin j,
      ∫⁻ V, B.indicator 1 (((m : ℝ) + V) * ω) ∂unif01 =
        ENNReal.ofReal (1 / ω) * volume (B ∩ Set.Ico ((m : ℝ) * ω) (((m : ℝ) + 1) * ω)) := by
    intro m
    let g : ℝ → ℝ := fun V => ((m : ℝ) + V) * ω
    have hg_meas : Measurable g := (measurable_const.add measurable_id).mul_const ω
    have hpre : (fun V => B.indicator (1 : ℝ → ℝ≥0∞) (g V)) = (g ⁻¹' B).indicator (1 : ℝ → ℝ≥0∞) := by
      ext V; by_cases h : g V ∈ B <;> simp [Set.indicator, h]
    rw [hpre, unif01, lintegral_indicator_one (hg_meas hB_meas),
      Measure.restrict_apply (hg_meas hB_meas)]
    have hsub_ico : g ⁻¹' B ∩ Set.Ico 0 1 =
        g ⁻¹' (B ∩ Set.Ico ((m : ℝ) * ω) (((m : ℝ) + 1) * ω)) := by
      ext V
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, g]
      constructor
      · rintro ⟨hBV, h0, h1⟩
        refine ⟨hBV, ?_, ?_⟩
        · nlinarith
        · nlinarith
      · rintro ⟨hBV, hm0, hm1⟩
        refine ⟨hBV, ?_, ?_⟩
        · nlinarith
        · nlinarith
    rw [hsub_ico]
    have haff : g ⁻¹' (B ∩ Set.Ico ((m : ℝ) * ω) (((m : ℝ) + 1) * ω)) =
        (fun V => ω • V) ⁻¹' ((fun x => (m : ℝ) * ω + x) ⁻¹'
          (B ∩ Set.Ico ((m : ℝ) * ω) (((m : ℝ) + 1) * ω))) := by
      ext V; simp only [Set.mem_preimage, g, smul_eq_mul]; ring_nf
    rw [haff, Measure.addHaar_preimage_smul volume hω.ne',
      measure_preimage_add volume ((m : ℝ) * ω) _]
    simp [abs_of_pos hω, one_div]
  have hsum_cells : ∑ m : Fin j, volume (B ∩ Set.Ico ((m : ℝ) * ω) (((m : ℝ) + 1) * ω)) =
      volume B := by
    let cell : Fin j → Set ℝ := fun m => B ∩ Set.Ico ((m : ℝ) * ω) (((m : ℝ) + 1) * ω)
    have hdisj : Pairwise fun a b => Disjoint (cell a) (cell b) := fun a b hab => by
      dsimp only
      rw [Set.disjoint_iff]
      intro x ⟨⟨_, ha⟩, ⟨_, hb⟩⟩
      rcases lt_or_gt_of_ne hab with h | h
      · have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast Fin.lt_def.1 h
        have h2 : ((a : ℝ) + 1) * ω ≤ (b : ℝ) * ω := mul_le_mul_of_nonneg_right h1 hω.le
        linarith [ha.2, hb.1]
      · have h1 : (b : ℝ) + 1 ≤ a := by exact_mod_cast Fin.lt_def.1 h
        have h2 : ((b : ℝ) + 1) * ω ≤ (a : ℝ) * ω := mul_le_mul_of_nonneg_right h1 hω.le
        linarith [hb.2, ha.1]
    have hmeas_c : ∀ m : Fin j, MeasurableSet (cell m) := fun m => hB_meas.inter measurableSet_Ico
    rw [← measure_biUnion_finset (s := (Finset.univ : Finset (Fin j)))
      (fun a _ b _ hab => hdisj hab) (fun a _ => hmeas_c a)]
    have hunion : (⋃ m ∈ (Finset.univ : Finset (Fin j)), cell m) = B ∩ Set.Ico 0 Z := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, cell, Set.mem_inter_iff,
        Set.mem_Ico]
      constructor
      · rintro ⟨m, hxB, hm0, hm1⟩
        refine ⟨hxB, le_trans (mul_nonneg (Nat.cast_nonneg _) hω.le) hm0, ?_⟩
        have hm_le : (m : ℝ) + 1 ≤ j := by exact_mod_cast m.isLt
        calc x < ((m : ℝ) + 1) * ω := hm1
          _ ≤ (j : ℝ) * ω := mul_le_mul_of_nonneg_right hm_le hω.le
          _ = Z := hZ.symm
      · rintro ⟨hxB, hx0, hxZ⟩
        have hdiv0 : 0 ≤ x / ω := div_nonneg hx0 hω.le
        have hdivj : x / ω < j := by rw [div_lt_iff₀ hω, ← hZ]; exact hxZ
        have hm_lt : Nat.floor (x / ω) < j := (Nat.floor_lt hdiv0).2 (by exact_mod_cast hdivj)
        refine ⟨⟨Nat.floor (x / ω), hm_lt⟩, hxB, ?_, ?_⟩
        · rw [← le_div_iff₀ hω]; exact Nat.floor_le hdiv0
        · rw [← div_lt_iff₀ hω]; exact Nat.lt_floor_add_one _
    rw [hunion]
    have hdiff : B \ Set.Ico 0 Z ⊆ {Z} := by
      intro x ⟨hxB, hnx⟩
      have hxIcc := hB_sub hxB
      have h0x : 0 ≤ x := hlo0.trans hxIcc.1
      have hxZ : x ≤ Z := hxIcc.2.trans hhiZ
      simp only [Set.mem_Ico, not_and, not_lt] at hnx
      exact Set.mem_singleton_iff.2 (le_antisymm hxZ (hnx h0x))
    have hnull : volume (B \ Set.Ico 0 Z) = 0 := measure_mono_null hdiff Real.volume_singleton
    rw [← measure_inter_add_sdiff B measurableSet_Ico, hnull, add_zero]
  have hvol_eq : volume B = ENNReal.ofReal (volume.real B) := by
    have hfin : volume B < ⊤ :=
      (measure_mono hB_sub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    rw [measureReal_def, ENNReal.ofReal_toReal hfin.ne]
  calc ENNReal.ofReal (volume.real B / (hi - lo + ω))
      = ENNReal.ofReal (ω / (hi - lo + ω)) * (ENNReal.ofReal (1 / ω) * volume B) := by
          rw [hvol_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
    _ = ENNReal.ofReal (ω / (hi - lo + ω)) *
          ∑ m : Fin j, ∫⁻ V, B.indicator 1 (((m : ℝ) + V) * ω) ∂unif01 := by
          simp_rw [hm_int]
          rw [← Finset.mul_sum, hsum_cells]
    _ ≤ ∫⁻ V, ∫⁻ U, B.indicator 1 (menuChoice j ω V lo hi U) ∂unif01 ∂unif01 := hV_int

lemma menuChoice_meas (j : ℕ) (ω : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ × ℝ => menuChoice j ω p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  by_cases hj : 0 < j
  · have ht_meas : ∀ m : Fin j, Measurable (fun p : ℝ × ℝ × ℝ × ℝ =>
        ((m : ℝ) + max 0 (min 1 p.1)) * ω) := fun m =>
      (measurable_const.add (measurable_const.max (measurable_const.min measurable_fst))).mul_const _
    have hpred_meas : ∀ m : Fin j, MeasurableSet {p : ℝ × ℝ × ℝ × ℝ |
        p.2.1 ≤ ((m : ℝ) + max 0 (min 1 p.1)) * ω ∧
        ((m : ℝ) + max 0 (min 1 p.1)) * ω ≤ p.2.2.1} := fun m =>
      (measurableSet_le (measurable_fst.comp measurable_snd) (ht_meas m)).inter
        (measurableSet_le (ht_meas m) (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    let evalS : Finset (Fin j) → ℝ × ℝ × ℝ × ℝ → ℝ := fun S p =>
      if h : S.Nonempty then
        let L := S.sort (· ≤ ·)
        ∑ idx : Fin L.length,
          if min (L.length - 1) (Nat.floor (max 0 (p.2.2.2 * L.length))) = idx.1
          then ((L.get idx : ℝ) + max 0 (min 1 p.1)) * ω else 0
      else ((⟨0, hj⟩ : Fin j) + max 0 (min 1 p.1)) * ω
    have heval_meas : ∀ S : Finset (Fin j), Measurable (evalS S) := fun S => by
      dsimp only [evalS]
      split_ifs with h
      · refine Finset.measurable_sum _ fun idx _ => ?_
        refine Measurable.ite ?_ (ht_meas _) measurable_const
        have hfloor : Measurable fun p : ℝ × ℝ × ℝ × ℝ =>
            min ((S.sort (· ≤ ·)).length - 1)
              (Nat.floor (max 0 (p.2.2.2 * (S.sort (· ≤ ·)).length))) :=
          (measurable_from_top (f := fun k : ℕ => min ((S.sort (· ≤ ·)).length - 1) k)).comp
            (Measurable.nat_floor (measurable_const.max
              ((measurable_snd.comp (measurable_snd.comp measurable_snd)).mul_const _)))
        exact hfloor (measurableSet_singleton idx.1)
      · exact ht_meas ⟨0, hj⟩
    have hsum_eq : (fun p : ℝ × ℝ × ℝ × ℝ => menuChoice j ω p.1 p.2.1 p.2.2.1 p.2.2.2) =
        fun p => ∑ S : Finset (Fin j),
          if (Finset.univ.filter fun m : Fin j =>
            p.2.1 ≤ ((m : ℝ) + max 0 (min 1 p.1)) * ω ∧
            ((m : ℝ) + max 0 (min 1 p.1)) * ω ≤ p.2.2.1) = S
          then evalS S p else 0 := by
      funext p
      set pts := Finset.univ.filter fun m : Fin j =>
        p.2.1 ≤ ((m : ℝ) + max 0 (min 1 p.1)) * ω ∧
        ((m : ℝ) + max 0 (min 1 p.1)) * ω ≤ p.2.2.1
      rw [Finset.sum_eq_single pts
        (fun S _ hS => ite_eq_right (Ne.symm hS))
        (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
      unfold menuChoice
      rw [dite_eq_left_of_eq_true (eq_true hj)]
      dsimp only [evalS]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨min ((pts.sort (· ≤ ·)).length - 1)
            (Nat.floor (max 0 (p.2.2.2 * (pts.sort (· ≤ ·)).length))), by
              have hpos : 0 < (pts.sort (· ≤ ·)).length := by
                rw [Finset.length_sort]; exact h.card_pos
              omega⟩
          (fun idx _ hidx => by
            rw [ite_eq_right]
            intro heq; exact hidx (Fin.ext heq.symm))
          (fun hmem => (hmem (Finset.mem_univ _)).elim), ite_eq_left rfl]
      · rfl
    rw [hsum_eq]
    refine Finset.measurable_sum _ fun S _ => Measurable.ite ?_ (heval_meas S) measurable_const
    have hset : {p : ℝ × ℝ × ℝ × ℝ | (Finset.univ.filter fun m : Fin j =>
        p.2.1 ≤ ((m : ℝ) + max 0 (min 1 p.1)) * ω ∧
        ((m : ℝ) + max 0 (min 1 p.1)) * ω ≤ p.2.2.1) = S} =
        (⋂ m ∈ S, {p : ℝ × ℝ × ℝ × ℝ | p.2.1 ≤ ((m : ℝ) + max 0 (min 1 p.1)) * ω ∧
          ((m : ℝ) + max 0 (min 1 p.1)) * ω ≤ p.2.2.1}) ∩
        (⋂ m ∈ Sᶜ, {p : ℝ × ℝ × ℝ × ℝ | p.2.1 ≤ ((m : ℝ) + max 0 (min 1 p.1)) * ω ∧
          ((m : ℝ) + max 0 (min 1 p.1)) * ω ≤ p.2.2.1}ᶜ) := by
      ext p
      simp only [Set.mem_setOf_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_compl]
      constructor
      · intro h; exact ⟨fun m hm => (h m).2 hm, fun m hm hp => hm ((h m).1 hp)⟩
      · rintro ⟨h1, h2⟩ m; exact ⟨fun hp => by_contra fun hm => h2 m hm hp, h1 m⟩
    rw [hset]
    exact (MeasurableSet.biInter S.countable_toSet fun m _ => hpred_meas m).inter
      (MeasurableSet.biInter Sᶜ.countable_toSet fun m _ => (hpred_meas m).compl)
  · have h0 : (fun p : ℝ × ℝ × ℝ × ℝ => menuChoice j ω p.1 p.2.1 p.2.2.1 p.2.2.2) = 0 := by
      funext p; unfold menuChoice; rw [dite_eq_right_of_eq_false (eq_false hj)]; rfl
    rw [h0]; exact measurable_const

lemma seqLaw_prob (σ : ℝ) (μ : ∀ t : ℕ, (Fin t → ℝ) → ℝ) (hμ : ∀ t, Measurable (μ t)) :
    ∀ L : ℕ, IsProbabilityMeasure (seqLaw σ μ L)
  | 0 => by unfold seqLaw; infer_instance
  | m + 1 => by
      haveI := seqLaw_prob σ μ hμ m
      have hsnoc : Measurable (fun p : (Fin m → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2) := by
        refine measurable_pi_iff.2 fun i => ?_
        refine Fin.lastCases ?_ ?_ i
        · simpa using measurable_snd
        · intro j; simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
      have hkm : AEMeasurable
          (fun y : Fin m → ℝ => (gaussianReal (μ m y) (σ ^ 2).toNNReal).map
            (Fin.snoc (α := fun _ => ℝ) y))
          (seqLaw σ μ m) := by
        refine Measurable.aemeasurable ?_
        refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
        by_cases hv : (σ ^ 2).toNNReal = 0
        · simp only [hv, gaussianReal_zero_var]
          have heq : (fun y : Fin m → ℝ =>
              ((Measure.dirac (μ m y)).map (Fin.snoc (α := fun _ => ℝ) y)) s) =
              fun y => s.indicator 1 (Fin.snoc (α := fun _ => ℝ) y (μ m y)) := by
            funext y
            have hsy : Measurable (Fin.snoc (α := fun _ => ℝ) y : ℝ → Fin (m + 1) → ℝ) :=
              hsnoc.comp (measurable_const.prodMk measurable_id)
            rw [Measure.map_apply hsy hs, Measure.dirac_apply' _ (hsy hs)]
            rfl
          rw [heq]
          exact (measurable_one.indicator hs).comp (hsnoc.comp (measurable_id.prodMk (hμ m)))
        · have heq : (fun y : Fin m → ℝ =>
              ((gaussianReal (μ m y) (σ ^ 2).toNNReal).map (Fin.snoc (α := fun _ => ℝ) y)) s) =
              fun y => ∫⁻ x, gaussianPDF (μ m y) (σ ^ 2).toNNReal x *
                s.indicator 1 (Fin.snoc (α := fun _ => ℝ) y x) := by
            funext y
            have hsy : Measurable (Fin.snoc (α := fun _ => ℝ) y : ℝ → Fin (m + 1) → ℝ) :=
              hsnoc.comp (measurable_const.prodMk measurable_id)
            rw [Measure.map_apply hsy hs, ← lintegral_indicator_one (hsy hs),
              gaussianReal_of_var_ne_zero _ hv, lintegral_withDensity_eq_lintegral_mul _
                (measurable_gaussianPDF _ _) (measurable_one.indicator (hsy hs))]
            rfl
          rw [heq]
          have hprod_m : Measurable (fun p : (Fin m → ℝ) × ℝ =>
              gaussianPDF (μ m p.1) (σ ^ 2).toNNReal p.2 *
                s.indicator 1 (Fin.snoc (α := fun _ => ℝ) p.1 p.2)) := by
            refine Measurable.mul ?_ ((measurable_one.indicator hs).comp hsnoc)
            unfold gaussianPDF gaussianPDFReal
            refine Measurable.ennreal_ofReal (Measurable.mul measurable_const
              (Real.continuous_exp.measurable.comp ?_))
            exact (((measurable_snd.sub ((hμ m).comp measurable_fst)).pow_const 2).neg).div_const _
          exact Measurable.lintegral_prod_right' hprod_m
      refine ⟨?_⟩
      rw [seqLaw, Measure.bind_apply MeasurableSet.univ hkm]
      simp [Measure.map_apply (hsnoc.comp (measurable_const.prodMk measurable_id)) MeasurableSet.univ]

lemma sortDesc_meas {U L : ℕ} (Phat : Fin U → Measure ℝ) (u : Fin U) :
    Measurable (fun X : Fin L → ℝ => sortDesc (fun v => zflow L (Phat v) X) u) := by
  have hzflow_meas : ∀ v : Fin U, Measurable (fun X : Fin L → ℝ => zflow L (Phat v) X) := fun v =>
    Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
  refine measurable_of_Ici fun c => ?_
  change MeasurableSet {X : Fin L → ℝ | c ≤ sortDesc (fun v => zflow L (Phat v) X) u}
  have hset : {X : Fin L → ℝ | c ≤ sortDesc (fun v => zflow L (Phat v) X) u} =
      {X : Fin L → ℝ | u.1 + 1 ≤
        (Finset.univ.filter fun v : Fin U => c ≤ zflow L (Phat v) X).card} := by
    ext X; exact sortDesc_ge_card_iff _ u c
  rw [hset]
  have hcard_meas : Measurable (fun X : Fin L → ℝ =>
      (Finset.univ.filter fun v : Fin U => c ≤ zflow L (Phat v) X).card) := by
    have heq2 : (fun X : Fin L → ℝ =>
        (Finset.univ.filter fun v : Fin U => c ≤ zflow L (Phat v) X).card) =
        fun X => ∑ v : Fin U, if c ≤ zflow L (Phat v) X then 1 else 0 := by
      funext X; rw [Finset.card_filter]
    rw [heq2]
    exact Finset.measurable_sum _ fun v _ =>
      Measurable.ite (measurableSet_le measurable_const (hzflow_meas v))
        measurable_const measurable_const
  exact hcard_meas measurableSet_Ici

/-- Rate chosen at date `L` of a record given seed `sd`, history `X`, and stage estimate `Phat`. -/
noncomputable def designRate {Ub L : ℕ} (J : ℕ∞) (Z r_k : ℝ) (Phat : Fin Ub → Measure ℝ)
    (sd : SeedRec Ub) (X : Fin L → ℝ) : ℝ :=
  let zhat := sortDesc (fun u => zflow L (Phat u) X) sd.2.1
  let lo := max 0 (zhat - r_k)
  let hi := min Z (zhat + r_k)
  if J = ⊤ then contChoice lo hi sd.2.2
  else menuChoice J.toNat (Z / J.toNat) sd.1 lo hi sd.2.2

lemma designRate_nonneg {Ub L : ℕ} {J : ℕ∞} {Z r_k : ℝ} (hZ : 0 ≤ Z)
    (Phat : Fin Ub → Measure ℝ) (sd : SeedRec Ub) (X : Fin L → ℝ) :
    0 ≤ designRate J Z r_k Phat sd X := by
  unfold designRate
  split_ifs
  · exact contChoice_nonneg (le_max_left _ _)
  · exact menuChoice_nonneg (div_nonneg hZ (Nat.cast_nonneg _))

/-- Inverse menu size `1/J` (`0` for `J = ⊤`). -/
noncomputable def invJVal (J : ℕ∞) : ℝ :=
  if J = ⊤ then 0 else (J.toNat : ℝ)⁻¹

lemma invJVal_nonneg (J : ℕ∞) : 0 ≤ invJVal J := by
  unfold invJVal; split_ifs <;> positivity

lemma designRate_meas {Ub L : ℕ} (J : ℕ∞) (Z r_k : ℝ) (Phat : Fin Ub → Measure ℝ) :
    Measurable (fun p : SeedRec Ub × (Fin L → ℝ) => designRate J Z r_k Phat p.1 p.2) := by
  have hzhat_meas : Measurable (fun p : SeedRec Ub × (Fin L → ℝ) =>
      sortDesc (fun u => zflow L (Phat u) p.2) p.1.2.1) := by
    have : (fun p : SeedRec Ub × (Fin L → ℝ) =>
        sortDesc (fun u => zflow L (Phat u) p.2) p.1.2.1) =
        fun p => ∑ u : Fin Ub,
          if p.1.2.1 = u then sortDesc (fun v => zflow L (Phat v) p.2) u else 0 := by
      funext p
      rw [Finset.sum_eq_single p.1.2.1 (fun u _ hu => ite_eq_right (Ne.symm hu))
        (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
    rw [this]
    refine Finset.measurable_sum _ fun u _ => Measurable.ite ?_
      ((sortDesc_meas Phat u).comp measurable_snd) measurable_const
    exact ((measurable_fst.comp measurable_snd).comp measurable_fst) (measurableSet_singleton u)
  have hlo_meas : Measurable (fun p : SeedRec Ub × (Fin L → ℝ) =>
      max 0 (sortDesc (fun u => zflow L (Phat u) p.2) p.1.2.1 - r_k)) :=
    measurable_const.max (hzhat_meas.sub measurable_const)
  have hhi_meas : Measurable (fun p : SeedRec Ub × (Fin L → ℝ) =>
      min Z (sortDesc (fun u => zflow L (Phat u) p.2) p.1.2.1 + r_k)) :=
    measurable_const.min (hzhat_meas.add measurable_const)
  have hU_meas : Measurable (fun p : SeedRec Ub × (Fin L → ℝ) => p.1.2.2) :=
    (measurable_snd.comp measurable_snd).comp measurable_fst
  have hV_meas : Measurable (fun p : SeedRec Ub × (Fin L → ℝ) => p.1.1) :=
    measurable_fst.comp measurable_fst
  by_cases hJ : J = ⊤
  · have heq : (fun p : SeedRec Ub × (Fin L → ℝ) => designRate J Z r_k Phat p.1 p.2) =
        (fun q : ℝ × ℝ × ℝ => contChoice q.1 q.2.1 q.2.2) ∘
          (fun p : SeedRec Ub × (Fin L → ℝ) =>
            (max 0 (sortDesc (fun u => zflow L (Phat u) p.2) p.1.2.1 - r_k),
             min Z (sortDesc (fun u => zflow L (Phat u) p.2) p.1.2.1 + r_k), p.1.2.2)) := by
      funext p; dsimp only [Function.comp_apply, designRate]; exact ite_eq_left hJ
    rw [heq]
    exact contChoice_meas.comp (hlo_meas.prodMk (hhi_meas.prodMk hU_meas))
  · have heq : (fun p : SeedRec Ub × (Fin L → ℝ) => designRate J Z r_k Phat p.1 p.2) =
        (fun q : ℝ × ℝ × ℝ × ℝ => menuChoice J.toNat (Z / J.toNat) q.1 q.2.1 q.2.2.1 q.2.2.2) ∘
          (fun p : SeedRec Ub × (Fin L → ℝ) =>
            (p.1.1, max 0 (sortDesc (fun u => zflow L (Phat u) p.2) p.1.2.1 - r_k),
             min Z (sortDesc (fun u => zflow L (Phat u) p.2) p.1.2.1 + r_k), p.1.2.2)) := by
      funext p; dsimp only [Function.comp_apply, designRate]; exact ite_eq_right hJ
    rw [heq]
    exact (menuChoice_meas J.toNat (Z / J.toNat)).comp
      (hV_meas.prodMk (hlo_meas.prodMk (hhi_meas.prodMk hU_meas)))

set_option maxHeartbeats 3000000 in
/-- Single-record least-squares exponential bound for stage `k` of `thm:rate_notice(i)`. -/
theorem stage_info_single {K Ub : ℕ} (hK : 1 ≤ K) (hUb : 1 ≤ Ub) [NeZero Ub]
    {a κ σ W R m : ℝ} (_ha : 0 ≤ a) (hκ : 0 < κ) (hσ : 0 < σ) (hW : 0 < W)
    (_hR0 : 0 ≤ R) (hR1 : R ≤ 1) (_hm : 0 < m) (_hst : a + κ * W / (1 - R) ≤ 1 - m)
    (_hR_lt : R < 1)
    {e_k : ℝ} (hek : 0 < e_k) {J : ℕ∞} (hJ0 : J ≠ 0)
    {Phat Q_true Q₀ Q' : Fin Ub → Measure ℝ}
    (hPhat : InPop K W R Phat) (hQt : InPop K W R Q_true)
    (hQ0 : InPop K W R Q₀) (hQ' : InPop K W R Q')
    (hDPt : Dpop (2 * K) Phat Q_true ≤ e_k)
    (hDP0 : Dpop (2 * K) Phat Q₀ ≤ e_k)
    (hDP' : Dpop (2 * K) Phat Q' ≤ e_k)
    (hsep : e_k / 4 ≤ Dpop (2 * K) Q₀ Q')
    (hcov : Dpop (2 * K) Q₀ Q_true ≤
      √(min (1 / 16) (((1 - Real.exp (-((2 * σ * (2 * K : ℕ) * W) ^ 2 / (16 * (σ / κ) ^ 2)))) /
        ((2 * σ * (2 * K : ℕ) * W) ^ 2 / (16 * (σ / κ) ^ 2))) *
        (p0Box (2 * K) * σ ^ 2 / (393216 * (Ub : ℝ) ^ 7 * (2 * K : ℕ) * max 1 W) *
          (e_k / (e_k + invJVal J))) /
        (128 * σ ^ 2 * (2 * K : ℕ) ^ 2 * (Ub : ℝ) ^ 2))) * e_k)
    (μ_t : ∀ t : ℕ, (Fin t → ℝ) → ℝ)
    (hμ_meas : ∀ t, Measurable (μ_t t))
    (hμ_box : ∀ t (x : Fin t → ℝ), (∀ i, 0 ≤ x i ∧ x i ≤ 2 * σ) → 0 ≤ μ_t t x ∧ μ_t t x ≤ 2 * σ) :
    let L : ℕ := 2 * K
    let s : ℝ := σ / κ
    let Z : ℝ := 2 * σ * L * W
    let r_k : ℝ := 2 * σ * L * e_k
    let φ_k : ℝ := e_k / (e_k + invJVal J)
    let c2 : ℝ := p0Box L * σ ^ 2 / (393216 * (Ub : ℝ) ^ 7 * L * max 1 W)
    let v_k : ℝ := c2 * e_k ^ 2 * φ_k
    let Amax : ℝ := Z ^ 2 / (16 * s ^ 2)
    let c4 : ℝ := (1 - Real.exp (-Amax)) / Amax
    let θFn : SeedRec Ub → (Fin L → ℝ) → ℝ := fun sd X =>
      if ∀ i : Fin L, X i ∈ Set.Icc σ (2 * σ) then designRate J Z r_k Phat sd X else 0
    let gFn : SeedRec Ub × (Fin L → ℝ) → ℝ := fun p =>
      if ∀ i : Fin L, p.2 i ∈ Set.Icc σ (2 * σ) then
        flowP L Q₀ p.2 (θFn p.1 p.2) - flowP L Q' p.2 (θFn p.1 p.2)
      else 0
    let hFn : SeedRec Ub × (Fin L → ℝ) → ℝ := fun p =>
      if ∀ i : Fin L, p.2 i ∈ Set.Icc σ (2 * σ) then
        flowP L Q_true p.2 (θFn p.1 p.2) - flowP L Q₀ p.2 (θFn p.1 p.2)
      else 0
    ∫ ω, ∫ ξ, Real.exp (-((gFn ω) ^ 2 + 2 * gFn ω * hFn ω + 2 * gFn ω * ξ) / (4 * s ^ 2))
        ∂(gaussianReal 0 (s ^ 2).toNNReal) ∂((seedRecMeas Ub).prod (seqLaw σ μ_t L))
      ≤ Real.exp (-c4 * v_k / (32 * s ^ 2)) := by
  intro L s Z r_k φ_k c2 v_k Amax c4 θFn gFn hFn
  have hL : 0 < L := by simp [L]; omega
  have hUb0 : 0 < Ub := by omega
  have hs : 0 < s := by positivity
  have hZ : 0 < Z := by positivity
  have hinvJ : 0 ≤ invJVal J := invJVal_nonneg J
  have hvk : 0 ≤ v_k := by
    have : 0 < p0Box L := p0Box_pos L
    simp only [v_k, c2, φ_k]; positivity
  haveI := seqLaw_prob σ μ_t hμ_meas L
  haveI := unifBox_prob L hσ
  have hzflow_meas : ∀ (P : Fin Ub → Measure ℝ) (u : Fin Ub),
      Measurable (fun X : Fin L → ℝ => zflow L (P u) X) := fun P u =>
    Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
  have hflowP_meas : ∀ (P : Fin Ub → Measure ℝ),
      Measurable (fun p : (Fin L → ℝ) × ℝ => flowP L P p.1 p.2) := fun P =>
    Finset.measurable_sum _ fun u _ =>
      (((hzflow_meas P u).comp measurable_fst).sub measurable_snd).max measurable_const
  have hbox_meas : MeasurableSet {X : Fin L → ℝ | ∀ i : Fin L, X i ∈ Set.Icc σ (2 * σ)} := by
    have : {X : Fin L → ℝ | ∀ i : Fin L, X i ∈ Set.Icc σ (2 * σ)} =
        ⋂ i : Fin L, (fun X : Fin L → ℝ => X i) ⁻¹' Set.Icc σ (2 * σ) := by
      ext X; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Icc
  have hθ_meas : Measurable (fun p : SeedRec Ub × (Fin L → ℝ) => θFn p.1 p.2) :=
    Measurable.ite (measurable_snd hbox_meas) (designRate_meas J Z r_k Phat) measurable_const
  have hg_meas : Measurable gFn :=
    Measurable.ite (measurable_snd hbox_meas)
      (((hflowP_meas Q₀).comp (measurable_snd.prodMk hθ_meas)).sub
       ((hflowP_meas Q').comp (measurable_snd.prodMk hθ_meas))) measurable_const
  have hh_meas : Measurable hFn :=
    Measurable.ite (measurable_snd hbox_meas)
      (((hflowP_meas Q_true).comp (measurable_snd.prodMk hθ_meas)).sub
       ((hflowP_meas Q₀).comp (measurable_snd.prodMk hθ_meas))) measurable_const
  have hθ_nonneg : ∀ sd X, 0 ≤ θFn sd X := fun sd X => by
    dsimp only [θFn]
    split_ifs
    · exact designRate_nonneg hZ.le Phat sd X
    · exact le_rfl
  have hg_bdd : ∀ ω, |gFn ω| ≤ Z := fun ω => by
    dsimp only [gFn]
    split_ifs with hX
    · have hX02 : ∀ i, 0 ≤ ω.2 i ∧ ω.2 i ≤ 2 * σ := fun i =>
        ⟨hσ.le.trans (hX i).1, (hX i).2⟩
      exact (flow_lip hUb0 hL hR1 hW.le hσ.le (hθ_nonneg ω.1 ω.2) hQ0 hQ' hX02).trans
        (min_le_left _ _)
    · rw [abs_zero]; exact hZ.le
  have hh_bdd : ∀ ω, (hFn ω) ^ 2 ≤ c4 * v_k / 32 := fun ω => by
    dsimp only [hFn]
    split_ifs with hX
    · have hX02 : ∀ i, 0 ≤ ω.2 i ∧ ω.2 i ≤ 2 * σ := fun i =>
        ⟨hσ.le.trans (hX i).1, (hX i).2⟩
      have hlip := (flow_lip hUb0 hL hR1 hW.le hσ.le (hθ_nonneg ω.1 ω.2) hQt hQ0 hX02).trans
        (min_le_right _ _)
      rw [Dpop_symm hUb0 Q_true Q₀] at hlip
      have hsq : (flowP L Q_true ω.2 (θFn ω.1 ω.2) - flowP L Q₀ ω.2 (θFn ω.1 ω.2)) ^ 2 ≤
          (2 * σ * L * Ub * Dpop L Q₀ Q_true) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
      have hcov_sq : Dpop L Q₀ Q_true ^ 2 ≤
          min (1 / 16) (c4 * c2 * φ_k / (128 * σ ^ 2 * L ^ 2 * (Ub : ℝ) ^ 2)) * e_k ^ 2 := by
        have hrhs_nn : 0 ≤ min (1 / 16) (c4 * c2 * φ_k / (128 * σ ^ 2 * L ^ 2 * (Ub : ℝ) ^ 2)) := by
          have hc4_nn : 0 ≤ c4 := by
            simp only [c4]
            exact div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))) (by positivity)
          have hc2_nn : 0 ≤ c2 := by simp only [c2]; exact div_nonneg (mul_nonneg (p0Box_pos L).le (sq_nonneg σ)) (by positivity)
          have hphi_nn : 0 ≤ φ_k := by simp only [φ_k]; exact div_nonneg hek.le (add_nonneg hek.le hinvJ)
          exact le_min (by norm_num) (div_nonneg (mul_nonneg (mul_nonneg hc4_nn hc2_nn) hphi_nn) (by positivity))
        have hcov' : Dpop L Q₀ Q_true ≤
            √(min (1 / 16) (c4 * c2 * φ_k / (128 * σ ^ 2 * L ^ 2 * (Ub : ℝ) ^ 2))) * e_k := by
          simpa only [L, s, Z, c2, φ_k, Amax, c4, mul_assoc] using hcov
        calc Dpop L Q₀ Q_true ^ 2
            ≤ (√(min (1 / 16) (c4 * c2 * φ_k / (128 * σ ^ 2 * L ^ 2 * (Ub : ℝ) ^ 2))) * e_k) ^ 2 :=
                pow_le_pow_left₀ (Dpop_nonneg hUb0 hL Q₀ Q_true) hcov' 2
          _ = (√(min (1 / 16) (c4 * c2 * φ_k / (128 * σ ^ 2 * L ^ 2 * (Ub : ℝ) ^ 2)))) ^ 2 *
                e_k ^ 2 := by ring
          _ = min (1 / 16) (c4 * c2 * φ_k / (128 * σ ^ 2 * L ^ 2 * (Ub : ℝ) ^ 2)) * e_k ^ 2 := by
                rw [Real.sq_sqrt hrhs_nn]
      calc (flowP L Q_true ω.2 (θFn ω.1 ω.2) - flowP L Q₀ ω.2 (θFn ω.1 ω.2)) ^ 2
          ≤ (2 * σ * L * Ub) ^ 2 * Dpop L Q₀ Q_true ^ 2 := by
              have : (2 * σ * L * Ub * Dpop L Q₀ Q_true) ^ 2 =
                  (2 * σ * L * Ub) ^ 2 * Dpop L Q₀ Q_true ^ 2 := by ring
              linarith
        _ ≤ (2 * σ * L * Ub) ^ 2 *
              (min (1 / 16) (c4 * c2 * φ_k / (128 * σ ^ 2 * L ^ 2 * (Ub : ℝ) ^ 2)) * e_k ^ 2) := by
              gcongr
        _ ≤ (2 * σ * L * Ub) ^ 2 *
              (c4 * c2 * φ_k / (128 * σ ^ 2 * L ^ 2 * (Ub : ℝ) ^ 2) * e_k ^ 2) := by
              gcongr; exact min_le_right _ _
        _ = c4 * v_k / 32 := by
              simp only [v_k]; field_simp; ring
    · rw [sq, mul_zero]
      have hc4_nn : 0 ≤ c4 := by
        simp only [c4]
        exact div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))) (by positivity)
      positivity
  have hvar : v_k ≤ ∫ ω, (gFn ω) ^ 2 ∂((seedRecMeas Ub).prod (seqLaw σ μ_t L)) := by
    have hg_int : Integrable (fun ω => (gFn ω) ^ 2) ((seedRecMeas Ub).prod (seqLaw σ μ_t L)) :=
      Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable (Z ^ 2)
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd ω) 2)
    have hnn : ∀ ω, 0 ≤ (gFn ω) ^ 2 := fun ω => sq_nonneg _
    have h_int_eq : ENNReal.ofReal (∫ ω, (gFn ω) ^ 2 ∂((seedRecMeas Ub).prod (seqLaw σ μ_t L))) =
        ∫⁻ ω, ENNReal.ofReal ((gFn ω) ^ 2) ∂((seedRecMeas Ub).prod (seqLaw σ μ_t L)) :=
      ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hnn)
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg hnn), h_int_eq]
    have hprod_eq : ∫⁻ ω, ENNReal.ofReal ((gFn ω) ^ 2) ∂((seedRecMeas Ub).prod (seqLaw σ μ_t L)) =
        ∫⁻ X, (∫⁻ sd, ENNReal.ofReal ((gFn (sd, X)) ^ 2) ∂(seedRecMeas Ub))
          ∂(seqLaw σ μ_t L) := by
      rw [lintegral_prod_symm _ (hg_meas.pow_const 2).ennreal_ofReal.aemeasurable]
    rw [hprod_eq]
    have hinner_meas : Measurable fun X : Fin L → ℝ =>
        ∫⁻ sd, ENNReal.ofReal ((gFn (sd, X)) ^ 2) ∂(seedRecMeas Ub) :=
      ((hg_meas.pow_const 2).ennreal_ofReal).lintegral_prod_left'
    have hbox_dom := rn_box L hσ μ_t hμ_meas hμ_box _ hinner_meas
    -- Apply `rn_dir` with `δ = e_k / 4`
    have hek4 : 0 < e_k / 4 := by positivity
    set η : ℝ := σ * (e_k / 4) / (4 * (Ub : ℝ) ^ 2)
    have hη_pos : 0 < η := by positivity
    let E_raw : Set (Fin L → ℝ) := {X | ∃ i : Fin Ub,
      η ≤ |sortDesc (fun u => zflow L (Q₀ u) X) i - sortDesc (fun u => zflow L (Q' u) X) i|}
    let Box : Set (Fin L → ℝ) := {X | ∀ i : Fin L, X i ∈ Set.Icc σ (2 * σ)}
    let E_dir : Set (Fin L → ℝ) := Box ∩ E_raw
    have hBox_meas : MeasurableSet Box := by
      have hB : Box = Set.univ.pi (fun _ : Fin L => Set.Icc σ (2 * σ)) := by
        ext X; simp only [Box, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      rw [hB]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
    have hE_raw_meas : MeasurableSet E_raw := by
      have hE_eq : E_raw = ⋃ i : Fin Ub, {X |
          η ≤ |sortDesc (fun u => zflow L (Q₀ u) X) i - sortDesc (fun u => zflow L (Q' u) X) i|} := by
        ext X; simp only [E_raw, Set.mem_setOf_eq, Set.mem_iUnion]
      rw [hE_eq]
      refine MeasurableSet.iUnion fun i => measurableSet_le measurable_const ?_
      exact ((sortDesc_meas Q₀ i).sub (sortDesc_meas Q' i)).abs
    have hE_meas : MeasurableSet E_dir := hBox_meas.inter hE_raw_meas
    have hE_sub : ∀ {X}, X ∈ E_dir → ∀ i : Fin L, X i ∈ Set.Icc σ (2 * σ) := fun hX => hX.1
    have hE_sep : ∀ X ∈ E_dir, ∃ i : Fin Ub,
        η ≤ |sortDesc (fun u => zflow L (Q₀ u) X) i - sortDesc (fun u => zflow L (Q' u) X) i| :=
      fun _ hX => hX.2
    have hBox_ae : unifBox L σ Boxᶜ = 0 := by
      have hsub : Boxᶜ ⊆ ⋃ i : Fin L, {X : Fin L → ℝ | X i ∉ Set.Icc σ (2 * σ)} := by
        intro X hX; simp only [Box, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hX
        simpa only [Set.mem_iUnion, Set.mem_setOf_eq] using hX
      refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
      have hpi : unifBox L σ {X : Fin L → ℝ | X i ∉ Set.Icc σ (2 * σ)} =
          (unifIcc σ) (Set.Icc σ (2 * σ))ᶜ := by
        haveI : IsProbabilityMeasure (unifIcc σ) := unifIcc_prob hσ
        unfold unifBox
        have hproj : {X : Fin L → ℝ | X i ∉ Set.Icc σ (2 * σ)} =
            (Function.eval i) ⁻¹' (Set.Icc σ (2 * σ))ᶜ := rfl
        rw [hproj, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Icc.compl,
          (measurePreserving_eval (fun _ => unifIcc σ) i).map_eq]
      rw [hpi]
      unfold unifIcc
      simp [Measure.restrict_apply measurableSet_Icc.compl]
    have hE_enn : ENNReal.ofReal (1 / 2) ≤ unifBox L σ E_dir := by
      have hr := rn_dir hUb0 hL hσ hek4 hsep
      have hnull : unifBox L σ (E_raw \ Box) = 0 := measure_mono_null (fun _ h => h.2) hBox_ae
      have hle : unifBox L σ E_raw ≤ unifBox L σ E_dir := by
        calc unifBox L σ E_raw ≤ unifBox L σ (E_dir ∪ (E_raw \ Box)) :=
              measure_mono (fun X hX => by by_cases hb : X ∈ Box <;> [exact Or.inl ⟨hb, hX⟩; exact Or.inr ⟨hX, hb⟩])
          _ ≤ unifBox L σ E_dir + unifBox L σ (E_raw \ Box) := measure_union_le _ _
          _ = unifBox L σ E_dir := by rw [hnull, add_zero]
      exact hr.trans hle
    have hX_lb : ∀ X ∈ E_dir,
        ENNReal.ofReal (1 / Ub * (1 / (12 * (2 * r_k + Z * invJVal J)) * (η ^ 3))) ≤
          ∫⁻ sd, ENNReal.ofReal ((gFn (sd, X)) ^ 2) ∂(seedRecMeas Ub) := by
      intro X hX
      have hX_box : ∀ i : Fin L, X i ∈ Set.Icc σ (2 * σ) := hE_sub hX
      have hX02 : ∀ i : Fin L, 0 ≤ X i ∧ X i ≤ 2 * σ := fun i =>
        ⟨hσ.le.trans (hX_box i).1, (hX_box i).2⟩
      obtain ⟨i₀, hi₀⟩ := hE_sep X hX
      let z₀ := fun u : Fin Ub => zflow L (Q₀ u) X
      let z' := fun u : Fin Ub => zflow L (Q' u) X
      let zp := fun u : Fin Ub => zflow L (Phat u) X
      let a := sortDesc z₀ i₀
      let b := sortDesc z' i₀
      let zhat := sortDesc zp i₀
      let lo := max 0 (zhat - r_k)
      let hi := min Z (zhat + r_k)
      let B := Set.Icc (min a b) (max a b)
      have hlip_z : ∀ (P Q : Fin Ub → Measure ℝ), InPop K W R P → InPop K W R Q →
          ∀ i : Fin Ub, |sortDesc (fun u => zflow L (P u) X) i -
            sortDesc (fun u => zflow L (Q u) X) i| ≤ 2 * σ * L * Dpop L P Q := by
        intro P Q hP hQ i
        refine sortDesc_lip ?_ i
        obtain ⟨τ, hτ⟩ := (Dpop_le_iff hUb0 (P := P) (Q := Q) (δ := Dpop L P Q)).1 le_rfl
        refine ⟨τ, fun u => ?_⟩
        have hdu := (Dunit_le_iff hL).1 (hτ u)
        have hker : ∀ j : Fin L, |ker (P u) j - ker (Q (τ u)) j| ≤ Dpop L P Q := fun j => hdu j
        calc |zflow L (P u) X - zflow L (Q (τ u)) X|
            = |∑ j : Fin L, (ker (P u) j - ker (Q (τ u)) j) * X j| := by
                simp only [zflow, ← Finset.sum_sub_distrib, sub_mul]
          _ ≤ ∑ j : Fin L, |(ker (P u) j - ker (Q (τ u)) j) * X j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin L, Dpop L P Q * (2 * σ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul, abs_of_nonneg (hX02 j).1]
                exact mul_le_mul (hker j) (hX02 j).2 (hX02 j).1 (Dpop_nonneg hUb0 hL P Q)
          _ = 2 * σ * L * Dpop L P Q := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
      have ha_hat : |a - zhat| ≤ r_k := by
        calc |a - zhat| ≤ 2 * σ * L * Dpop L Q₀ Phat := hlip_z Q₀ Phat hQ0 hPhat i₀
          _ = 2 * σ * L * Dpop L Phat Q₀ := by rw [Dpop_symm hUb0]
          _ ≤ 2 * σ * L * e_k := by gcongr
      have hb_hat : |b - zhat| ≤ r_k := by
        calc |b - zhat| ≤ 2 * σ * L * Dpop L Q' Phat := hlip_z Q' Phat hQ' hPhat i₀
          _ = 2 * σ * L * Dpop L Phat Q' := by rw [Dpop_symm hUb0]
          _ ≤ 2 * σ * L * e_k := by gcongr
      have hz_range : ∀ (P : Fin Ub → Measure ℝ), InPop K W R P →
          ∀ i : Fin Ub, 0 ≤ sortDesc (fun u => zflow L (P u) X) i ∧
            sortDesc (fun u => zflow L (P u) X) i ≤ Z := by
        intro P hP i
        have hsum_le : ∑ u : Fin Ub, zflow L (P u) X ≤ Z := by
          have := flow_lip hUb0 hL hR1 hW.le hσ.le le_rfl hP hP hX02
          -- use `flowP L P X 0 ≤ Z` from `flow_lip` proof: `flowP L P X 0 = ∑ u, max (zflow ...) 0 = ∑ u, zflow ...`
          have h0 : ∀ u, 0 ≤ zflow L (P u) X := fun u => by
            unfold zflow
            exact Finset.sum_nonneg fun j _ => mul_nonneg (ker_bounds hR1 (hP.cls u) j).1 (hX02 j).1
          have hF : flowP L P X 0 ≤ Z := by
            have hzero : InPop K W R (fun _ : Fin Ub => (0 : Measure ℝ)) :=
              ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => ⟨le_rfl, _hR0⟩, fun _ _ => le_rfl,
                by simp [hW.le], fun _ => by simp [atoms]⟩
            have hF0 : flowP L (fun _ : Fin Ub => (0 : Measure ℝ)) X 0 = 0 := by
              simp [flowP, zflow, ker]
            have hlip0 := (flow_lip hUb0 hL hR1 hW.le hσ.le le_rfl hP hzero hX02).trans (min_le_left _ _)
            rw [hF0, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _)] at hlip0
            exact hlip0
          calc ∑ u : Fin Ub, zflow L (P u) X
              = ∑ u : Fin Ub, max (zflow L (P u) X - 0) 0 :=
                  Finset.sum_congr rfl fun u _ => by rw [sub_zero, max_eq_left (h0 u)]
            _ = flowP L P X 0 := rfl
            _ ≤ Z := hF
        have h_nonneg : ∀ u, 0 ≤ zflow L (P u) X := fun u => by
          unfold zflow
          exact Finset.sum_nonneg fun j _ => mul_nonneg (ker_bounds hR1 (hP.cls u) j).1 (hX02 j).1
        set τ := Tuple.sort (fun u => OrderDual.toDual (zflow L (P u) X))
        constructor
        · exact h_nonneg (τ i)
        · calc sortDesc (fun u => zflow L (P u) X) i
              = zflow L (P (τ i)) X := rfl
            _ ≤ ∑ u : Fin Ub, zflow L (P u) X :=
                Finset.single_le_sum (fun u _ => h_nonneg u) (Finset.mem_univ _)
            _ ≤ Z := hsum_le
      have ha_range := hz_range Q₀ hQ0 i₀
      have hb_range := hz_range Q' hQ' i₀
      have hB_sub : B ⊆ Set.Icc lo hi := fun θ hθ => by
        have ha_lo : lo ≤ a := max_le ha_range.1 (by linarith [(abs_le.1 ha_hat).1])
        have ha_hi : a ≤ hi := le_min ha_range.2 (by linarith [(abs_le.1 ha_hat).2])
        have hb_lo : lo ≤ b := max_le hb_range.1 (by linarith [(abs_le.1 hb_hat).1])
        have hb_hi : b ≤ hi := le_min hb_range.2 (by linarith [(abs_le.1 hb_hat).2])
        exact ⟨le_trans (le_min ha_lo hb_lo) hθ.1, le_trans hθ.2 (max_le ha_hi hb_hi)⟩
      have hlo_nn : 0 ≤ lo := le_max_left _ _
      have hhi_Z : hi ≤ Z := min_le_left _ _
      have hlohi : lo ≤ hi := by
        have := hB_sub ⟨le_rfl, le_max_left a b |>.trans' (min_le_left a b)⟩
        exact this.1.trans this.2
      have hlen_hi : hi - lo ≤ 2 * r_k := by
        have h1 : lo ≥ zhat - r_k := le_max_right _ _
        have h2 : hi ≤ zhat + r_k := min_le_right _ _
        linarith
      -- Lower bound on the inner integral over `SeedRec Ub` by fixing `sd.2.1 = i₀`
      have hseed_lb : (1 / (Ub : ℝ≥0∞)) *
          ∫⁻ V, ∫⁻ U, ENNReal.ofReal ((flowP L Q₀ X (designRate J Z r_k Phat (V, i₀, U) X) -
            flowP L Q' X (designRate J Z r_k Phat (V, i₀, U) X)) ^ 2) ∂unif01 ∂unif01 ≤
          ∫⁻ sd, ENNReal.ofReal ((gFn (sd, X)) ^ 2) ∂(seedRecMeas Ub) := by
        have hg_eq : ∀ sd : SeedRec Ub, gFn (sd, X) =
            flowP L Q₀ X (designRate J Z r_k Phat sd X) -
            flowP L Q' X (designRate J Z r_k Phat sd X) := fun sd => by
          simp only [gFn, θFn, if_pos hX_box]
        simp_rw [hg_eq]
        have hVU_meas : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((flowP L Q₀ X (designRate J Z r_k Phat (p.1, i₀, p.2) X) -
            flowP L Q' X (designRate J Z r_k Phat (p.1, i₀, p.2) X)) ^ 2) :=
          (((hflowP_meas Q₀).comp (measurable_const.prodMk
            ((designRate_meas J Z r_k Phat).comp ((measurable_fst.prodMk (measurable_const.prodMk measurable_snd)).prodMk measurable_const)))).sub
            ((hflowP_meas Q').comp (measurable_const.prodMk
            ((designRate_meas J Z r_k Phat).comp ((measurable_fst.prodMk (measurable_const.prodMk measurable_snd)).prodMk measurable_const))))).pow_const 2 |>.ennreal_ofReal
        have hViU_meas : ∀ V : ℝ, Measurable fun p : Fin Ub × ℝ => ENNReal.ofReal
            ((flowP L Q₀ X (designRate J Z r_k Phat (V, p.1, p.2) X) -
              flowP L Q' X (designRate J Z r_k Phat (V, p.1, p.2) X)) ^ 2) := fun V =>
          (((hflowP_meas Q₀).comp (measurable_const.prodMk
            ((designRate_meas J Z r_k Phat).comp ((measurable_const.prodMk (measurable_fst.prodMk measurable_snd)).prodMk measurable_const)))).sub
            ((hflowP_meas Q').comp (measurable_const.prodMk
            ((designRate_meas J Z r_k Phat).comp ((measurable_const.prodMk (measurable_fst.prodMk measurable_snd)).prodMk measurable_const))))).pow_const 2 |>.ennreal_ofReal
        rw [seedRecMeas, lintegral_prod]
        · rw [← lintegral_const_mul _ hVU_meas.lintegral_prod_right']
          refine lintegral_mono fun V => ?_
          rw [lintegral_prod _ (hViU_meas V).aemeasurable]
          have h_atom : ∀ (f : Fin Ub → ℝ≥0∞),
              (1 / (Ub : ℝ≥0∞)) * f i₀ ≤ ∫⁻ i, f i ∂(PMF.uniformOfFintype (Fin Ub)).toMeasure := by
            intro f
            rw [lintegral_fintype]
            calc (1 / (Ub : ℝ≥0∞)) * f i₀
                = ((Ub : ℝ≥0∞)⁻¹) * f i₀ := by rw [one_div]
              _ ≤ ∑ i : Fin Ub, ((Fintype.card (Fin Ub) : ℝ≥0∞)⁻¹) * f i := by
                  rw [Fintype.card_fin]
                  exact Finset.single_le_sum (f := fun i => (Ub : ℝ≥0∞)⁻¹ * f i) (fun _ _ => bot_le)
                    (Finset.mem_univ i₀)
              _ = ∑ i : Fin Ub, f i * (PMF.uniformOfFintype (Fin Ub)).toMeasure {i} := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
                    PMF.uniformOfFintype_apply, Fintype.card_fin,
                    ENNReal.coe_inv (Nat.cast_ne_zero.mpr hUb0.ne'),
                    ENNReal.coe_natCast, mul_comm]
          exact h_atom fun i => ∫⁻ U, ENNReal.ofReal ((flowP L Q₀ X (designRate J Z r_k Phat (V, i, U) X) -
            flowP L Q' X (designRate J Z r_k Phat (V, i, U) X)) ^ 2) ∂unif01
        · exact (((hflowP_meas Q₀).comp (measurable_const.prodMk
            ((designRate_meas J Z r_k Phat).comp (measurable_id.prodMk measurable_const)))).sub
            ((hflowP_meas Q').comp (measurable_const.prodMk
            ((designRate_meas J Z r_k Phat).comp (measurable_id.prodMk measurable_const))))).pow_const 2 |>.ennreal_ofReal |>.aemeasurable
      -- Lower bound on `∫⁻ V, ∫⁻ U, f (θ(V, i₀, U))` by `volume.restrict B`
      have hθ_dom : ENNReal.ofReal (1 / (2 * r_k + Z * invJVal J)) *
          ∫⁻ θ in B, ENNReal.ofReal ((flowP L Q₀ X θ - flowP L Q' X θ) ^ 2) ≤
          ∫⁻ V, ∫⁻ U, ENNReal.ofReal ((flowP L Q₀ X (designRate J Z r_k Phat (V, i₀, U) X) -
            flowP L Q' X (designRate J Z r_k Phat (V, i₀, U) X)) ^ 2) ∂unif01 ∂unif01 := by
        let lawθ : Measure ℝ := (unif01.prod unif01).map
          fun p : ℝ × ℝ => designRate J Z r_k Phat (p.1, i₀, p.2) X
        have hθ_vu_meas : Measurable fun p : ℝ × ℝ => designRate J Z r_k Phat (p.1, i₀, p.2) X := by
          change Measurable ((fun q : SeedRec Ub × (Fin L → ℝ) => designRate J Z r_k Phat q.1 q.2) ∘
            (fun p : ℝ × ℝ => ((p.1, i₀, p.2), X)))
          exact (designRate_meas J Z r_k Phat).comp
            ((measurable_fst.prodMk (measurable_const.prodMk measurable_snd)).prodMk measurable_const)
        have h_law_eq : ∫⁻ V, ∫⁻ U, ENNReal.ofReal ((flowP L Q₀ X (designRate J Z r_k Phat (V, i₀, U) X) -
            flowP L Q' X (designRate J Z r_k Phat (V, i₀, U) X)) ^ 2) ∂unif01 ∂unif01 =
            ∫⁻ θ, ENNReal.ofReal ((flowP L Q₀ X θ - flowP L Q' X θ) ^ 2) ∂lawθ := by
          have hf_m : Measurable fun θ : ℝ => ENNReal.ofReal ((flowP L Q₀ X θ - flowP L Q' X θ) ^ 2) :=
            (((hflowP_meas Q₀).comp (measurable_const.prodMk measurable_id)).sub
             ((hflowP_meas Q').comp (measurable_const.prodMk measurable_id))).pow_const 2 |>.ennreal_ofReal
          have hcomp : ∫⁻ V, ∫⁻ U, ENNReal.ofReal ((flowP L Q₀ X (designRate J Z r_k Phat (V, i₀, U) X) -
              flowP L Q' X (designRate J Z r_k Phat (V, i₀, U) X)) ^ 2) ∂unif01 ∂unif01 =
              ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((flowP L Q₀ X (designRate J Z r_k Phat (p.1, i₀, p.2) X) -
                flowP L Q' X (designRate J Z r_k Phat (p.1, i₀, p.2) X)) ^ 2) ∂(unif01.prod unif01) :=
            (lintegral_prod _ (hf_m.comp hθ_vu_meas).aemeasurable).symm
          rw [hcomp, ← lintegral_map hf_m hθ_vu_meas]
        rw [h_law_eq]
        have h_smul_le : ENNReal.ofReal (1 / (2 * r_k + Z * invJVal J)) • volume.restrict B ≤ lawθ := by
          rw [Measure.le_iff]
          intro A hA
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA,
            Measure.map_apply hθ_vu_meas hA]
          have hAB : A ∩ B ⊆ Set.Icc lo hi := fun x hx => hB_sub hx.2
          have hAB_meas : MeasurableSet (A ∩ B) := hA.inter measurableSet_Icc
          have hvol_fin : volume (A ∩ B) < ⊤ :=
            (measure_mono hAB).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
          have hvol_eq : ENNReal.ofReal (volume.real (A ∩ B)) = volume (A ∩ B) := by
            rw [measureReal_def, ENNReal.ofReal_toReal hvol_fin.ne]
          have h_ind_le : ∫⁻ p : ℝ × ℝ, (A ∩ B).indicator 1 (designRate J Z r_k Phat (p.1, i₀, p.2) X)
              ∂(unif01.prod unif01) ≤ (unif01.prod unif01)
                ((fun p : ℝ × ℝ => designRate J Z r_k Phat (p.1, i₀, p.2) X) ⁻¹' A) := by
            rw [← lintegral_indicator_one (hθ_vu_meas hA)]
            refine lintegral_mono fun p => ?_
            by_cases hp : designRate J Z r_k Phat (p.1, i₀, p.2) X ∈ A ∩ B
            · have hpA : p ∈ (fun p : ℝ × ℝ => designRate J Z r_k Phat (p.1, i₀, p.2) X) ⁻¹' A := hp.1
              rw [Set.indicator_of_mem hp, Set.indicator_of_mem hpA]; simp only [Pi.one_apply, le_rfl]
            · simp only [Set.indicator_of_notMem hp, zero_le]
          refine le_trans ?_ h_ind_le
          have hf_ab : Measurable fun p : ℝ × ℝ =>
              (A ∩ B).indicator (1 : ℝ → ℝ≥0∞) (designRate J Z r_k Phat (p.1, i₀, p.2) X) :=
            (measurable_one.indicator hAB_meas).comp hθ_vu_meas
          rw [lintegral_prod _ hf_ab.aemeasurable]
          by_cases hJ : J = ⊤
          · have hinv0 : invJVal J = 0 := by simp [invJVal, hJ]
            have hrate_eq : ∀ V U, designRate J Z r_k Phat (V, i₀, U) X = contChoice lo hi U :=
              fun V U => by dsimp only [designRate]; exact ite_eq_left hJ
            simp_rw [hrate_eq]
            rw [lintegral_const, measure_univ, mul_one, hinv0, mul_zero, add_zero]
            have hcp := contChoice_prob hAB_meas hAB (by positivity : 0 < r_k) hlen_hi
            rw [← hvol_eq, ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
            exact hcp
          · have hj_pos : 0 < J.toNat := by
              cases J with
              | top => exact False.elim (hJ rfl)
              | coe n => exact Nat.pos_of_ne_zero (fun hn => hJ0 (by subst hn; rfl))
            have hinv_eq : invJVal J = (J.toNat : ℝ)⁻¹ := by simp [invJVal, hJ]
            have hrate_eq : ∀ V U, designRate J Z r_k Phat (V, i₀, U) X =
                menuChoice J.toNat (Z / J.toNat) V lo hi U :=
              fun V U => by dsimp only [designRate]; exact ite_eq_right hJ
            simp_rw [hrate_eq]
            have hmp := menuChoice_prob hj_pos (by positivity : 0 < Z / J.toNat)
              (by field_simp) hlo_nn hlohi hhi_Z hAB_meas hAB
            have hden_eq : hi - lo + Z / J.toNat ≤ 2 * r_k + Z * invJVal J := by
              rw [hinv_eq, div_eq_mul_inv]; linarith
            calc ENNReal.ofReal (1 / (2 * r_k + Z * invJVal J)) * volume (A ∩ B)
                = ENNReal.ofReal (volume.real (A ∩ B) / (2 * r_k + Z * invJVal J)) := by
                    rw [← hvol_eq, ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
              _ ≤ ENNReal.ofReal (volume.real (A ∩ B) / (hi - lo + Z / J.toNat)) := by
                    refine ENNReal.ofReal_le_ofReal ?_
                    exact div_le_div_of_nonneg_left measureReal_nonneg (by positivity) hden_eq
              _ ≤ _ := hmp
        have hmono := lintegral_mono' h_smul_le (le_rfl (a := fun θ =>
          ENNReal.ofReal ((flowP L Q₀ X θ - flowP L Q' X θ) ^ 2)))
        simpa [Measure.smul_apply] using hmono
      -- Curve integral lower bound on `B`
      have hcurve_lb : ENNReal.ofReal (η ^ 3 / 12) ≤
          ∫⁻ θ in B, ENNReal.ofReal ((flowP L Q₀ X θ - flowP L Q' X θ) ^ 2) := by
        let zs0 : ℕ → ℝ := fun u => if hu : u < Ub then sortDesc z₀ ⟨u, hu⟩ else 0
        let zs' : ℕ → ℝ := fun u => if hu : u < Ub then sortDesc z' ⟨u, hu⟩ else 0
        have hzs0_anti : ∀ i j, i ≤ j → j < Ub → zs0 j ≤ zs0 i := fun i j hij hj => by
          simp only [zs0, dif_pos hj, dif_pos (lt_of_le_of_lt hij hj)]
          exact sortDesc_antitone z₀ (Fin.mk_le_mk.2 hij)
        have hzs'_anti : ∀ i j, i ≤ j → j < Ub → zs' j ≤ zs' i := fun i j hij hj => by
          simp only [zs', dif_pos hj, dif_pos (lt_of_le_of_lt hij hj)]
          exact sortDesc_antitone z' (Fin.mk_le_mk.2 hij)
        have hflow_eq : ∀ (P : Fin Ub → Measure ℝ) (θ : ℝ),
            flowP L P X θ = flow Ub (fun u => if hu : u < Ub then
              sortDesc (fun v => zflow L (P v) X) ⟨u, hu⟩ else 0) θ := fun P θ => by
          unfold flowP flow
          rw [← Fin.sum_univ_eq_sum_range]
          have hcomp := Equiv.sum_comp
            (Tuple.sort (fun v => OrderDual.toDual (zflow L (P v) X)))
            (fun v => max (zflow L (P v) X - θ) 0)
          rw [← hcomp]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [sortDesc, u.isLt, dite_true]
        have hgap_a_b : η ≤ |max (zs0 i₀.1) 0 - max (zs' i₀.1) 0| := by
          simp only [zs0, zs', dif_pos i₀.isLt]
          rw [max_eq_left ha_range.1, max_eq_left hb_range.1]
          exact hi₀
        have hsep_B := standing_info_bound hzs0_anti hzs'_anti i₀.isLt le_rfl hgap_a_b hη_pos.le
        have hB_eq : Set.Icc (min (max (zs0 i₀.1) 0) (max (zs' i₀.1) 0))
            (max (max (zs0 i₀.1) 0) (max (zs' i₀.1) 0)) = B := by
          simp only [zs0, zs', dif_pos i₀.isLt]
          rw [max_eq_left ha_range.1, max_eq_left hb_range.1]
        rw [hB_eq] at hsep_B
        have h_int_eq_B : ∫ θ in B, (flowP L Q₀ X θ - flowP L Q' X θ) ^ 2 =
            ∫ θ in B, (flow Ub zs0 θ - flow Ub zs' θ) ^ 2 := by
          refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
          rw [hflow_eq Q₀ θ, hflow_eq Q' θ]
        rw [← h_int_eq_B] at hsep_B
        have h_integrable_B : IntegrableOn (fun θ => (flowP L Q₀ X θ - flowP L Q' X θ) ^ 2) B := by
          refine IntegrableOn.of_bound (measure_Icc_lt_top) ?_ (Z ^ 2) ?_
          · exact (((hflowP_meas Q₀).comp (measurable_const.prodMk measurable_id)).sub
              ((hflowP_meas Q').comp (measurable_const.prodMk measurable_id))).pow_const 2 |>.aestronglyMeasurable.restrict
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            have hθ0 : 0 ≤ θ := (le_min ha_range.1 hb_range.1).trans hθ.1
            have hlipθ : |flowP L Q₀ X θ - flowP L Q' X θ| ≤ Z :=
              (flow_lip hUb0 hL hR1 hW.le hσ.le hθ0 hQ0 hQ' hX02).trans (min_le_left _ _)
            exact pow_le_pow_left₀ (abs_nonneg _) hlipθ 2
        -- Wait: let's use `ae_restrict_mem measurableSet_Icc` cleanly!
        have h_ofReal := ofReal_integral_eq_lintegral_ofReal h_integrable_B
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        rw [← h_ofReal]
        exact ENNReal.ofReal_le_ofReal hsep_B
      calc ENNReal.ofReal (1 / Ub * (1 / (12 * (2 * r_k + Z * invJVal J)) * η ^ 3))
          = (1 / (Ub : ℝ≥0∞)) * (ENNReal.ofReal (1 / (2 * r_k + Z * invJVal J)) *
              ENNReal.ofReal (η ^ 3 / 12)) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hUb0), ENNReal.ofReal_one,
                ENNReal.ofReal_natCast]
              congr 1
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              have hden : (2 * r_k + Z * invJVal J) ≠ 0 := by positivity
              exact congrArg ENNReal.ofReal (by field_simp [hden])
        _ ≤ (1 / (Ub : ℝ≥0∞)) * (ENNReal.ofReal (1 / (2 * r_k + Z * invJVal J)) *
              ∫⁻ θ in B, ENNReal.ofReal ((flowP L Q₀ X θ - flowP L Q' X θ) ^ 2)) := by
              gcongr
        _ ≤ (1 / (Ub : ℝ≥0∞)) * ∫⁻ V, ∫⁻ U, ENNReal.ofReal ((flowP L Q₀ X (designRate J Z r_k Phat (V, i₀, U) X) -
              flowP L Q' X (designRate J Z r_k Phat (V, i₀, U) X)) ^ 2) ∂unif01 ∂unif01 := by
              gcongr
        _ ≤ ∫⁻ sd, ENNReal.ofReal ((gFn (sd, X)) ^ 2) ∂(seedRecMeas Ub) := hseed_lb
    have hunif_lb : ENNReal.ofReal (1 / 2 * (1 / Ub * (1 / (12 * (2 * r_k + Z * invJVal J)) * η ^ 3))) ≤
        ∫⁻ X, ∫⁻ sd, ENNReal.ofReal ((gFn (sd, X)) ^ 2) ∂(seedRecMeas Ub) ∂(unifBox L σ) := by
      calc ENNReal.ofReal (1 / 2 * (1 / Ub * (1 / (12 * (2 * r_k + Z * invJVal J)) * η ^ 3)))
          = ENNReal.ofReal (1 / Ub * (1 / (12 * (2 * r_k + Z * invJVal J)) * η ^ 3)) *
              ENNReal.ofReal (1 / 2) := by
              rw [ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal (1 / 2))]
        _ ≤ ENNReal.ofReal (1 / Ub * (1 / (12 * (2 * r_k + Z * invJVal J)) * η ^ 3)) *
              unifBox L σ E_dir := by gcongr
        _ = ∫⁻ _ in E_dir, ENNReal.ofReal (1 / Ub * (1 / (12 * (2 * r_k + Z * invJVal J)) * η ^ 3))
              ∂(unifBox L σ) := by rw [setLIntegral_const]
        _ ≤ ∫⁻ X in E_dir, ∫⁻ sd, ENNReal.ofReal ((gFn (sd, X)) ^ 2) ∂(seedRecMeas Ub)
              ∂(unifBox L σ) := setLIntegral_mono' hE_meas hX_lb
        _ ≤ ∫⁻ X, ∫⁻ sd, ENNReal.ofReal ((gFn (sd, X)) ^ 2) ∂(seedRecMeas Ub)
              ∂(unifBox L σ) := setLIntegral_le_lintegral _ _
    have hstage := stage_info_bound hUb0 hL hσ hW hek hinvJ
    calc ENNReal.ofReal v_k
        ≤ ENNReal.ofReal (p0Box L * (1 / 2 * (1 / Ub * (1 / (12 * (2 * r_k + Z * invJVal J)) * η ^ 3)))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            refine hstage.trans (le_of_eq ?_)
            simp only [η]; ring
      _ = ENNReal.ofReal (p0Box L) *
            ENNReal.ofReal (1 / 2 * (1 / Ub * (1 / (12 * (2 * r_k + Z * invJVal J)) * η ^ 3))) := by
            rw [ENNReal.ofReal_mul (p0Box_pos L).le]
      _ ≤ ENNReal.ofReal (p0Box L) *
            ∫⁻ X, ∫⁻ sd, ENNReal.ofReal ((gFn (sd, X)) ^ 2) ∂(seedRecMeas Ub) ∂(unifBox L σ) := by
            gcongr
      _ ≤ ∫⁻ X, ∫⁻ sd, ENNReal.ofReal ((gFn (sd, X)) ^ 2) ∂(seedRecMeas Ub) ∂(seqLaw σ μ_t L) :=
            hbox_dom
  exact ls_single_record hs hZ hvk hg_meas hh_meas hg_bdd hvar hh_bdd

end RateNoticeFull

end V77RateNoticeFull
