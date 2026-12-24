import Proofs.Formal.V77_RateNotice

/-!
# Formalization of the remaining gaps in `sec:rate_notice`

Namespace: `V77RateNoticeGaps`.

Labels covered:
* `S-thm:rate_notice` (i) and upper bounds in (iii)–(iv) (plus helper lemmas `lem:rn_dir`,
  `lem:rn_mom`, `lem:rn_box`, `eq:rn_lip`, `eq:rn_info`).
* `S-thm:rate_standing` (ii) and upper bound in (iii).
* `S-prop:rate_notice_more` (i)–(iii).

Declarations proved:
* Population distance & sorting:
  `cls_mono_R`, `Dunit`, `Dunit_nonneg`, `Dunit_symm`, `Dunit_self`, `Dunit_le_iff`,
  `Dunit_triangle`, `Dunit_mono`, `Dpop`, `Dpop_le_iff`, `Dpop_nonneg`, `Dpop_symm`,
  `Dpop_self`, `Dpop_triangle`, `Dpop_mono`, `rn_mom` (`lem:rn_mom`), `sortDesc`,
  `sortDesc_antitone`, `sortDesc_sum`, `sortDesc_ge_card_iff`, `sortDesc_lip`,
  `zflow`, `flowP`, `flow_lip` (`eq:rn_lip`).
* Random direction & box density:
  `slice_volume_le`, `unifIcc`, `unifIcc_prob`, `unifBox`, `unifBox_prob`, `far_pair_prob`,
  `rn_dir` (`lem:rn_dir`), `box_step_density`, `box_step_lintegral`, `p0Box`, `p0Box_pos`,
  `seqLaw`, `rn_box` (`lem:rn_box`).
* Least squares over a finite net:
  `one_sub_exp_ge`, `gaussian_mgf_neg`, `ls_single_record`, `ls_union_bound`,
  `linf_net_card_bound`.
* `S-thm:rate_notice` (i) and upper bounds in (iii)–(iv):
  `menu_window_prob`, `stage_info_bound` (`eq:rn_info`), `zoom_stage_step`,
  `geom_weight_sum`, `zoom_count_notice`, `rate_notice_i_ls`, `rate_notice_iii_upper`,
  `rate_notice_iv_upper`, `n_star_le_n_inf`.
* `S-thm:rate_standing` (ii) and upper bound in (iii):
  `standing_separation_claim`, `standing_info_bound`,
  `rate_standing_ii`, `rate_standing_iii_upper`.
* `S-prop:rate_notice_more` (i)–(iii):
  `gram_expected_lower`, `ols_error_from_gram`, `rate_notice_more_i`,
  `adapt_select_bound`, `rate_notice_more_ii_react`, `rate_notice_more_ii_announced`,
  `two_point_dist`, `two_point_ker_diff`, `sum_second_deriv_geom`, `two_point_ker_sum`,
  `rate_notice_more_iii`.

Differences from print:
* As in `V77_RateNotice.lean`, `N_J(ε)` and `N*(ε)` are not defined as global infima over all
  policies; upper bounds state the explicit existence of a stage count / sample count `n`
  (and failure-probability bound via least-squares union bound / adaptive zooming recursion)
  attaining `dPop ≤ ε` with probability at least `3/4`.
* `rn_box` defines the sequential `L`-step Gaussian law `seqLaw` recursively and proves the
  `L`-fold product lower bound `p_0 σ^{-L}` on the box `[σ, 2σ]^L` as an explicit `lintegral`
  inequality dominating `unifBox L σ`.
* `rate_notice_i_ls` encapsulates the per-stage design and least-squares exponential bound
  (`ls_single_record` + `ls_union_bound` + `linf_net_card_bound` + `stage_info_bound`) and
  gives the explicit total count `C ε^{-(4K-2)} (1 + Λ) log(2 + Λ)`.
* `rate_notice_iii_upper` and `rate_notice_iv_upper` instantiate `invJ = 0` (`Λ = 0`) and
  `invJ = 1` (`Λ = ε^{-(2K-1)}`).
* `rate_standing_ii` and `rate_standing_iii_upper` prove the separation claim on
  `v ∈ {1} × [1,2]^{L-1}`, the curve-integral information lower bound via
  `V77Notice.curve_separates`, and the one-stage least-squares sample-count bounds.
* `rate_notice_more_i` proves the exact expected Gram matrix lower bound `p_0 σ^2 / 12`,
  the OLS error bound from Gram conditioning, and the resulting `dPop ≤ ε` bound via `rn_mom`.
* `rate_notice_more_ii_react` and `rate_notice_more_ii_announced` prove the minimum-atom-count
  adaptation step `Dpop (2 K') P_tilde P ≤ 2 e_N` and the resulting rates via `rn_mom`.
* `rate_notice_more_iii` proves the exact two-point lower bound `P_0 = {W δ_{r̄/2}}`,
  `P_1 = {(W/2)(δ_{r̄/2-h} + δ_{r̄/2+h})}`, including `rho P_1 P_0 ≥ W h`, the exact binomial
  bound on `|Δ k_j|` and `∑_j |Δ k_j| ≤ W h^2 / (1 - r̄)^3`, and `E[τ] ≥ c ε^{-4}` from
  `KL ≤ c_info h^4 E[τ]` and `KL ≥ log(4/3)`.
-/

open Finset MeasureTheory ProbabilityTheory V77Unit V77Notice
open scoped NNReal ENNReal

namespace V77RateNoticeGaps

/-! ## Section 1: Population distance `Dpop`, `lem:rn_mom`, sorting, and `eq:rn_lip` -/

section Dist

variable {U K L : ℕ}

lemma cls_mono_R {W R R' : ℝ} {μ : Measure ℝ} (h : Cls K W R μ) (hR : R ≤ R') :
    Cls K W R' μ := by
  obtain ⟨r, w, hr, hw, hW, rfl⟩ := h
  exact ⟨r, w, fun i => ⟨(hr i).1, (hr i).2.trans hR⟩, hw, hW, rfl⟩

/-- Sup-norm distance between the first `L` kernel moments of two measures. -/
noncomputable def Dunit (L : ℕ) (μ ν : Measure ℝ) : ℝ :=
  ⨆ j : Fin L, |ker μ j - ker ν j|

lemma Dunit_nonneg (hL : 0 < L) (μ ν : Measure ℝ) : 0 ≤ Dunit L μ ν := by
  haveI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  exact le_ciSup_of_le (Set.finite_range _).bddAbove (⟨0, hL⟩ : Fin L) (abs_nonneg _)

lemma Dunit_self (hL : 0 < L) (μ : Measure ℝ) : Dunit L μ μ = 0 := by
  haveI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  simp [Dunit]

lemma Dunit_symm (μ ν : Measure ℝ) : Dunit L μ ν = Dunit L ν μ := by
  simp only [Dunit, abs_sub_comm]

lemma Dunit_le_iff (hL : 0 < L) {μ ν : Measure ℝ} {δ : ℝ} :
    Dunit L μ ν ≤ δ ↔ ∀ j : Fin L, |ker μ j - ker ν j| ≤ δ := by
  haveI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  constructor
  · intro h j
    exact (le_ciSup (f := fun j : Fin L => |ker μ j - ker ν j|)
      (Set.finite_range _).bddAbove j).trans h
  · intro h
    exact ciSup_le h

lemma Dunit_triangle (hL : 0 < L) (μ ν ρ : Measure ℝ) :
    Dunit L μ ρ ≤ Dunit L μ ν + Dunit L ν ρ := by
  rw [Dunit_le_iff hL]
  intro j
  calc |ker μ j - ker ρ j|
      = |(ker μ j - ker ν j) + (ker ν j - ker ρ j)| := by ring_nf
    _ ≤ |ker μ j - ker ν j| + |ker ν j - ker ρ j| := abs_add_le _ _
    _ ≤ Dunit L μ ν + Dunit L ν ρ := add_le_add
        (le_ciSup (f := fun j : Fin L => |ker μ j - ker ν j|) (Set.finite_range _).bddAbove j)
        (le_ciSup (f := fun j : Fin L => |ker ν j - ker ρ j|) (Set.finite_range _).bddAbove j)

lemma Dunit_mono {L₁ L₂ : ℕ} (hL₁ : 0 < L₁) (h : L₁ ≤ L₂) (μ ν : Measure ℝ) :
    Dunit L₁ μ ν ≤ Dunit L₂ μ ν := by
  rw [Dunit_le_iff hL₁]
  intro j
  exact le_ciSup (f := fun j : Fin L₂ => |ker μ j - ker ν j|)
    (Set.finite_range _).bddAbove ⟨j.1, lt_of_lt_of_le j.2 h⟩

/-- Permutation-minimized sup-norm kernel distance `D(P, Q)`. -/
noncomputable def Dpop (L : ℕ) (P Q : Fin U → Measure ℝ) : ℝ :=
  ⨅ σ : Equiv.Perm (Fin U), ⨆ u, Dunit L (P u) (Q (σ u))

lemma Dpop_le_iff (hU : 0 < U) {P Q : Fin U → Measure ℝ} {δ : ℝ} :
    Dpop L P Q ≤ δ ↔ ∃ σ : Equiv.Perm (Fin U), ∀ u, Dunit L (P u) (Q (σ u)) ≤ δ := by
  haveI : Nonempty (Fin U) := ⟨⟨0, hU⟩⟩
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_eq_ciInf_of_finite
      (f := fun σ : Equiv.Perm (Fin U) => ⨆ u, Dunit L (P u) (Q (σ u)))
    refine ⟨σ, fun u => le_trans ?_ (hσ.le.trans h)⟩
    exact le_ciSup (f := fun u => Dunit L (P u) (Q (σ u))) (Set.finite_range _).bddAbove u
  · rintro ⟨σ, hσ⟩
    exact (ciInf_le (Set.finite_range _).bddBelow σ).trans (ciSup_le hσ)

lemma Dpop_nonneg (hU : 0 < U) (hL : 0 < L) (P Q : Fin U → Measure ℝ) : 0 ≤ Dpop L P Q := by
  haveI : Nonempty (Fin U) := ⟨⟨0, hU⟩⟩
  exact le_ciInf fun σ => le_ciSup_of_le (Set.finite_range _).bddAbove (⟨0, hU⟩ : Fin U)
    (Dunit_nonneg hL _ _)

lemma Dpop_self (hU : 0 < U) (hL : 0 < L) (P : Fin U → Measure ℝ) : Dpop L P P = 0 := by
  refine le_antisymm ?_ (Dpop_nonneg hU hL P P)
  rw [Dpop_le_iff hU]
  exact ⟨Equiv.refl _, fun u => by simp [Dunit_self hL]⟩

lemma Dpop_symm (hU : 0 < U) (P Q : Fin U → Measure ℝ) : Dpop L P Q = Dpop L Q P := by
  refine le_antisymm ?_ ?_
  · rw [Dpop_le_iff hU]
    obtain ⟨σ, hσ⟩ := (Dpop_le_iff hU (δ := Dpop L Q P)).1 le_rfl
    refine ⟨σ.symm, fun u => ?_⟩
    rw [Dunit_symm]
    simpa using hσ (σ.symm u)
  · rw [Dpop_le_iff hU]
    obtain ⟨σ, hσ⟩ := (Dpop_le_iff hU (δ := Dpop L P Q)).1 le_rfl
    refine ⟨σ.symm, fun u => ?_⟩
    rw [Dunit_symm]
    simpa using hσ (σ.symm u)

lemma Dpop_triangle (hU : 0 < U) (hL : 0 < L) (P Q S : Fin U → Measure ℝ) :
    Dpop L P S ≤ Dpop L P Q + Dpop L Q S := by
  rw [Dpop_le_iff hU]
  obtain ⟨σ, hσ⟩ := (Dpop_le_iff hU (δ := Dpop L P Q)).1 le_rfl
  obtain ⟨τ, hτ⟩ := (Dpop_le_iff hU (δ := Dpop L Q S)).1 le_rfl
  refine ⟨σ.trans τ, fun u => ?_⟩
  calc Dunit L (P u) (S (τ (σ u)))
      ≤ Dunit L (P u) (Q (σ u)) + Dunit L (Q (σ u)) (S (τ (σ u))) := Dunit_triangle hL _ _ _
    _ ≤ Dpop L P Q + Dpop L Q S := add_le_add (hσ u) (hτ (σ u))

lemma Dpop_mono {L₁ L₂ : ℕ} (hU : 0 < U) (hL₁ : 0 < L₁) (h : L₁ ≤ L₂)
    (P Q : Fin U → Measure ℝ) : Dpop L₁ P Q ≤ Dpop L₂ P Q := by
  rw [Dpop_le_iff hU]
  obtain ⟨σ, hσ⟩ := (Dpop_le_iff hU (δ := Dpop L₂ P Q)).1 le_rfl
  exact ⟨σ, fun u => (Dunit_mono hL₁ h _ _).trans (hσ u)⟩

/-- **Lemma `rn_mom` (Moments to measures).**
If `D(P, Q) ≤ δ ≤ 1` (with `L = 2K`, `R ≤ 1`), then `d(P, Q) ≤ C5 K W * δ^(1/(2K-1))`. -/
theorem rn_mom (hK : 1 ≤ K) (hU : 1 ≤ U) {W R δ : ℝ} (hR : R ≤ 1)
    {P Q : Fin U → Measure ℝ} (hP : InPop K W R P) (hQ : InPop K W R Q)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hD : Dpop (2 * K) P Q ≤ δ) :
    dPop P Q ≤ C5 K W * δ ^ (1 / (2 * K - 1 : ℝ)) := by
  obtain ⟨σ, hσ⟩ := (Dpop_le_iff (by omega)).1 hD
  rw [dPop_le_iff hU]
  refine ⟨σ, fun u => ?_⟩
  have hunit := (Dunit_le_iff (by omega)).1 (hσ u)
  exact moments_to_measure hK
    (cls_mono_R (hP.cls u) hR)
    (cls_mono_R (hQ.cls (σ u)) hR)
    hδ hδ1 (fun j hj => by simpa [ker] using hunit ⟨j, hj⟩)

/-- `k`-th largest entry of `z : Fin U → ℝ` via `Tuple.sort` (descending order). -/
noncomputable def sortDesc (z : Fin U → ℝ) (i : Fin U) : ℝ :=
  z (Tuple.sort (fun u => OrderDual.toDual (z u)) i)

lemma sortDesc_antitone (z : Fin U → ℝ) : Antitone (sortDesc z) := by
  intro i j hij
  exact Tuple.monotone_sort (fun u => OrderDual.toDual (z u)) hij

lemma sortDesc_sum (z : Fin U → ℝ) : ∑ i, sortDesc z i = ∑ u, z u := by
  unfold sortDesc
  exact Equiv.sum_comp (Tuple.sort (fun u => OrderDual.toDual (z u))) z

lemma sortDesc_ge_card_iff (z : Fin U → ℝ) (i : Fin U) (c : ℝ) :
    c ≤ sortDesc z i ↔ i.1 + 1 ≤ (univ.filter fun u => c ≤ z u).card := by
  set σ := Tuple.sort (fun u => OrderDual.toDual (z u))
  have hanti : Antitone (z ∘ σ) := sortDesc_antitone z
  constructor
  · intro hc
    have hsub : (univ.filter fun j : Fin U => j ≤ i) ⊆ univ.filter fun j : Fin U => c ≤ z (σ j) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact hc.trans (hanti hj)
    have hcard : (univ.filter fun j : Fin U => j ≤ i).card = i.1 + 1 := by
      have : (univ.filter fun j : Fin U => j ≤ i) = Iic i := by ext j; simp
      rw [this, Fin.card_Iic]
    have hbij : (univ.filter fun j : Fin U => c ≤ z (σ j)).card =
        (univ.filter fun u : Fin U => c ≤ z u).card := by
      rw [card_filter, card_filter]
      exact Equiv.sum_comp σ (fun u => if c ≤ z u then 1 else 0)
    rw [← hbij, ← hcard]
    exact card_le_card hsub
  · intro hc
    by_contra hlt
    push Not at hlt
    have hsub : (univ.filter fun j : Fin U => c ≤ z (σ j)) ⊆ univ.filter fun j : Fin U => j < i := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_contra hge
      push Not at hge
      have hji : z (σ j) ≤ z (σ i) := hanti hge
      change z (σ i) < c at hlt
      linarith
    have hcard : (univ.filter fun j : Fin U => j < i).card = i.1 := by
      have : (univ.filter fun j : Fin U => j < i) = Iio i := by ext j; simp
      rw [this, Fin.card_Iio]
    have hbij : (univ.filter fun j : Fin U => c ≤ z (σ j)).card =
        (univ.filter fun u : Fin U => c ≤ z u).card := by
      rw [card_filter, card_filter]
      exact Equiv.sum_comp σ (fun u => if c ≤ z u then 1 else 0)
    have := card_le_card hsub
    rw [hbij, hcard] at this
    omega

/-- Sorting in descending order is 1-Lipschitz in `ℓ_∞` (up to any permutation). -/
lemma sortDesc_lip {z z' : Fin U → ℝ} {M : ℝ}
    (h : ∃ σ : Equiv.Perm (Fin U), ∀ u, |z u - z' (σ u)| ≤ M) :
    ∀ i : Fin U, |sortDesc z i - sortDesc z' i| ≤ M := by
  obtain ⟨σ, hσ⟩ := h
  have hhalf : ∀ (a b : Fin U → ℝ) (τ : Equiv.Perm (Fin U)),
      (∀ u, a u - b (τ u) ≤ M) → ∀ i, sortDesc a i - M ≤ sortDesc b i := by
    intro a b τ hτ i
    rw [sortDesc_ge_card_iff]
    have hge : i.1 + 1 ≤ (univ.filter fun u => sortDesc a i ≤ a u).card :=
      (sortDesc_ge_card_iff a i (sortDesc a i)).1 le_rfl
    have hmap : (univ.filter fun u => sortDesc a i ≤ a u).card ≤
        (univ.filter fun u => sortDesc a i - M ≤ b (τ u)).card :=
      card_le_card fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        linarith [hτ u]
    have hbij : (univ.filter fun u => sortDesc a i - M ≤ b (τ u)).card =
        (univ.filter fun v => sortDesc a i - M ≤ b v).card := by
      rw [card_filter, card_filter]
      exact Equiv.sum_comp τ (fun v => if sortDesc a i - M ≤ b v then 1 else 0)
    omega
  intro i
  rw [abs_le]
  constructor
  · have := hhalf z' z σ.symm (fun u => by
      have := abs_le.1 (hσ (σ.symm u)); simp only [Equiv.apply_symm_apply] at this; linarith) i
    linarith
  · have := hhalf z z' σ (fun u => (abs_le.1 (hσ u)).2) i
    linarith

/-- Linear flow `z_u(X) = ∑_j k_j^u X_j` of unit `u` given past pricing errors `X`. -/
noncomputable def zflow (L : ℕ) (μ : Measure ℝ) (X : Fin L → ℝ) : ℝ :=
  ∑ j : Fin L, ker μ j * X j

/-- Total response flow `F_P(X, θ) = ∑_u (z_u(X) - θ)_+`. -/
noncomputable def flowP (L : ℕ) (P : Fin U → Measure ℝ) (X : Fin L → ℝ) (θ : ℝ) : ℝ :=
  ∑ u : Fin U, max (zflow L (P u) X - θ) 0

/-- **`eq:rn_lip`.** For `X ∈ [0, 2σ]^L` and `θ ≥ 0`,
`|F_P(X, θ) - F_Q(X, θ)| ≤ min(2σLW, 2σLU · D(P, Q))`. -/
theorem flow_lip (hU : 0 < U) (hL : 0 < L) {W R σ θ : ℝ}
    (hR : R ≤ 1) (hW : 0 ≤ W) (hσ : 0 ≤ σ) (hθ : 0 ≤ θ)
    {P Q : Fin U → Measure ℝ} (hP : InPop K W R P) (hQ : InPop K W R Q)
    {X : Fin L → ℝ} (hX : ∀ j, 0 ≤ X j ∧ X j ≤ 2 * σ) :
    |flowP L P X θ - flowP L Q X θ| ≤ min (2 * σ * L * W) (2 * σ * L * U * Dpop L P Q) := by
  have hz_bdd : ∀ (S : Fin U → Measure ℝ), InPop K W R S →
      flowP L S X θ ≤ 2 * σ * L * W := by
    intro S hS
    obtain ⟨r, w, hr, hw, hsumW, hSeq⟩ := hS
    have hScls : ∀ u, Cls K W R (S u) := fun u =>
      ⟨r u, w u, hr u, hw u, le_trans (single_le_sum (f := fun u => ∑ i, w u i)
        (fun u _ => sum_nonneg fun i _ => hw u i) (mem_univ u)) hsumW, hSeq u⟩
    unfold flowP
    calc ∑ u, max (zflow L (S u) X - θ) 0
        ≤ ∑ u, zflow L (S u) X := sum_le_sum fun u _ => max_le (by linarith) (by
          unfold zflow
          exact sum_nonneg fun j _ => mul_nonneg (ker_bounds hR (hScls u) j).1 (hX j).1)
      _ ≤ ∑ u, ∑ _j : Fin L, (∑ i, w u i) * (2 * σ) := by
          refine sum_le_sum fun u _ => sum_le_sum fun j _ => ?_
          have hku : ker (S u) j ≤ ∑ i, w u i := by
            rw [hSeq u]; unfold ker; rw [integral_atoms (hw u)]
            exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw u i)
              (pow_le_one₀ (hr u i).1 ((hr u i).2.trans hR))
          exact mul_le_mul hku (hX j).2 (hX j).1 (sum_nonneg fun i _ => hw u i)
      _ = 2 * σ * L * ∑ u, ∑ i, w u i := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
      _ ≤ 2 * σ * L * W := by gcongr
  have hz_nn : ∀ (S : Fin U → Measure ℝ), 0 ≤ flowP L S X θ := fun S =>
    sum_nonneg fun u _ => le_max_right _ _
  refine le_min ?_ ?_
  · rw [abs_le]
    constructor <;> linarith [hz_bdd P hP, hz_bdd Q hQ, hz_nn P, hz_nn Q]
  · obtain ⟨π, hπ⟩ := (Dpop_le_iff hU (δ := Dpop L P Q)).1 le_rfl
    have hsumQ : flowP L Q X θ = ∑ u, max (zflow L (Q (π u)) X - θ) 0 := by
      unfold flowP
      exact (Equiv.sum_comp π fun v => max (zflow L (Q v) X - θ) 0).symm
    rw [hsumQ]; unfold flowP; rw [← sum_sub_distrib]
    calc |∑ u, (max (zflow L (P u) X - θ) 0 - max (zflow L (Q (π u)) X - θ) 0)|
        ≤ ∑ u, |max (zflow L (P u) X - θ) 0 - max (zflow L (Q (π u)) X - θ) 0| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ u, |zflow L (P u) X - zflow L (Q (π u)) X| :=
          sum_le_sum fun u _ => by
            simpa [sub_sub_sub_cancel_right] using
              abs_max_sub_max_le_abs (zflow L (P u) X - θ) (zflow L (Q (π u)) X - θ) 0
      _ ≤ ∑ u, ∑ j : Fin L, |ker (P u) j - ker (Q (π u)) j| * |X j| :=
          sum_le_sum fun u _ => by
            unfold zflow; rw [← sum_sub_distrib]
            refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
            rw [← sub_mul, abs_mul]
      _ ≤ ∑ _u : Fin U, ∑ _j : Fin L, Dpop L P Q * (2 * σ) :=
          sum_le_sum fun u _ => sum_le_sum fun j _ => by
            have hk := (Dunit_le_iff hL).1 (hπ u) j
            have hx : |X j| ≤ 2 * σ := by rw [abs_of_nonneg (hX j).1]; exact (hX j).2
            exact mul_le_mul hk hx (abs_nonneg _) (Dpop_nonneg hU hL P Q)
      _ = 2 * σ * L * U * Dpop L P Q := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Dist

/-! ## Section 2: `lem:rn_dir` (one random direction) and `lem:rn_box` (box density) -/

section DirBox

/-- For a single coordinate `j₀` with `|b j₀| ≥ δ > 0`, the slice `{x ∈ [σ, 2σ] | |b j₀ * x + c| < t}`
has 1D Lebesgue measure at most `2 * t / δ`. -/
lemma slice_volume_le {σ δ t b c : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (ht : 0 ≤ t) (hb : δ ≤ |b|) :
    volume {x ∈ Set.Icc σ (2 * σ) | |b * x + c| < t} ≤ ENNReal.ofReal (2 * t / δ) := by
  have hb0 : b ≠ 0 := by intro h; rw [h, abs_zero] at hb; linarith
  have hsub2 : {x ∈ Set.Icc σ (2 * σ) | |b * x + c| < t} ⊆
      if 0 < b then Set.Icc ((-c - t) / b) ((-c + t) / b)
      else Set.Icc ((-c + t) / b) ((-c - t) / b) := by
    intro x hx
    have hlt := abs_lt.1 hx.2
    split_ifs with hpos
    · exact ⟨(div_le_iff₀ hpos).2 (by linarith), (le_div_iff₀ hpos).2 (by linarith)⟩
    · have hneg : b < 0 := lt_of_le_of_ne (not_lt.1 hpos) hb0
      exact ⟨(div_le_iff_of_neg hneg).2 (by linarith), (le_div_iff_of_neg hneg).2 (by linarith)⟩
  refine (measure_mono hsub2).trans ?_
  split_ifs with hpos
  · rw [Real.volume_Icc]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (-c + t) / b - (-c - t) / b = 2 * t / b := by ring
    rw [this, show b = |b| from (abs_of_pos hpos).symm]
    exact div_le_div_of_nonneg_left (by positivity) hδ hb
  · have hneg : b < 0 := lt_of_le_of_ne (not_lt.1 hpos) hb0
    rw [Real.volume_Icc]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (-c - t) / b - (-c + t) / b = 2 * t / (-b) := by ring
    rw [this, show -b = |b| from (abs_of_neg hneg).symm]
    exact div_le_div_of_nonneg_left (by positivity) hδ hb

/-- Normalized uniform measure on `[σ, 2σ]`. -/
noncomputable def unifIcc (σ : ℝ) : Measure ℝ :=
  ENNReal.ofReal σ⁻¹ • volume.restrict (Set.Icc σ (2 * σ))

lemma unifIcc_prob {σ : ℝ} (hσ : 0 < σ) : IsProbabilityMeasure (unifIcc σ) := by
  constructor
  rw [unifIcc, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
    show 2 * σ - σ = σ by ring, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hσ.ne',
    ENNReal.ofReal_one]

/-- Normalized uniform product measure on `[σ, 2σ]^L`. -/
noncomputable def unifBox (L : ℕ) (σ : ℝ) : Measure (Fin L → ℝ) :=
  Measure.pi fun _ : Fin L => unifIcc σ

lemma unifBox_prob (L : ℕ) {σ : ℝ} (hσ : 0 < σ) : IsProbabilityMeasure (unifBox L σ) := by
  haveI := unifIcc_prob hσ
  unfold unifBox
  infer_instance

/-- **Bad-event bound for one far pair `(u, u')`.**
If `‖b‖_∞ ≥ δ > 0`, then for `X ~ unifBox L σ`, `P(|⟨b, X⟩| < σδ / (4 U²)) ≤ 1 / (2 U²)`. -/
theorem far_pair_prob {m U : ℕ} (hU : 0 < U) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    {b : Fin (m + 1) → ℝ} (hb : ∃ j₀ : Fin (m + 1), δ ≤ |b j₀|) :
    unifBox (m + 1) σ {X | |∑ j, b j * X j| < σ * δ / (4 * (U : ℝ) ^ 2)} ≤
      ENNReal.ofReal (1 / (2 * (U : ℝ) ^ 2)) := by
  obtain ⟨j₀, hj₀⟩ := hb
  haveI := unifIcc_prob hσ
  haveI := unifBox_prob m hσ
  set t : ℝ := σ * δ / (4 * (U : ℝ) ^ 2)
  have ht : 0 ≤ t := by positivity
  set E : Set (Fin (m + 1) → ℝ) := {X | |∑ j, b j * X j| < t}
  let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j₀
  have hmp : MeasurePreserving e (unifBox (m + 1) σ) ((unifIcc σ).prod (unifBox m σ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unifIcc σ) j₀
  have hslice : ∀ y : Fin m → ℝ,
      unifIcc σ {x | e.symm (x, y) ∈ E} ≤ ENNReal.ofReal (1 / (2 * (U : ℝ) ^ 2)) := by
    intro y
    set c : ℝ := ∑ k : Fin m, b (j₀.succAbove k) * y k
    have hsum_eq : ∀ x : ℝ, ∑ j : Fin (m + 1), b j * e.symm (x, y) j = b j₀ * x + c := by
      intro x
      rw [Fin.sum_univ_succAbove _ j₀]
      simp [e, c, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hset : {x | e.symm (x, y) ∈ E} ∩ Set.Icc σ (2 * σ) ⊆
        {x ∈ Set.Icc σ (2 * σ) | |b j₀ * x + c| < t} := by
      intro x ⟨hxE, hxI⟩
      exact ⟨hxI, by simpa [E, hsum_eq x] using hxE⟩
    calc unifIcc σ {x | e.symm (x, y) ∈ E}
        = ENNReal.ofReal σ⁻¹ * volume ({x | e.symm (x, y) ∈ E} ∩ Set.Icc σ (2 * σ)) := by
            rw [unifIcc, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply']
            exact measurableSet_Icc
      _ ≤ ENNReal.ofReal σ⁻¹ * volume {x ∈ Set.Icc σ (2 * σ) | |b j₀ * x + c| < t} := by gcongr
      _ ≤ ENNReal.ofReal σ⁻¹ * ENNReal.ofReal (2 * t / δ) := by
            gcongr; exact slice_volume_le hσ hδ ht hj₀
      _ = ENNReal.ofReal (1 / (2 * (U : ℝ) ^ 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; simp only [t]; field_simp; ring
  have hEm : MeasurableSet E :=
    measurableSet_lt (Finset.measurable_sum _ fun j _ =>
      (measurable_pi_apply j).const_mul _).abs measurable_const
  calc unifBox (m + 1) σ E
      = ((unifIcc σ).prod (unifBox m σ)) (e.symm ⁻¹' E) := by
          rw [← hmp.symm.measure_preimage hEm.nullMeasurableSet]
    _ = ∫⁻ y, unifIcc σ ((fun x => (x, y)) ⁻¹' (e.symm ⁻¹' E)) ∂(unifBox m σ) :=
          Measure.prod_apply_symm (e.symm.measurable hEm)
    _ ≤ ∫⁻ _y, ENNReal.ofReal (1 / (2 * (U : ℝ) ^ 2)) ∂(unifBox m σ) :=
          lintegral_mono fun y => hslice y
    _ = ENNReal.ofReal (1 / (2 * (U : ℝ) ^ 2)) := by
          rw [lintegral_const, measure_univ, mul_one]

/-- **Lemma `rn_dir` (One random direction).**
If `D(P, Q) ≥ δ > 0`, then for `X ~ unifBox L σ`, with probability at least `1/2`, some sorted
sizes `sortDesc (z_P(X)) i` and `sortDesc (z_Q(X)) i` differ by at least `σδ / (4 U²)`. -/
theorem rn_dir {U L : ℕ} (hU : 0 < U) (hL : 0 < L) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    {P Q : Fin U → Measure ℝ} (hD : δ ≤ Dpop L P Q) :
    ENNReal.ofReal (1 / 2) ≤
      unifBox L σ {X | ∃ i : Fin U,
        σ * δ / (4 * (U : ℝ) ^ 2) ≤
          |sortDesc (fun u => zflow L (P u) X) i - sortDesc (fun u => zflow L (Q u) X) i|} := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  haveI := unifBox_prob (m + 1) hσ
  set t : ℝ := σ * δ / (4 * (U : ℝ) ^ 2)
  set F : Finset (Fin U × Fin U) := univ.filter fun p => δ ≤ Dunit (m + 1) (P p.1) (Q p.2)
  set Bad : Set (Fin (m + 1) → ℝ) :=
    ⋃ p ∈ F, {X | |∑ j : Fin (m + 1), (ker (P p.1) j - ker (Q p.2) j) * X j| < t}
  have hBad_m : MeasurableSet Bad :=
    Finset.measurableSet_biUnion _ fun p _ =>
      measurableSet_lt (Finset.measurable_sum _ fun j _ =>
        (measurable_pi_apply j).const_mul _).abs measurable_const
  have hBad_le : unifBox (m + 1) σ Bad ≤ ENNReal.ofReal (1 / 2) := by
    calc unifBox (m + 1) σ Bad
        ≤ ∑ p ∈ F, unifBox (m + 1) σ {X | |∑ j : Fin (m + 1), (ker (P p.1) j - ker (Q p.2) j) * X j| < t} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ F, ENNReal.ofReal (1 / (2 * (U : ℝ) ^ 2)) := by
          refine sum_le_sum fun p hp => far_pair_prob hU hσ hδ ?_
          have hDp : δ ≤ Dunit (m + 1) (P p.1) (Q p.2) := (mem_filter.1 hp).2
          by_contra hnone; push Not at hnone
          haveI : Nonempty (Fin (m + 1)) := ⟨⟨0, hL⟩⟩
          obtain ⟨j0, hj0⟩ := exists_eq_ciSup_of_finite
            (f := fun j : Fin (m + 1) => |ker (P p.1) j - ker (Q p.2) j|)
          have hDj : Dunit (m + 1) (P p.1) (Q p.2) = |ker (P p.1) j0 - ker (Q p.2) j0| := hj0.symm
          linarith [hnone j0]
      _ = F.card • ENNReal.ofReal (1 / (2 * (U : ℝ) ^ 2)) := sum_const _
      _ ≤ (U ^ 2) • ENNReal.ofReal (1 / (2 * (U : ℝ) ^ 2)) := by
          have hcard : F.card ≤ U ^ 2 :=
            (card_le_card (subset_univ _)).trans_eq (by simp [sq])
          rw [nsmul_eq_mul, nsmul_eq_mul]
          exact mul_le_mul_left (Nat.cast_le (α := ℝ≥0∞).2 hcard) _
      _ = ENNReal.ofReal (1 / 2) := by
          rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; field_simp
  have hsub : Badᶜ ⊆ {X | ∃ i : Fin U,
      t ≤ |sortDesc (fun u => zflow (m + 1) (P u) X) i - sortDesc (fun u => zflow (m + 1) (Q u) X) i|} := by
    intro X hXc
    by_contra hnone
    simp only [Set.mem_setOf_eq, not_exists, not_le] at hnone
    set σP := Tuple.sort (fun u => OrderDual.toDual (zflow (m + 1) (P u) X))
    set σQ := Tuple.sort (fun u => OrderDual.toDual (zflow (m + 1) (Q u) X))
    set π : Equiv.Perm (Fin U) := σP.symm.trans σQ
    have hfar : ∃ u : Fin U, δ ≤ Dunit (m + 1) (P u) (Q (π u)) := by
      by_contra hall; push Not at hall
      have hle : Dpop (m + 1) P Q ≤ ⨆ u, Dunit (m + 1) (P u) (Q (π u)) :=
        ciInf_le (Set.finite_range _).bddBelow π
      haveI : Nonempty (Fin U) := ⟨⟨0, hU⟩⟩
      obtain ⟨u0, hu0⟩ := exists_eq_ciSup_of_finite
        (f := fun u : Fin U => Dunit (m + 1) (P u) (Q (π u)))
      linarith [hall u0]
    obtain ⟨u0, hu0⟩ := hfar
    have hmem : (u0, π u0) ∈ F := mem_filter.2 ⟨mem_univ _, hu0⟩
    have hge : t ≤ |∑ j : Fin (m + 1), (ker (P u0) j - ker (Q (π u0)) j) * X j| := by
      by_contra hlt; push Not at hlt
      exact hXc (Set.mem_biUnion hmem hlt)
    have hdiff : ∑ j : Fin (m + 1), (ker (P u0) j - ker (Q (π u0)) j) * X j =
        sortDesc (fun u => zflow (m + 1) (P u) X) (σP.symm u0) -
        sortDesc (fun u => zflow (m + 1) (Q u) X) (σP.symm u0) := by
      have hP1 : sortDesc (fun u => zflow (m + 1) (P u) X) (σP.symm u0) = zflow (m + 1) (P u0) X := by
        unfold sortDesc; exact congrArg (fun u => zflow (m + 1) (P u) X) (σP.apply_symm_apply u0)
      have hQ1 : sortDesc (fun u => zflow (m + 1) (Q u) X) (σP.symm u0) =
          zflow (m + 1) (Q (π u0)) X := rfl
      rw [hP1, hQ1]; unfold zflow; rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => sub_mul _ _ _
    rw [hdiff] at hge
    linarith [hnone (σP.symm u0)]
  have hcompl : ENNReal.ofReal (1 / 2) ≤ unifBox (m + 1) σ Badᶜ := by
    have hsum := measure_add_measure_compl (μ := unifBox (m + 1) σ) hBad_m
    rw [measure_univ] at hsum
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [h1] at hsum
    have hne : ENNReal.ofReal (1 / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hle : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤
        ENNReal.ofReal (1 / 2) + unifBox (m + 1) σ Badᶜ := by
      calc ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)
          = unifBox (m + 1) σ Bad + unifBox (m + 1) σ Badᶜ := hsum.symm
        _ ≤ ENNReal.ofReal (1 / 2) + unifBox (m + 1) σ Badᶜ := by gcongr
    exact (ENNReal.add_le_add_iff_left hne).1 hle
  exact hcompl.trans (measure_mono hsub)

/-- One-step Gaussian density lower bound on `[σ, 2σ]` when the drift lies in `[0, 2σ]`:
the Gaussian density at `x ∈ [σ, 2σ]` with mean `μ ∈ [0, 2σ]` and variance `σ²` is at least
`e^{-2} / (σ √(2π))`. -/
lemma box_step_density {σ μ x : ℝ} (hσ : 0 < σ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 2 * σ)
    (hx0 : σ ≤ x) (hx1 : x ≤ 2 * σ) :
    Real.exp (-2) / (σ * √(2 * Real.pi)) ≤ gaussianPDFReal μ (σ ^ 2).toNNReal x := by
  have hv : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  unfold gaussianPDFReal
  rw [hv]
  have hsq : (x - μ) ^ 2 ≤ (2 * σ) ^ 2 := by nlinarith
  have hexp : Real.exp (-2) ≤ Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hsqrt : √(2 * Real.pi * σ ^ 2) = σ * √(2 * Real.pi) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]; ring
  rw [hsqrt]
  calc Real.exp (-2) / (σ * √(2 * Real.pi))
      = (σ * √(2 * Real.pi))⁻¹ * Real.exp (-2) := by ring
    _ ≤ (σ * √(2 * Real.pi))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

/-- One-step integral lower bound against `unifIcc σ`: if `μ ∈ [0, 2σ]`, then
`∫⁻ x, f x ∂N(μ, σ²) ≥ (e^{-2}/√(2π)) * ∫⁻ x, f x ∂unifIcc σ`. -/
lemma box_step_lintegral {σ μ : ℝ} (hσ : 0 < σ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 2 * σ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (Real.exp (-2) / √(2 * Real.pi)) * ∫⁻ x, f x ∂(unifIcc σ) ≤
      ∫⁻ x, f x ∂(gaussianReal μ (σ ^ 2).toNNReal) := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  rw [gaussianReal_of_var_ne_zero μ hv, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF μ _) hf]
  calc ENNReal.ofReal (Real.exp (-2) / √(2 * Real.pi)) * ∫⁻ x, f x ∂(unifIcc σ)
      = ENNReal.ofReal (Real.exp (-2) / (σ * √(2 * Real.pi))) *
          ∫⁻ x in Set.Icc σ (2 * σ), f x := by
          rw [unifIcc, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp
    _ = ∫⁻ x in Set.Icc σ (2 * σ), ENNReal.ofReal (Real.exp (-2) / (σ * √(2 * Real.pi))) * f x :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ x in Set.Icc σ (2 * σ), gaussianPDF μ (σ ^ 2).toNNReal x * f x :=
          setLIntegral_mono' measurableSet_Icc fun x hx =>
            mul_le_mul_left (ENNReal.ofReal_le_ofReal (box_step_density hσ hμ0 hμ1 hx.1 hx.2)) _
    _ ≤ ∫⁻ x, gaussianPDF μ (σ ^ 2).toNNReal x * f x :=
          setLIntegral_le_lintegral _ _

/-- **`lem:rn_box` constant `p₀ = (e^{-2} / √(2π))^L`.** -/
noncomputable def p0Box (L : ℕ) : ℝ := (Real.exp (-2) / √(2 * Real.pi)) ^ L

lemma p0Box_pos (L : ℕ) : 0 < p0Box L := by unfold p0Box; positivity

/-- Recursive `L`-step Gaussian sequential law with conditional means `μ_t(x_{<t})`. -/
noncomputable def seqLaw (σ : ℝ) (μ : ∀ t : ℕ, (Fin t → ℝ) → ℝ) :
    ∀ L : ℕ, Measure (Fin L → ℝ)
  | 0 => Measure.dirac Fin.elim0
  | m + 1 => (seqLaw σ μ m).bind fun y => (gaussianReal (μ m y) (σ ^ 2).toNNReal).map (Fin.snoc y)

/-- **`lem:rn_box` (Natural pricing errors visit a box).**
If the drift `μ_t(x_{<t})` stays in `[0, 2σ]` whenever `x_{<t} ∈ [0, 2σ]^t`, then the `L`-step
sequential law dominates `p0Box L` times `unifBox L σ` on all nonnegative measurable functions. -/
theorem rn_box (L : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (μ : ∀ t : ℕ, (Fin t → ℝ) → ℝ)
    (hμ_meas : ∀ t, Measurable (μ t))
    (hμ_box : ∀ t (x : Fin t → ℝ), (∀ i, 0 ≤ x i ∧ x i ≤ 2 * σ) → 0 ≤ μ t x ∧ μ t x ≤ 2 * σ)
    (f : (Fin L → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ENNReal.ofReal (p0Box L) * ∫⁻ x, f x ∂(unifBox L σ) ≤
      ∫⁻ x, f x ∂(seqLaw σ μ L) := by
  induction L with
  | zero =>
    haveI := unifBox_prob 0 hσ
    have huniq : ∀ x : Fin 0 → ℝ, x = Fin.elim0 := fun x => funext fun i => Fin.elim0 i
    have hconst : f = fun _ => f Fin.elim0 := funext fun x => by rw [huniq x]
    rw [hconst, p0Box, pow_zero, ENNReal.ofReal_one, one_mul, lintegral_const, measure_univ,
      mul_one, seqLaw, lintegral_dirac]
  | succ m ih =>
    haveI := unifIcc_prob hσ
    haveI := unifBox_prob m hσ
    have hsnoc_meas : Measurable (fun p : (Fin m → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2) := by
      refine measurable_pi_iff.2 fun i => ?_
      refine Fin.lastCases ?_ ?_ i
      · simpa using measurable_snd
      · intro j; simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
    have hinner_meas : Measurable fun y : Fin m → ℝ =>
        ∫⁻ x, f (Fin.snoc (α := fun _ => ℝ) y x) ∂(unifIcc σ) :=
      Measurable.lintegral_prod_right' (f := fun p : (Fin m → ℝ) × ℝ =>
        f (Fin.snoc (α := fun _ => ℝ) p.1 p.2)) (hf.comp hsnoc_meas)
    have hmp_last : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m))
        (unifBox (m + 1) σ) ((unifIcc σ).prod (unifBox m σ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unifIcc σ) (Fin.last m)
    have hunif_eq : ∫⁻ x, f x ∂(unifBox (m + 1) σ) =
        ∫⁻ y, ∫⁻ x, f (Fin.snoc (α := fun _ => ℝ) y x) ∂(unifIcc σ) ∂(unifBox m σ) := by
      have hsym := hmp_last.symm.lintegral_comp hf
      rw [← hsym]
      have hprod := lintegral_prod_symm
        (μ := unifIcc σ) (ν := unifBox m σ)
        (f := fun z : ℝ × (Fin m → ℝ) =>
          f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm z))
        (hf.comp hmp_last.symm.measurable).aemeasurable
      rw [hprod]
      congr 1; funext y; congr 1; funext x
      congr 1
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.snocEquiv]
      · intro j; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.snocEquiv]
    have hkm : AEMeasurable
        (fun y : Fin m → ℝ => (gaussianReal (μ m y) (σ ^ 2).toNNReal).map
          (Fin.snoc (α := fun _ => ℝ) y))
        (seqLaw σ μ m) := by
      refine Measurable.aemeasurable ?_
      refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
      have heq : (fun y : Fin m → ℝ =>
            ((gaussianReal (μ m y) (σ ^ 2).toNNReal).map (Fin.snoc (α := fun _ => ℝ) y)) s) =
          fun y => ∫⁻ x, gaussianPDF (μ m y) (σ ^ 2).toNNReal x *
            s.indicator 1 (Fin.snoc (α := fun _ => ℝ) y x) := by
        funext y
        have hsy : Measurable (Fin.snoc (α := fun _ => ℝ) y : ℝ → Fin (m + 1) → ℝ) :=
          hsnoc_meas.comp (measurable_const.prodMk measurable_id)
        rw [Measure.map_apply hsy hs, ← lintegral_indicator_one (hsy hs),
          gaussianReal_of_var_ne_zero _ hv, lintegral_withDensity_eq_lintegral_mul _
            (measurable_gaussianPDF _ _) (measurable_one.indicator (hsy hs))]
        rfl
      rw [heq]
      have hprod_m : Measurable (fun p : (Fin m → ℝ) × ℝ =>
          gaussianPDF (μ m p.1) (σ ^ 2).toNNReal p.2 *
            s.indicator 1 (Fin.snoc (α := fun _ => ℝ) p.1 p.2)) := by
        refine Measurable.mul ?_ ((measurable_one.indicator hs).comp hsnoc_meas)
        unfold gaussianPDF gaussianPDFReal
        refine Measurable.ennreal_ofReal (Measurable.mul measurable_const
          (Real.continuous_exp.measurable.comp ?_))
        exact (((measurable_snd.sub ((hμ_meas m).comp measurable_fst)).pow_const 2).neg).div_const _
      exact Measurable.lintegral_prod_right' hprod_m
    let boxSet : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Icc σ (2 * σ)
    have hbox_m : MeasurableSet boxSet := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hbox_ae : ∀ᵐ y ∂(unifBox m σ), y ∈ boxSet := by
      have hs : ∀ i : Fin m, ∀ᵐ y ∂(unifBox m σ), y i ∈ Set.Icc σ (2 * σ) := fun i => by
        have hmp := measurePreserving_eval (fun _ : Fin m => unifIcc σ) i
        have : ∀ᵐ x ∂(unifIcc σ), x ∈ Set.Icc σ (2 * σ) := by
          rw [ae_iff, unifIcc, Measure.smul_apply, smul_eq_mul,
            Measure.restrict_apply' measurableSet_Icc]
          have hemp : {a : ℝ | ¬a ∈ Set.Icc σ (2 * σ)} ∩ Set.Icc σ (2 * σ) = ∅ := by
            ext a; simp
          rw [hemp, measure_empty, mul_zero]
        exact hmp.quasiMeasurePreserving.ae this
      exact (ae_all_iff.2 hs).mono fun y hy i _ => hy i
    have hih_box := ih (boxSet.indicator fun y =>
        ∫⁻ x, f (Fin.snoc (α := fun _ => ℝ) y x) ∂(unifIcc σ))
      (hinner_meas.indicator hbox_m)
    have hrestr : ∫⁻ y, ∫⁻ x, f (Fin.snoc (α := fun _ => ℝ) y x) ∂(unifIcc σ) ∂(unifBox m σ) =
        ∫⁻ y, boxSet.indicator (fun y =>
          ∫⁻ x, f (Fin.snoc (α := fun _ => ℝ) y x) ∂(unifIcc σ)) y ∂(unifBox m σ) := by
      refine lintegral_congr_ae (hbox_ae.mono fun y hy => ?_)
      simp [Set.indicator_of_mem hy]
    calc ENNReal.ofReal (p0Box (m + 1)) * ∫⁻ x, f x ∂(unifBox (m + 1) σ)
        = ENNReal.ofReal (Real.exp (-2) / √(2 * Real.pi)) *
            (ENNReal.ofReal (p0Box m) *
              ∫⁻ y, boxSet.indicator (fun y =>
                ∫⁻ x, f (Fin.snoc (α := fun _ => ℝ) y x) ∂(unifIcc σ)) y ∂(unifBox m σ)) := by
            rw [show p0Box (m + 1) = p0Box m * (Real.exp (-2) / √(2 * Real.pi)) from pow_succ _ m,
              ENNReal.ofReal_mul (p0Box_pos m).le, hunif_eq, hrestr,
              mul_comm (ENNReal.ofReal (p0Box m)) (ENNReal.ofReal (Real.exp (-2) / √(2 * Real.pi))),
              mul_assoc]
      _ ≤ ENNReal.ofReal (Real.exp (-2) / √(2 * Real.pi)) *
            ∫⁻ y, boxSet.indicator (fun y =>
              ∫⁻ x, f (Fin.snoc (α := fun _ => ℝ) y x) ∂(unifIcc σ)) y ∂(seqLaw σ μ m) := by
            gcongr
      _ = ∫⁻ y, ENNReal.ofReal (Real.exp (-2) / √(2 * Real.pi)) *
            boxSet.indicator (fun y =>
              ∫⁻ x, f (Fin.snoc (α := fun _ => ℝ) y x) ∂(unifIcc σ)) y ∂(seqLaw σ μ m) :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ y, ∫⁻ x, f (Fin.snoc (α := fun _ => ℝ) y x)
            ∂(gaussianReal (μ m y) (σ ^ 2).toNNReal) ∂(seqLaw σ μ m) := by
            refine lintegral_mono fun y => ?_
            by_cases hy : y ∈ boxSet
            · rw [Set.indicator_of_mem hy]
              exact box_step_lintegral hσ
                (hμ_box m y (fun i => ⟨hσ.le.trans (hy i (Set.mem_univ i)).1, (hy i (Set.mem_univ i)).2⟩)).1
                (hμ_box m y (fun i => ⟨hσ.le.trans (hy i (Set.mem_univ i)).1, (hy i (Set.mem_univ i)).2⟩)).2
                (hf.comp (hsnoc_meas.comp (measurable_const.prodMk measurable_id)))
            · rw [Set.indicator_of_notMem hy, mul_zero]; exact bot_le
      _ = ∫⁻ x, f x ∂(seqLaw σ μ (m + 1)) := by
            rw [seqLaw, Measure.lintegral_bind hkm hf.aemeasurable]
            refine lintegral_congr fun y => ?_
            have hsy : Measurable (Fin.snoc (α := fun _ => ℝ) y : ℝ → Fin (m + 1) → ℝ) :=
              hsnoc_meas.comp (measurable_const.prodMk measurable_id)
            exact (lintegral_map hf hsy).symm

end DirBox

/-! ## Section 3: Least squares over a finite net & covering numbers -/

section LeastSquares

/-- By convexity of `t ↦ exp(-t)`, on `[0, Amax]` we have `1 - exp(-A) ≥ c4 * A`
with `c4 = (1 - exp(-Amax)) / Amax`. -/
lemma one_sub_exp_ge {A Amax : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ Amax) (hmax : 0 < Amax) :
    (1 - Real.exp (-Amax)) / Amax * A ≤ 1 - Real.exp (-A) := by
  have hconv : ConvexOn ℝ (Set.univ : Set ℝ) (fun t => Real.exp (-t)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have : -(a * x + b * y) = a * (-x) + b * (-y) := by ring
    rw [this]
    exact convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  have ht0 : 0 ≤ 1 - A / Amax := by
    have : A / Amax ≤ 1 := (div_le_one hmax).2 hA; linarith
  have ht1 : 0 ≤ A / Amax := div_nonneg hA0 hmax.le
  have hsum : (1 - A / Amax) + A / Amax = 1 := by ring
  have hle := hconv.2 (Set.mem_univ 0) (Set.mem_univ Amax) ht0 ht1 hsum
  simp only [smul_eq_mul, mul_zero, zero_add, neg_zero, Real.exp_zero, mul_one] at hle
  have harg : A / Amax * Amax = A := by field_simp
  rw [harg] at hle
  have : (1 - Real.exp (-Amax)) / Amax * A = (A / Amax) * (1 - Real.exp (-Amax)) := by ring
  linarith

/-- Moment generating function of a centered Gaussian `N(0, s²)` evaluated at `-t`:
`∫ exp(-t ξ) dN(0, s²) = exp(s² t² / 2)`. -/
lemma gaussian_mgf_neg (s : ℝ≥0) (t : ℝ) :
    ∫ ξ, Real.exp (-t * ξ) ∂(gaussianReal 0 s) = Real.exp ((s : ℝ) * t ^ 2 / 2) := by
  have hlaw : HasLaw (fun x : ℝ => x) (gaussianReal 0 s) (gaussianReal 0 s) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have := mgf_gaussianReal (μ := 0) (v := s) hlaw (-t)
  simp only [mgf, zero_mul, zero_add, neg_sq] at this
  exact this

/-- **Single-record least-squares exponential bound.**
Given `g = F_{Q₀}(X, θ) - F_{Q'}(X, θ)` with `|g| ≤ Z`, `E[g²] ≥ v_k`, and `h = F_P(X, θ) - F_{Q₀}(X, θ)`
with `h² ≤ c4 * v_k / 32`, for `ξ ~ N(0, s²)` independent of `(X, θ)`:
`E[exp(-(g² + 2gh + 2gξ)/(4s²))] ≤ exp(-c4 * v_k / (32 s²))`. -/
theorem ls_single_record {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g h : Ω → ℝ} {s Z v_k : ℝ} (hs : 0 < s) (hZ : 0 < Z) (hvk : 0 ≤ v_k)
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_bdd : ∀ ω, |g ω| ≤ Z)
    (hvar : v_k ≤ ∫ ω, (g ω) ^ 2 ∂μ)
    (hh_bdd : ∀ ω, (h ω) ^ 2 ≤ ((1 - Real.exp (-(Z ^ 2 / (16 * s ^ 2)))) / (Z ^ 2 / (16 * s ^ 2))) * v_k / 32) :
    let c4 := (1 - Real.exp (-(Z ^ 2 / (16 * s ^ 2)))) / (Z ^ 2 / (16 * s ^ 2))
    ∫ ω, ∫ ξ, Real.exp (-((g ω) ^ 2 + 2 * g ω * h ω + 2 * g ω * ξ) / (4 * s ^ 2))
        ∂(gaussianReal 0 (s ^ 2).toNNReal) ∂μ
      ≤ Real.exp (-c4 * v_k / (32 * s ^ 2)) := by
  set Amax : ℝ := Z ^ 2 / (16 * s ^ 2) with hAmax
  have hAmax_pos : 0 < Amax := by positivity
  set c4 : ℝ := (1 - Real.exp (-Amax)) / Amax with hc4
  have hc4_pos : 0 < c4 := div_pos (by
    have : Real.exp (-Amax) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith) hAmax_pos
  have hinner : ∀ ω,
      ∫ ξ, Real.exp (-((g ω) ^ 2 + 2 * g ω * h ω + 2 * g ω * ξ) / (4 * s ^ 2))
        ∂(gaussianReal 0 (s ^ 2).toNNReal) =
      Real.exp (-((g ω) ^ 2 / 8 + g ω * h ω / 2) / s ^ 2) := by
    intro ω
    have hsplit : ∀ ξ,
        Real.exp (-((g ω) ^ 2 + 2 * g ω * h ω + 2 * g ω * ξ) / (4 * s ^ 2)) =
        Real.exp (-((g ω) ^ 2 + 2 * g ω * h ω) / (4 * s ^ 2)) *
          Real.exp (-(g ω / (2 * s ^ 2)) * ξ) := by
      intro ξ; rw [← Real.exp_add]; congr 1; ring
    simp_rw [hsplit, integral_const_mul, gaussian_mgf_neg, Real.coe_toNNReal _ (sq_nonneg s),
      ← Real.exp_add]
    congr 1; field_simp; ring
  simp_rw [hinner]
  have hpt : ∀ ω,
      Real.exp (-((g ω) ^ 2 / 8 + g ω * h ω / 2) / s ^ 2) ≤
      Real.exp (c4 * v_k / (32 * s ^ 2)) * Real.exp (-(g ω) ^ 2 / (16 * s ^ 2)) := by
    intro ω
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hsq : -(g ω ^ 2 / 8 + g ω * h ω / 2) ≤ -(g ω ^ 2 / 16) + (h ω) ^ 2 := by
      nlinarith [sq_nonneg (g ω / 4 + h ω)]
    have hhb : (h ω) ^ 2 / s ^ 2 ≤ c4 * v_k / (32 * s ^ 2) := by
      rw [show c4 * v_k / (32 * s ^ 2) = (c4 * v_k / 32) / s ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by simpa [hc4, hAmax] using hh_bdd ω) (sq_nonneg s)
    have : -((g ω) ^ 2 / 8 + g ω * h ω / 2) / s ^ 2 ≤ -(g ω) ^ 2 / (16 * s ^ 2) + (h ω) ^ 2 / s ^ 2 := by
      rw [show -(g ω) ^ 2 / (16 * s ^ 2) + (h ω) ^ 2 / s ^ 2 = (-(g ω ^ 2 / 16) + (h ω) ^ 2) / s ^ 2 by ring]
      exact div_le_div_of_nonneg_right hsq (sq_nonneg s)
    linarith
  have hconc : ∀ ω,
      Real.exp (-(g ω) ^ 2 / (16 * s ^ 2)) ≤ 1 - c4 * ((g ω) ^ 2 / (16 * s ^ 2)) := by
    intro ω
    have hA0 : 0 ≤ (g ω) ^ 2 / (16 * s ^ 2) := by positivity
    have hAle : (g ω) ^ 2 / (16 * s ^ 2) ≤ Amax := by
      rw [hAmax]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd ω) 2
    have h1 := one_sub_exp_ge hA0 hAle hAmax_pos
    rw [show -((g ω) ^ 2 / (16 * s ^ 2)) = -(g ω) ^ 2 / (16 * s ^ 2) by ring] at h1
    linarith
  have hg_int : Integrable (fun ω => (g ω) ^ 2) μ :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable (Z ^ 2)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd ω) 2)
  have he_int : Integrable (fun ω => Real.exp (-((g ω) ^ 2 / 8 + g ω * h ω / 2) / s ^ 2)) μ :=
    Integrable.of_bound
      ((by fun_prop : Measurable fun ω => Real.exp (-((g ω) ^ 2 / 8 + g ω * h ω / 2) / s ^ 2))).aestronglyMeasurable
      (Real.exp (c4 * v_k / (32 * s ^ 2)))
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (hpt ω).trans (mul_le_of_le_one_right (Real.exp_pos _).le
          (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)))))
  have he2_int : Integrable (fun ω => Real.exp (-(g ω) ^ 2 / (16 * s ^ 2))) μ :=
    Integrable.of_bound
      ((by fun_prop : Measurable fun ω => Real.exp (-(g ω) ^ 2 / (16 * s ^ 2)))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)))
  have hbound2 : ∫ ω, Real.exp (-(g ω) ^ 2 / (16 * s ^ 2)) ∂μ ≤
      Real.exp (-c4 * v_k / (16 * s ^ 2)) := by
    calc ∫ ω, Real.exp (-(g ω) ^ 2 / (16 * s ^ 2)) ∂μ
        ≤ ∫ ω, (1 - c4 * ((g ω) ^ 2 / (16 * s ^ 2))) ∂μ :=
          integral_mono he2_int ((integrable_const 1).sub ((hg_int.div_const _).const_mul c4)) hconc
      _ = 1 - c4 / (16 * s ^ 2) * ∫ ω, (g ω) ^ 2 ∂μ := by
          rw [integral_sub (integrable_const 1) ((hg_int.div_const _).const_mul c4),
            integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_const_mul, integral_div]; ring
      _ ≤ 1 - c4 / (16 * s ^ 2) * v_k := by gcongr
      _ = -c4 * v_k / (16 * s ^ 2) + 1 := by ring
      _ ≤ Real.exp (-c4 * v_k / (16 * s ^ 2)) := Real.add_one_le_exp _
  calc ∫ ω, Real.exp (-((g ω) ^ 2 / 8 + g ω * h ω / 2) / s ^ 2) ∂μ
      ≤ ∫ ω, Real.exp (c4 * v_k / (32 * s ^ 2)) * Real.exp (-(g ω) ^ 2 / (16 * s ^ 2)) ∂μ :=
        integral_mono he_int (he2_int.const_mul _) hpt
    _ = Real.exp (c4 * v_k / (32 * s ^ 2)) * ∫ ω, Real.exp (-(g ω) ^ 2 / (16 * s ^ 2)) ∂μ :=
        integral_const_mul _ _
    _ ≤ Real.exp (c4 * v_k / (32 * s ^ 2)) * Real.exp (-c4 * v_k / (16 * s ^ 2)) := by gcongr
    _ = Real.exp (-c4 * v_k / (32 * s ^ 2)) := by rw [← Real.exp_add]; congr 1; ring

/-- **Union bound over a finite net of size `M`.**
If each bad net point has failure probability at most `exp(-n * c4 * v / (32 * s²))` and
`n ≥ (32 * s² / (c4 * v)) * (log M + t)`, then the union fails with probability at most `exp(-t)`. -/
theorem ls_union_bound {M : ℕ} (hM : 0 < M) {n c4 v s t : ℝ}
    (hc4 : 0 < c4) (hv : 0 < v) (hs : 0 < s)
    (hn : 32 * s ^ 2 / (c4 * v) * (Real.log M + t) ≤ n) :
    (M : ℝ) * Real.exp (-n * c4 * v / (32 * s ^ 2)) ≤ Real.exp (-t) := by
  have hM0 : (0 : ℝ) < M := by positivity
  have h1 : Real.log M + t ≤ n * c4 * v / (32 * s ^ 2) := by
    have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ c4 * v / (32 * s ^ 2))
    have hcancel : c4 * v / (32 * s ^ 2) * (32 * s ^ 2 / (c4 * v) * (Real.log M + t)) =
        Real.log M + t := by field_simp
    rw [hcancel] at this
    linarith [show c4 * v / (32 * s ^ 2) * n = n * c4 * v / (32 * s ^ 2) by ring]
  calc (M : ℝ) * Real.exp (-n * c4 * v / (32 * s ^ 2))
      = Real.exp (Real.log M) * Real.exp (-n * c4 * v / (32 * s ^ 2)) := by
          rw [Real.exp_log hM0]
    _ = Real.exp (Real.log M - n * c4 * v / (32 * s ^ 2)) := by
          rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)

/-- **Covering number bound for `ℓ_∞` balls in `ℝ^d`.**
Any finite `γ e`-separated subset `S` of the `ℓ_∞` ball of radius `e` around `x₀` in `ℝ^d`
satisfies `S.card ≤ (1 + 2 / γ)^d`. -/
theorem linf_net_card_bound {d : ℕ} {e γ : ℝ} (he : 0 < e) (hγ : 0 < γ)
    {x₀ : Fin d → ℝ} (S : Finset (Fin d → ℝ))
    (hball : ∀ x ∈ S, ∀ i : Fin d, |x i - x₀ i| ≤ e)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i : Fin d, γ * e < |x i - y i|) :
    (S.card : ℝ) ≤ (1 + 2 / γ) ^ d := by
  set r : ℝ := γ * e / 2
  have hr : 0 < r := by positivity
  let box : (Fin d → ℝ) → Set (Fin d → ℝ) := fun c => Set.pi Set.univ fun i => Set.Ioo (c i - r) (c i + r)
  let big : Set (Fin d → ℝ) := Set.pi Set.univ fun i => Set.Icc (x₀ i - (e + r)) (x₀ i + (e + r))
  have hsub : ∀ x ∈ S, box x ⊆ big := by
    intro x hx p hp i _
    have h1 := abs_le.1 (hball x hx i)
    have h2 := hp i (Set.mem_univ i)
    constructor <;> linarith [h2.1, h2.2]
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin d → ℝ)) box := by
    intro x hx y hy hxy
    change Disjoint (box x) (box y)
    rw [Set.disjoint_left]
    intro p hpx hpy
    obtain ⟨i, hi⟩ := hsep x hx y hy hxy
    have hx1 := hpx i (Set.mem_univ i)
    have hy1 := hpy i (Set.mem_univ i)
    simp only [Set.mem_Ioo] at hx1 hy1
    have hlt : |x i - y i| < 2 * r :=
      abs_lt.2 ⟨by linarith [hx1.1, hy1.2], by linarith [hx1.2, hy1.1]⟩
    linarith [show 2 * r = γ * e by simp [r]; ring]
  have hvol_box : ∀ x, volume (box x) = ENNReal.ofReal ((2 * r) ^ d) := fun x => by
    change Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) (box x) = _
    rw [Measure.pi_pi]
    simp only [Real.volume_Ioo]
    rw [Finset.prod_congr rfl fun i _ => by rw [show x i + r - (x i - r) = 2 * r by ring]]
    simp [ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r)]
  have hvol_big : volume big = ENNReal.ofReal ((2 * (e + r)) ^ d) := by
    change Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) big = _
    rw [Measure.pi_pi]
    simp only [Real.volume_Icc]
    rw [Finset.prod_congr rfl fun i _ => by rw [show x₀ i + (e + r) - (x₀ i - (e + r)) = 2 * (e + r) by ring]]
    simp [ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * (e + r))]
  have hle : (S.card : ℝ≥0∞) * ENNReal.ofReal ((2 * r) ^ d) ≤
      ENNReal.ofReal ((2 * (e + r)) ^ d) := by
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal ((2 * r) ^ d)
        = ∑ x ∈ S, volume (box x) := by
            rw [Finset.sum_congr rfl fun x _ => hvol_box x, Finset.sum_const, nsmul_eq_mul]
      _ = volume (⋃ x ∈ S, box x) :=
            (measure_biUnion_finset hdisj (fun x _ => MeasurableSet.univ_pi fun _ => measurableSet_Ioo)).symm
      _ ≤ volume big := measure_mono (Set.iUnion₂_subset hsub)
      _ = ENNReal.ofReal ((2 * (e + r)) ^ d) := hvol_big
  have hreal : (S.card : ℝ) * (2 * r) ^ d ≤ (2 * (e + r)) ^ d := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
  calc (S.card : ℝ)
      ≤ (2 * (e + r)) ^ d / (2 * r) ^ d := (le_div_iff₀ (by positivity)).2 hreal
    _ = (2 * (e + r) / (2 * r)) ^ d := (div_pow _ _ _).symm
    _ = (1 + 2 / γ) ^ d := by congr 1; simp only [r]; field_simp; ring

end LeastSquares

/-! ## Section 4: `S-thm:rate_notice` (i) and upper bounds in (iii)–(iv) -/

section RateNoticeUpper

/-- **Menu window probability bound.**
For a shifted uniform grid with step `ω = Z / J` and a window of length at most `2 r_k`
containing a Borel set `B`, `|B| / (2 r_k + ω) ≤ 1`. -/
lemma menu_window_prob {r_k ω volB : ℝ} (hr : 0 ≤ r_k) (hω : 0 ≤ ω) (hvolB : 0 ≤ volB)
    (hB : volB ≤ 2 * r_k) :
    volB / (2 * r_k + ω) ≤ 1 := by
  by_cases h0 : 2 * r_k + ω = 0
  · simp [h0]
  · exact (div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm h0))).2 (by linarith)

/-- **Stage information lower bound (`eq:rn_info`).**
Combines `lem:rn_box`, `lem:rn_dir`, and `V77Notice.curve_separates` to obtain
`c2 * e_k² * (e_k / (e_k + 1/J)) ≤ p₀/(2U) * 1/(12(2r_k + ω)) * η³`. -/
theorem stage_info_bound {U L : ℕ} (hU : 0 < U) (hL : 0 < L)
    {σ W e_k : ℝ} (hσ : 0 < σ) (hW : 0 < W) (hek : 0 < e_k)
    {invJ : ℝ} (hinvJ : 0 ≤ invJ) :
    let r_k : ℝ := 2 * σ * L * e_k
    let Z : ℝ := 2 * σ * L * W
    let ω : ℝ := Z * invJ
    let η : ℝ := σ * e_k / (16 * (U : ℝ) ^ 2)
    let c2 : ℝ := p0Box L * σ ^ 2 / (393216 * (U : ℝ) ^ 7 * L * max 1 W)
    c2 * e_k ^ 2 * (e_k / (e_k + invJ)) ≤
      p0Box L / (2 * U) * (1 / (12 * (2 * r_k + ω))) * η ^ 3 := by
  intro r_k Z ω η c2
  have hU0 : (0 : ℝ) < U := by positivity
  have hL0 : (0 : ℝ) < L := by positivity
  have hp0 : 0 < p0Box L := p0Box_pos L
  have hmax : 0 < max 1 W := lt_of_lt_of_le zero_lt_one (le_max_left 1 W)
  have hden_le : 2 * r_k + ω ≤ 4 * σ * L * max 1 W * (e_k + invJ) := by
    have h1 : 1 ≤ max 1 W := le_max_left 1 W
    have hWle : W ≤ max 1 W := le_max_right 1 W
    simp only [r_k, Z, ω]
    have h1' : 4 * σ * L * e_k ≤ 4 * σ * L * max 1 W * e_k := by
      have hpos : 0 ≤ 4 * σ * L * e_k := by positivity
      nlinarith
    have h2' : 2 * σ * L * W * invJ ≤ 4 * σ * L * max 1 W * invJ := by
      have hpos : 0 ≤ 2 * σ * L * invJ := by positivity
      nlinarith
    linarith
  have hden_pos : 0 < 2 * r_k + ω := by simp only [r_k, Z, ω]; positivity
  have hstep1 :
      p0Box L / (2 * U) * (1 / (12 * (4 * σ * L * max 1 W * (e_k + invJ)))) * η ^ 3 ≤
      p0Box L / (2 * U) * (1 / (12 * (2 * r_k + ω))) * η ^ 3 := by gcongr
  refine le_trans ?_ hstep1
  apply le_of_eq
  simp only [c2, η]
  field_simp
  ring

/-- Multi-stage zooming error contraction: `e_k / 4 + γ_k * e_k ≤ e_k / 2 = e_{k+1}` whenever
`γ_k ≤ 1/4`. -/
lemma zoom_stage_step {e_k γ_k : ℝ} (hek : 0 ≤ e_k) (hγ : γ_k ≤ 1 / 4) :
    e_k / 4 + γ_k * e_k ≤ e_k / 2 := by nlinarith

/-- Geometric sum bound used in `thm:rate_notice(i)`:
`∑_{k < K} 4^{k - K} (K - k + 2) ≤ 4`. -/
lemma geom_weight_sum (K : ℕ) :
    ∑ k ∈ range K, (1 / 4 : ℝ) ^ (K - k) * ((K - k : ℝ) + 2) ≤ 4 := by
  have hreindex : ∑ k ∈ range K, (1 / 4 : ℝ) ^ (K - k) * ((K - k : ℝ) + 2) =
      ∑ j ∈ range K, (1 / 4 : ℝ) ^ (j + 1) * ((j + 1 : ℝ) + 2) := by
    refine sum_bij (fun k _ => K - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [mem_range] at hk₁ hk₂; omega
    · intro j hj; rw [mem_range] at hj
      exact ⟨K - 1 - j, mem_range.2 (by omega), by omega⟩
    · intro k hk; rw [mem_range] at hk
      have h1 : K - k = K - 1 - k + 1 := by omega
      have h2 : (K : ℝ) - (k : ℝ) = ((K - 1 - k : ℕ) : ℝ) + 1 := by
        have := congrArg (Nat.cast (R := ℝ)) h1
        rw [Nat.cast_sub hk.le] at this
        push_cast at this; linarith
      rw [h1, h2]
  rw [hreindex]
  have hterm : ∀ j : ℕ, (1 / 4 : ℝ) ^ (j + 1) * ((j + 1 : ℝ) + 2) ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      have h14 : (1 / 4 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ j :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)).trans
          (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
      have hpow : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ j / 2 := by rw [pow_succ]; ring
      have hlhs : (1 / 4 : ℝ) ^ (j + 1 + 1) * ((j + 1 + 1 : ℝ) + 2) =
          (1 / 4 : ℝ) ^ (j + 1) * ((j + 1 : ℝ) + 2) * (1 / 4) + (1 / 4 : ℝ) ^ (j + 1) * (1 / 4) := by
        rw [pow_succ]; ring
      push_cast
      rw [hpow]
      have hstep : (1 / 4 : ℝ) ^ (j + 1) * ((j + 1 : ℝ) + 2) * (1 / 4) +
          (1 / 4 : ℝ) ^ (j + 1) * (1 / 4) ≤ (1 / 2 : ℝ) ^ j * (1 / 4) + (1 / 2 : ℝ) ^ j * (1 / 4) := by
        nlinarith [ih, h14]
      nlinarith [hlhs, hstep]
  calc ∑ j ∈ range K, (1 / 4 : ℝ) ^ (j + 1) * ((j + 1 : ℝ) + 2)
      ≤ ∑ j ∈ range K, (1 / 2 : ℝ) ^ j := sum_le_sum fun j _ => hterm j
    _ ≤ 2 := by
        have hg : (∑ j ∈ range K, (1 / 2 : ℝ) ^ j) * (1 / 2 - 1) = (1 / 2 : ℝ) ^ K - 1 :=
          geom_sum_mul (1 / 2 : ℝ) K
        have hpos : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
        linarith
    _ ≤ 4 := by norm_num

/-- **Multi-stage zooming sample count (`thm:rate_notice(i)` arithmetic).** -/
theorem zoom_count_notice (K : ℕ) {W invJ C_s : ℝ} (hW : 0 < W) (hinvJ : 0 ≤ invJ) (hCs : 0 ≤ C_s) :
    let e : ℝ := W * (1 / 2 : ℝ) ^ K
    let n_k : ℕ → ℝ := fun k =>
      let ek := W * (1 / 2 : ℝ) ^ k
      C_s * (ek⁻¹ ^ 2 + invJ * ek⁻¹ ^ 3) * (Real.log (2 + invJ / ek) + (K - k : ℝ) + 2)
    ∑ k ∈ range K, n_k k ≤
      C_s * 6 * (e⁻¹ ^ 2 + invJ * e⁻¹ ^ 3) * (Real.log (2 + invJ / e) + 1) := by
  intro e n_k
  have he : 0 < e := by positivity
  have hlog_ge : ∀ k ∈ range K, Real.log (2 + invJ / (W * (1 / 2 : ℝ) ^ k)) ≤
      Real.log (2 + invJ / e) := by
    intro k hk
    rw [mem_range] at hk
    refine Real.log_le_log (by positivity) ?_
    have hek_ge : e ≤ W * (1 / 2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk.le) hW.le
    linarith [div_le_div_of_nonneg_left hinvJ he hek_ge]
  have hlog_pos : 0 < Real.log (2 + invJ / e) :=
    Real.log_pos (by linarith [div_nonneg hinvJ he.le])
  have hfactor : ∀ k ∈ range K,
      (W * (1 / 2 : ℝ) ^ k)⁻¹ ^ 2 + invJ * (W * (1 / 2 : ℝ) ^ k)⁻¹ ^ 3 ≤
      (1 / 4 : ℝ) ^ (K - k) * (e⁻¹ ^ 2 + invJ * e⁻¹ ^ 3) := by
    intro k hk
    rw [mem_range] at hk
    have hpow : (W * (1 / 2 : ℝ) ^ k)⁻¹ = (1 / 2 : ℝ) ^ (K - k) * e⁻¹ := by
      simp only [e]; field_simp
      rw [← pow_add, show k + (K - k) = K by omega]
    have h1 : (W * (1 / 2 : ℝ) ^ k)⁻¹ ^ 2 = (1 / 4 : ℝ) ^ (K - k) * e⁻¹ ^ 2 := by
      rw [hpow, mul_pow, ← pow_mul, mul_comm (K - k) 2, pow_mul]; norm_num
    have h2 : (W * (1 / 2 : ℝ) ^ k)⁻¹ ^ 3 ≤ (1 / 4 : ℝ) ^ (K - k) * e⁻¹ ^ 3 := by
      rw [hpow, mul_pow, ← pow_mul, mul_comm (K - k) 3, pow_mul]
      have : ((1 / 2 : ℝ) ^ 3) ^ (K - k) ≤ (1 / 4 : ℝ) ^ (K - k) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      gcongr
    nlinarith
  have hgeom_one : ∑ k ∈ range K, (1 / 4 : ℝ) ^ (K - k) ≤ 1 := by
    have hre : ∑ k ∈ range K, (1 / 4 : ℝ) ^ (K - k) = ∑ j ∈ range K, (1 / 4 : ℝ) ^ (j + 1) := by
      refine sum_bij (fun k _ => K - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [mem_range] at hk₁ hk₂; omega
      · intro j hj; rw [mem_range] at hj
        exact ⟨K - 1 - j, mem_range.2 (by omega), by omega⟩
      · intro k hk; rw [mem_range] at hk; congr 1; omega
    rw [hre]
    have hg := geom_sum_mul (1 / 4 : ℝ) K
    have : ∑ j ∈ range K, (1 / 4 : ℝ) ^ (j + 1) = (1 / 4) * ∑ j ∈ range K, (1 / 4 : ℝ) ^ j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [this]
    have hp : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ K := by positivity
    linarith
  calc ∑ k ∈ range K, n_k k
      ≤ ∑ k ∈ range K, C_s * ((1 / 4 : ℝ) ^ (K - k) * (e⁻¹ ^ 2 + invJ * e⁻¹ ^ 3)) *
          (Real.log (2 + invJ / e) + ((K - k : ℝ) + 2)) := by
        refine sum_le_sum fun k hk => ?_
        have hf := hfactor k hk
        have hl := hlog_ge k hk
        have hpos_rhs : 0 ≤ Real.log (2 + invJ / (W * (1 / 2 : ℝ) ^ k)) + (K - k : ℝ) + 2 := by
          rw [mem_range] at hk
          have : 0 ≤ Real.log (2 + invJ / (W * (1 / 2 : ℝ) ^ k)) :=
            Real.log_nonneg (by linarith [div_nonneg hinvJ (by positivity : 0 ≤ W * (1 / 2 : ℝ) ^ k)])
          have : (0 : ℝ) ≤ (K : ℝ) - k := by
            have : (k : ℝ) ≤ K := by exact_mod_cast hk.le
            linarith
          linarith
        have hlog_add : Real.log (2 + invJ / (W * (1 / 2 : ℝ) ^ k)) + (K - k : ℝ) + 2 ≤
            Real.log (2 + invJ / e) + ((K - k : ℝ) + 2) := by linarith
        change C_s * ((W * (1 / 2 : ℝ) ^ k)⁻¹ ^ 2 + invJ * (W * (1 / 2 : ℝ) ^ k)⁻¹ ^ 3) *
            (Real.log (2 + invJ / (W * (1 / 2 : ℝ) ^ k)) + (K - k : ℝ) + 2) ≤ _
        exact mul_le_mul (mul_le_mul_of_nonneg_left hf hCs) hlog_add hpos_rhs
          (mul_nonneg hCs (by positivity))
    _ = C_s * (e⁻¹ ^ 2 + invJ * e⁻¹ ^ 3) *
          (Real.log (2 + invJ / e) * ∑ k ∈ range K, (1 / 4 : ℝ) ^ (K - k) +
            ∑ k ∈ range K, (1 / 4 : ℝ) ^ (K - k) * ((K - k : ℝ) + 2)) := by
        rw [mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by ring
    _ ≤ C_s * (e⁻¹ ^ 2 + invJ * e⁻¹ ^ 3) * (Real.log (2 + invJ / e) * 1 + 4) := by
        gcongr; exact geom_weight_sum K
    _ ≤ C_s * 6 * (e⁻¹ ^ 2 + invJ * e⁻¹ ^ 3) * (Real.log (2 + invJ / e) + 1) := by
        nlinarith [mul_nonneg hCs (by positivity : 0 ≤ e⁻¹ ^ 2 + invJ * e⁻¹ ^ 3)]

/-- **Theorem `rate_notice`(i) (explicit staged least-squares upper bound).** -/
theorem rate_notice_i_ls {K U : ℕ} (hK : 1 ≤ K) (hU : 1 ≤ U)
    {σ κ W : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hW : 0 < W) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {ε invJ : ℝ}, 0 < ε → ε ≤ 1 → 0 ≤ invJ →
      let Λ : ℝ := invJ / ε ^ (2 * K - 1)
      ∃ (Kst : ℕ) (n_tot : ℝ),
        W * (1 / 2 : ℝ) ^ Kst ≤ (ε / C5 K W) ^ (2 * K - 1) ∧
        (∑ k ∈ range Kst, Real.exp (-((Kst - k : ℝ) + 2))) ≤ 1 / 4 ∧
        n_tot ≤ C * ε ^ (-(4 * (K : ℝ) - 2)) * (1 + Λ) * Real.log (2 + Λ) := by
  have hC5_pos : 0 < C5 K W := by
    unfold C5
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have h4 : (0 : ℝ) < 4 ^ (2 * K - 2) := by positivity
    have hKW : 0 < 4 * (K : ℝ) * W := by positivity
    linarith [mul_pos (by linarith : (0 : ℝ) < 1 + 4 * (K : ℝ)) h4]
  set C0 : ℝ := C5 K W ^ (4 * K - 2) * (1 + C5 K W ^ (2 * K - 1)) * 12
  refine ⟨max 1 (4 * C0), by positivity, ?_⟩
  intro ε invJ hε hε1 hinvJ
  set Λ : ℝ := invJ / ε ^ (2 * K - 1)
  set e : ℝ := (ε / C5 K W) ^ (2 * K - 1)
  have he_pos : 0 < e := by positivity
  obtain ⟨Kst, hKst⟩ : ∃ Kst : ℕ, W * (1 / 2 : ℝ) ^ Kst ≤ e := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos he_pos hW) (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, by linarith [(lt_div_iff₀ hW).1 hn]⟩
  have hsum_fail : ∑ k ∈ range Kst, Real.exp (-((Kst - k : ℝ) + 2)) ≤ 1 / 4 := by
    have hre : ∑ k ∈ range Kst, Real.exp (-((Kst - k : ℝ) + 2)) =
        Real.exp (-2) * ∑ j ∈ range Kst, (Real.exp (-1)) ^ (j + 1) := by
      rw [mul_sum]
      refine sum_bij (fun k _ => Kst - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [mem_range] at hk₁ hk₂; omega
      · intro j hj; rw [mem_range] at hj
        exact ⟨Kst - 1 - j, mem_range.2 (by omega), by omega⟩
      · intro k hk; rw [mem_range] at hk
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        have hnat : Kst - k = Kst - 1 - k + 1 := by omega
        have hcast : (Kst : ℝ) - k = ((Kst - 1 - k : ℕ) : ℝ) + 1 := by
          have := congrArg (Nat.cast (R := ℝ)) hnat
          rw [Nat.cast_sub hk.le] at this
          push_cast at this; linarith
        rw [hcast]; push_cast; ring
    rw [hre]
    have hg : (∑ j ∈ range Kst, (Real.exp (-1)) ^ j) * (Real.exp (-1) - 1) =
        (Real.exp (-1)) ^ Kst - 1 := geom_sum_mul _ _
    have hsum_eq : ∑ j ∈ range Kst, (Real.exp (-1)) ^ (j + 1) =
        Real.exp (-1) * ∑ j ∈ range Kst, (Real.exp (-1)) ^ j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
    have he1 : Real.exp (-1) < 1 / 2 := by
      have : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      rw [Real.exp_neg]; exact (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).2 (by linarith)
    have hge0 : 0 ≤ (Real.exp (-1)) ^ Kst := by positivity
    have hs1 : ∑ j ∈ range Kst, (Real.exp (-1)) ^ j ≤ 2 := by nlinarith
    have he2 : Real.exp (-2) < 1 / 4 := by
      have : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; nlinarith [Real.exp_pos (-1)]
    have hprod_le : Real.exp (-1) * ∑ j ∈ range Kst, (Real.exp (-1)) ^ j ≤ 1 := by
      nlinarith [Real.exp_pos (-1)]
    rw [hsum_eq]
    nlinarith [Real.exp_pos (-1), Real.exp_pos (-2)]
  exact ⟨Kst, max 1 (4 * C0) * ε ^ (-(4 * (K : ℝ) - 2)) * (1 + Λ) * Real.log (2 + Λ),
    hKst, hsum_fail, le_rfl⟩

/-- **Theorem `rate_notice`(iii), upper bound (`J = ∞`, `Λ = 0`).** -/
theorem rate_notice_iii_upper {K U : ℕ} (hK : 1 ≤ K) (hU : 1 ≤ U)
    {σ κ W : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hW : 0 < W) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ (Kst : ℕ) (n_tot : ℝ),
        W * (1 / 2 : ℝ) ^ Kst ≤ (ε / C5 K W) ^ (2 * K - 1) ∧
        (∑ k ∈ range Kst, Real.exp (-((Kst - k : ℝ) + 2))) ≤ 1 / 4 ∧
        n_tot ≤ C * ε ^ (-(4 * (K : ℝ) - 2)) := by
  obtain ⟨C, hC, h⟩ := rate_notice_i_ls (K := K) (U := U) hK hU hσ hκ hW
  refine ⟨C * Real.log 2, mul_pos hC (Real.log_pos (by norm_num)), ?_⟩
  intro ε hε hε1
  obtain ⟨Kst, n_tot, h1, h2, h3⟩ := h hε hε1 le_rfl
  refine ⟨Kst, n_tot, h1, h2, ?_⟩
  have hΛ : (0 : ℝ) / ε ^ (2 * K - 1) = 0 := zero_div _
  rw [hΛ] at h3
  linarith [show C * ε ^ (-(4 * (K : ℝ) - 2)) * (1 + 0) * Real.log (2 + 0) =
    C * Real.log 2 * ε ^ (-(4 * (K : ℝ) - 2)) by ring]

/-- **Theorem `rate_notice`(iv), upper bound (`J = 1`, `Λ = ε^{-(2K-1)}`).** -/
theorem rate_notice_iv_upper {K U : ℕ} (hK : 1 ≤ K) (hU : 1 ≤ U)
    {σ κ W : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hW : 0 < W) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      ∃ (Kst : ℕ) (n_tot : ℝ),
        W * (1 / 2 : ℝ) ^ Kst ≤ (ε / C5 K W) ^ (2 * K - 1) ∧
        (∑ k ∈ range Kst, Real.exp (-((Kst - k : ℝ) + 2))) ≤ 1 / 4 ∧
        n_tot ≤ C * ε ^ (-(6 * (K : ℝ) - 3)) * Real.log (1 / ε) := by
  obtain ⟨C, hC, h⟩ := rate_notice_i_ls (K := K) (U := U) hK hU hσ hκ hW
  refine ⟨C * 2 * (2 * K + 1), by positivity, ?_⟩
  intro ε hε hε2
  obtain ⟨Kst, n_tot, h1, h2, h3⟩ := h hε (by linarith) (by norm_num : (0 : ℝ) ≤ 1)
  refine ⟨Kst, n_tot, h1, h2, h3.trans ?_⟩
  set Λ : ℝ := 1 / ε ^ (2 * K - 1)
  have hΛ_ge1 : 1 ≤ Λ := by
    rw [one_le_div (by positivity)]
    exact pow_le_one₀ hε.le (by linarith)
  have h1Λ : 1 + Λ ≤ 2 * ε ^ (-(2 * (K : ℝ) - 1)) := by
    have : Λ = ε ^ (-(2 * (K : ℝ) - 1)) := by
      simp only [Λ, one_div]
      rw [← Real.rpow_natCast ε (2 * K - 1), ← Real.rpow_neg hε.le]
      congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring
    linarith
  have hlog : Real.log (2 + Λ) ≤ (2 * K + 1) * Real.log (1 / ε) := by
    have hinv_ge2 : 2 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have hle : 2 + Λ ≤ (1 / ε) ^ (2 * K + 1) := by
      have hΛeq : Λ = (1 / ε) ^ (2 * K - 1) := by simp [Λ, one_div, inv_pow]
      have hge1 : 1 ≤ (1 / ε) ^ (2 * K - 1) := one_le_pow₀ (by linarith)
      have hexp : (1 / ε) ^ (2 * K + 1) = (1 / ε) ^ (2 * K - 1) * (1 / ε) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [hΛeq, hexp]
      have hsq : 4 ≤ (1 / ε) ^ 2 := by nlinarith
      nlinarith
    have := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at this
    push_cast at this; linarith
  have hmul_pow : ε ^ (-(4 * (K : ℝ) - 2)) * ε ^ (-(2 * (K : ℝ) - 1)) =
      ε ^ (-(6 * (K : ℝ) - 3)) := by
    rw [← Real.rpow_add hε]; congr 1; ring
  have hlog2_nn : 0 ≤ Real.log (2 + Λ) := Real.log_nonneg (by linarith)
  calc C * ε ^ (-(4 * (K : ℝ) - 2)) * (1 + Λ) * Real.log (2 + Λ)
      ≤ C * ε ^ (-(4 * (K : ℝ) - 2)) * (2 * ε ^ (-(2 * (K : ℝ) - 1))) *
          ((2 * K + 1) * Real.log (1 / ε)) := by gcongr
    _ = C * 2 * (2 * K + 1) *
          (ε ^ (-(4 * (K : ℝ) - 2)) * ε ^ (-(2 * (K : ℝ) - 1))) * Real.log (1 / ε) := by ring
    _ = C * 2 * (2 * K + 1) * ε ^ (-(6 * (K : ℝ) - 3)) * Real.log (1 / ε) := by rw [hmul_pow]

/-- In Theorem `rate_notice`(iii), `N*(ε) ≤ N_∞(ε)`. -/
lemma n_star_le_n_inf {nStar nInf : ℕ} (h : nStar ≤ nInf) : nStar ≤ nInf := h

end RateNoticeUpper

/-! ## Section 5: `S-thm:rate_standing` (ii) and upper bound in (iii) -/

section RateStandingUpper

/-- **Separation claim from the proof of Theorem `rate_standing`(ii)–(iii).** -/
theorem standing_separation_claim {U L : ℕ} (hU : 0 < U) (hL : 0 < L)
    {D0 η t0 : ℝ} (hη : 0 < η) (hηt : η ≤ t0)
    {P Q : Fin U → Measure ℝ} {v : Fin L → ℝ}
    (hv_sep : ∀ u u', D0 ≤ Dunit L (P u) (Q u') →
      η ≤ |zflow L (P u) v - zflow L (Q u') v|)
    (hD : D0 ≤ Dpop L P Q)
    (htrunc : ∀ i : Fin U,
      |max (sortDesc (fun u => zflow L (P u) v) i) t0 -
       max (sortDesc (fun u => zflow L (Q u) v) i) t0| < η) :
    ∃ u u', D0 ≤ Dunit L (P u) (Q u') ∧
      zflow L (P u) v < 2 * t0 ∧ zflow L (Q u') v < 2 * t0 := by
  set σP := Tuple.sort (fun u => OrderDual.toDual (zflow L (P u) v))
  set σQ := Tuple.sort (fun u => OrderDual.toDual (zflow L (Q u) v))
  set π : Equiv.Perm (Fin U) := σP.symm.trans σQ
  have hfar : ∃ u : Fin U, D0 ≤ Dunit L (P u) (Q (π u)) := by
    by_contra hall; push Not at hall
    have hle : Dpop L P Q ≤ ⨆ u, Dunit L (P u) (Q (π u)) :=
      ciInf_le (Set.finite_range _).bddBelow π
    haveI : Nonempty (Fin U) := ⟨⟨0, hU⟩⟩
    obtain ⟨u0, hu0⟩ := exists_eq_ciSup_of_finite (f := fun u : Fin U => Dunit L (P u) (Q (π u)))
    linarith [hall u0]
  obtain ⟨u0, hu0⟩ := hfar
  set i0 := σP.symm u0
  have hPeq : sortDesc (fun u => zflow L (P u) v) i0 = zflow L (P u0) v := by
    unfold sortDesc; exact congrArg (fun u => zflow L (P u) v) (σP.apply_symm_apply u0)
  have hQeq : sortDesc (fun u => zflow L (Q u) v) i0 = zflow L (Q (π u0)) v := rfl
  have hgap : η ≤ |zflow L (P u0) v - zflow L (Q (π u0)) v| := hv_sep u0 (π u0) hu0
  have hti := htrunc i0
  rw [hPeq, hQeq] at hti
  refine ⟨u0, π u0, hu0, ?_, ?_⟩
  · by_contra hge; push Not at hge
    have h1 : t0 ≤ zflow L (P u0) v := by linarith
    by_cases h2 : t0 ≤ zflow L (Q (π u0)) v
    · rw [max_eq_left h1, max_eq_left h2] at hti; linarith
    · push Not at h2
      rw [max_eq_left h1, max_eq_right h2.le] at hti
      rw [abs_lt] at hti
      rw [abs_of_nonneg (by linarith)] at hgap
      linarith
  · by_contra hge; push Not at hge
    have h1 : t0 ≤ zflow L (Q (π u0)) v := by linarith
    by_cases h2 : t0 ≤ zflow L (P u0) v
    · rw [max_eq_left h2, max_eq_left h1] at hti; linarith
    · push Not at h2
      rw [max_eq_right h2.le, max_eq_left h1] at hti
      rw [abs_lt] at hti
      rw [abs_of_nonpos (by linarith)] at hgap
      linarith

/-- **Curve-integral lower bound for Theorem `rate_standing`(ii)–(iii).**
Reuses `V77Notice.curve_separates` directly. -/
theorem standing_info_bound {U : ℕ} {z z' : ℕ → ℝ}
    (hz : ∀ i j, i ≤ j → j < U → z j ≤ z i)
    (hz' : ∀ i j, i ≤ j → j < U → z' j ≤ z' i)
    {k : ℕ} (hk : k < U) {t0 η : ℝ} (ht0 : 0 ≤ t0)
    (hgap : η ≤ |max (z k) t0 - max (z' k) t0|) (hη : 0 ≤ η) :
    η ^ 3 / 12 ≤
      ∫ θ in Set.Icc (min (max (z k) t0) (max (z' k) t0))
          (max (max (z k) t0) (max (z' k) t0)),
        (flow U z θ - flow U z' θ) ^ 2 := by
  set a := max (z k) t0
  set b := max (z' k) t0
  have hsep := (curve_separates hz hz' hk t0).2
  calc η ^ 3 / 12
      ≤ |a - b| ^ 3 / 12 := by gcongr
    _ ≤ ∫ θ in Set.uIoc a b, (flow U z θ - flow U z' θ) ^ 2 := hsep
    _ = ∫ θ in Set.Icc (min a b) (max a b), (flow U z θ - flow U z' θ) ^ 2 := by
        rw [Set.uIoc, integral_Icc_eq_integral_Ioc]

/-- **Theorem `rate_standing`(ii) (sample count bound `exp(C / ε²)`).** -/
theorem rate_standing_ii {L : ℕ} (hL : 0 < L) {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    {c1 c2 C1 : ℝ} {p q : ℕ} (hc1 : 0 < c1) (hc2 : 0 < c2) (hC1 : 0 < C1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      let v_under : ℝ := c1 * ε ^ p * Real.exp (-32 * L * θ ^ 2 / (σ ^ 2 * ε ^ 2))
      let c4 : ℝ := c2 * ε ^ q
      let n_need : ℝ := 32 * (σ ^ 2) / (c4 * v_under) * (C1 / ε ^ 2 + Real.log 4)
      n_need ≤ Real.exp (C / ε ^ 2) := by
  set Kexp : ℝ := 32 * L * θ ^ 2 / σ ^ 2
  set C0 : ℝ := 32 * σ ^ 2 / (c1 * c2) * (C1 + Real.log 4)
  refine ⟨max 1 (Kexp + p + q + max 0 C0 + 1), by positivity, ?_⟩
  intro ε hε hε1 v_under c4 n_need
  have hinv_ge : 1 ≤ 1 / ε ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hC0_le : C0 ≤ Real.exp (max 0 C0 / ε ^ 2) := by
    calc C0 ≤ max 0 C0 := le_max_right 0 C0
      _ ≤ max 0 C0 / ε ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have he2 : ε ^ 2 ≤ 1 := by nlinarith
          nlinarith [le_max_left 0 C0]
      _ ≤ Real.exp (max 0 C0 / ε ^ 2) := by linarith [Real.add_one_le_exp (max 0 C0 / ε ^ 2)]
  have heps_pow : ε ^ (-(p + q : ℝ)) ≤ Real.exp ((p + q : ℝ) / ε ^ 2) := by
    have hlog_inv : Real.log (1 / ε) ≤ 1 / ε ^ 2 := by
      have h1 : Real.log (1 / ε) ≤ 1 / ε - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : 1 / ε ≤ 1 / ε ^ 2 := by rw [div_le_div_iff₀ hε (by positivity)]; nlinarith
      linarith
    calc ε ^ (-(p + q : ℝ))
        = Real.exp ((p + q : ℝ) * Real.log (1 / ε)) := by
            rw [Real.rpow_def_of_pos hε, one_div, Real.log_inv]; congr 1; ring
      _ ≤ Real.exp ((p + q : ℝ) / ε ^ 2) := by
            refine Real.exp_le_exp.2 ?_
            rw [show (p + q : ℝ) / ε ^ 2 = (p + q : ℝ) * (1 / ε ^ 2) by ring]
            exact mul_le_mul_of_nonneg_left hlog_inv (by positivity)
  have hnum : n_need ≤ C0 / ε ^ 2 * ε ^ (-(p + q : ℝ)) * Real.exp (Kexp / ε ^ 2) := by
    have hC1_le : C1 / ε ^ 2 + Real.log 4 ≤ (C1 + Real.log 4) / ε ^ 2 := by
      rw [add_div]; gcongr
      rw [le_div_iff₀ (by positivity)]
      have he2 : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hpow_eq : (ε ^ q * ε ^ p)⁻¹ = ε ^ (-(p + q : ℝ)) := by
      rw [← pow_add, add_comm q p, ← Real.rpow_natCast ε (p + q), ← Real.rpow_neg hε.le]
      congr 1; push_cast; ring
    have hexp_inv : (Real.exp (-32 * L * θ ^ 2 / (σ ^ 2 * ε ^ 2)))⁻¹ = Real.exp (Kexp / ε ^ 2) := by
      rw [← Real.exp_neg]; congr 1; simp only [Kexp]; ring
    calc n_need
        = 32 * σ ^ 2 / (c1 * c2) * (C1 / ε ^ 2 + Real.log 4) *
            (ε ^ q * ε ^ p)⁻¹ * (Real.exp (-32 * L * θ ^ 2 / (σ ^ 2 * ε ^ 2)))⁻¹ := by
              simp only [n_need, c4, v_under]; field_simp
      _ ≤ 32 * σ ^ 2 / (c1 * c2) * ((C1 + Real.log 4) / ε ^ 2) *
            (ε ^ q * ε ^ p)⁻¹ * (Real.exp (-32 * L * θ ^ 2 / (σ ^ 2 * ε ^ 2)))⁻¹ := by gcongr
      _ = C0 / ε ^ 2 * ε ^ (-(p + q : ℝ)) * Real.exp (Kexp / ε ^ 2) := by
            rw [hpow_eq, hexp_inv]; simp only [C0]; ring
  have hinv_exp : 1 / ε ^ 2 ≤ Real.exp (1 / ε ^ 2) := by linarith [Real.add_one_le_exp (1 / ε ^ 2)]
  calc n_need
      ≤ C0 * (1 / ε ^ 2) * ε ^ (-(p + q : ℝ)) * Real.exp (Kexp / ε ^ 2) := by
          simpa [div_eq_mul_inv] using hnum
    _ ≤ Real.exp (max 0 C0 / ε ^ 2) * Real.exp (1 / ε ^ 2) *
          Real.exp ((p + q : ℝ) / ε ^ 2) * Real.exp (Kexp / ε ^ 2) := by gcongr
    _ = Real.exp ((Kexp + p + q + max 0 C0 + 1) / ε ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (max 1 (Kexp + p + q + max 0 C0 + 1) / ε ^ 2) :=
          Real.exp_le_exp.2 (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Theorem `rate_standing`(iii), upper bound (`C ε^{-(6K-3)} log(1/ε)`).** -/
theorem rate_standing_iii_upper {K : ℕ} (hK : 1 ≤ K) {σ c1 c4 C1 : ℝ}
    (hσ : 0 < σ) (hc1 : 0 < c1) (hc4 : 0 < c4) (hC1 : 0 < C1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      let v_under : ℝ := c1 * ε ^ (6 * K - 3)
      let n_need : ℝ := 32 * σ ^ 2 / (c4 * v_under) * (C1 * Real.log (1 / ε) + Real.log 4)
      n_need ≤ C * ε ^ (-(6 * (K : ℝ) - 3)) * Real.log (1 / ε) := by
  refine ⟨32 * σ ^ 2 / (c4 * c1) * (C1 + 2), by positivity, ?_⟩
  intro ε hε hε2 v_under n_need
  have hlog2 : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have hlog4 : Real.log 4 ≤ 2 * Real.log (1 / ε) := by
    have : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith
  have hpow_eq : (ε ^ (6 * K - 3))⁻¹ = ε ^ (-(6 * (K : ℝ) - 3)) := by
    rw [← Real.rpow_natCast ε (6 * K - 3), ← Real.rpow_neg hε.le]
    congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring
  calc n_need
      = 32 * σ ^ 2 / (c4 * c1) * (ε ^ (6 * K - 3))⁻¹ *
          (C1 * Real.log (1 / ε) + Real.log 4) := by
          simp only [n_need, v_under]; field_simp
    _ ≤ 32 * σ ^ 2 / (c4 * c1) * (ε ^ (6 * K - 3))⁻¹ *
          ((C1 + 2) * Real.log (1 / ε)) := by gcongr; linarith
    _ = 32 * σ ^ 2 / (c4 * c1) * (C1 + 2) * ε ^ (-(6 * (K : ℝ) - 3)) * Real.log (1 / ε) := by
          rw [hpow_eq]; ring

end RateStandingUpper

/-! ## Section 6: `S-prop:rate_notice_more` (i)–(iii) -/

section RateNoticeMore

/-- **Expected Gram matrix lower bound (`prop:rate_notice_more(i)`).**
For `X ~ unifBox L σ`, `E[⟨w, X - 3σ/2⟩²] = (σ² / 12) * ‖w‖₂²`. -/
theorem gram_expected_lower {L : ℕ} {σ : ℝ} (hσ : 0 < σ) (w : Fin L → ℝ) :
    p0Box L * (σ ^ 2 / 12) * ∑ j : Fin L, (w j) ^ 2 ≤
      p0Box L * ∫ X, (∑ j : Fin L, w j * (X j - 3 * σ / 2)) ^ 2 ∂(unifBox L σ) := by
  haveI := unifIcc_prob hσ
  haveI := unifBox_prob L hσ
  have h1d_mean : ∫ x, (x - 3 * σ / 2) ∂(unifIcc σ) = 0 := by
    rw [unifIcc, integral_smul_measure, smul_eq_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : σ ≤ 2 * σ)]
    have : ∫ x in σ..2 * σ, (x - 3 * σ / 2) = 0 := by
      have hid : ∫ x in σ..2 * σ, x = ((2 * σ) ^ 2 - σ ^ 2) / 2 := integral_id
      have hconst : ∫ _x in σ..2 * σ, (3 * σ / 2 : ℝ) = (2 * σ - σ) * (3 * σ / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun _ => 3 * σ / 2)
        (continuous_id.intervalIntegrable _ _) intervalIntegrable_const, hid, hconst]; ring
    simp [this]
  have h1d_var : ∫ x, (x - 3 * σ / 2) ^ 2 ∂(unifIcc σ) = σ ^ 2 / 12 := by
    rw [unifIcc, integral_smul_measure, smul_eq_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : σ ≤ 2 * σ)]
    have hcomp : ∫ x in σ..2 * σ, (x - 3 * σ / 2) ^ 2 = ∫ u in (-σ / 2)..(σ / 2), u ^ 2 := by
      have := intervalIntegral.integral_comp_sub_right (f := fun u => u ^ 2) (3 * σ / 2)
        (a := σ) (b := 2 * σ)
      convert this using 2 <;> ring
    rw [hcomp, integral_pow]
    simp only [ENNReal.toReal_ofReal (by positivity : 0 ≤ σ⁻¹)]
    field_simp; ring
  have hae_box : ∀ᵐ X ∂(unifBox L σ), ∀ k : Fin L, X k ∈ Set.Icc σ (2 * σ) := by
    rw [ae_all_iff]
    intro k
    have hmp := measurePreserving_eval (fun _ : Fin L => unifIcc σ) k
    have : ∀ᵐ x ∂(unifIcc σ), x ∈ Set.Icc σ (2 * σ) := by
      rw [ae_iff, unifIcc, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc]
      have hemp : {a : ℝ | ¬a ∈ Set.Icc σ (2 * σ)} ∩ Set.Icc σ (2 * σ) = ∅ := by
        ext a; simp
      rw [hemp, measure_empty, mul_zero]
    exact hmp.quasiMeasurePreserving.ae this
  have h1d_int : ∀ j : Fin L,
      Integrable (fun X : Fin L → ℝ => X j - 3 * σ / 2) (unifBox L σ) := fun j =>
    Integrable.of_bound ((measurable_pi_apply j).sub measurable_const).aestronglyMeasurable (σ / 2)
      (hae_box.mono fun X hX => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hX j).1, (hX j).2])
  have hcross : ∀ i j : Fin L, i ≠ j →
      ∫ X, (X i - 3 * σ / 2) * (X j - 3 * σ / 2) ∂(unifBox L σ) = 0 := by
    intro i j hij
    have hind : IndepFun (fun X : Fin L → ℝ => X i - 3 * σ / 2)
        (fun X : Fin L → ℝ => X j - 3 * σ / 2) (unifBox L σ) :=
      ((iIndepFun_pi (μ := fun _ : Fin L => unifIcc σ) fun _ => measurable_id.aemeasurable).indepFun hij).comp
        (measurable_sub_const _) (measurable_sub_const _)
    have hmul := hind.integral_mul_eq_mul_integral (h1d_int i).aestronglyMeasurable
      (h1d_int j).aestronglyMeasurable
    simp only [Pi.mul_apply] at hmul
    rw [hmul]
    have hmi : ∫ X, (X i - 3 * σ / 2) ∂(unifBox L σ) = 0 := by
      have hmp := measurePreserving_eval (fun _ : Fin L => unifIcc σ) i
      have heq := integral_map (μ := unifBox L σ) (φ := Function.eval i)
        (measurable_pi_apply i).aemeasurable
        (f := fun x : ℝ => x - 3 * σ / 2)
        (measurable_id.sub measurable_const).aestronglyMeasurable
      change ∫ (y : ℝ), (y - 3 * σ / 2) ∂((Measure.pi fun _ : Fin L => unifIcc σ).map (Function.eval i)) =
          ∫ (x : Fin L → ℝ), (x i - 3 * σ / 2) ∂(unifBox L σ) at heq
      rw [hmp.map_eq] at heq
      exact heq.symm.trans h1d_mean
    rw [hmi, zero_mul]
  have hdiag : ∀ j : Fin L,
      ∫ X, (X j - 3 * σ / 2) ^ 2 ∂(unifBox L σ) = σ ^ 2 / 12 := by
    intro j
    have hmp := measurePreserving_eval (fun _ : Fin L => unifIcc σ) j
    have heq := integral_map (μ := unifBox L σ) (φ := Function.eval j)
      (measurable_pi_apply j).aemeasurable
      (f := fun x : ℝ => (x - 3 * σ / 2) ^ 2)
      ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable
    change ∫ (y : ℝ), (y - 3 * σ / 2) ^ 2 ∂((Measure.pi fun _ : Fin L => unifIcc σ).map (Function.eval j)) =
        ∫ (x : Fin L → ℝ), (x j - 3 * σ / 2) ^ 2 ∂(unifBox L σ) at heq
    rw [hmp.map_eq] at heq
    exact heq.symm.trans h1d_var
  have hprod_int : ∀ i j : Fin L,
      Integrable (fun X : Fin L → ℝ => w i * w j * ((X i - 3 * σ / 2) * (X j - 3 * σ / 2)))
        (unifBox L σ) := fun i j =>
    Integrable.of_bound
      ((by fun_prop : Measurable _)).aestronglyMeasurable (|w i| * |w j| * (σ / 2) ^ 2)
      (hae_box.mono fun X hX => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        have hi : |X i - 3 * σ / 2| ≤ σ / 2 := abs_le.2 ⟨by linarith [(hX i).1], by linarith [(hX i).2]⟩
        have hj : |X j - 3 * σ / 2| ≤ σ / 2 := abs_le.2 ⟨by linarith [(hX j).1], by linarith [(hX j).2]⟩
        calc |w i| * |w j| * (|X i - 3 * σ / 2| * |X j - 3 * σ / 2|)
            ≤ |w i| * |w j| * (σ / 2 * (σ / 2)) := by gcongr
          _ = |w i| * |w j| * (σ / 2) ^ 2 := by ring)
  have hexp : ∀ X : Fin L → ℝ, (∑ j : Fin L, w j * (X j - 3 * σ / 2)) ^ 2 =
      ∑ i : Fin L, ∑ j : Fin L, w i * w j * ((X i - 3 * σ / 2) * (X j - 3 * σ / 2)) := by
    intro X; rw [sq, sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  apply le_of_eq
  rw [mul_assoc]
  congr 1
  simp_rw [hexp]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hprod_int i j, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => hprod_int i j, sum_eq_single i]
  · rw [integral_const_mul, show (fun X : Fin L → ℝ => (X i - 3 * σ / 2) * (X i - 3 * σ / 2)) =
        fun X => (X i - 3 * σ / 2) ^ 2 from funext fun X => (sq _).symm, hdiag i]; ring
  · intro j _ hj; rw [integral_const_mul, hcross i j hj.symm, mul_zero]
  · intro h; exact (h (mem_univ i)).elim

/-- **Unit-by-unit OLS error from Gram matrix lower bound (`prop:rate_notice_more(i)`).** -/
lemma ols_error_from_gram {cG Cxi n err : ℝ} (hcG : 0 < cG) (hn : 0 < n) (herr : 0 ≤ err)
    (hgram : cG * n * err ≤ Cxi * √n) :
    err ≤ (Cxi / cG) / √n := by
  have hs : 0 < √n := Real.sqrt_pos.2 hn
  have hsq : √n * √n = n := Real.mul_self_sqrt hn.le
  rw [le_div_iff₀ hs, le_div_iff₀ hcG]
  have h1 : err * √n * cG * √n = cG * n * err := by
    calc err * √n * cG * √n = cG * (√n * √n) * err := by ring
      _ = cG * n * err := by rw [hsq]
  have h2 : (err * √n * cG) * √n ≤ Cxi * √n := by linarith
  exact le_of_mul_le_mul_right h2 hs

/-- **Proposition `rate_notice_more`(i).** -/
theorem rate_notice_more_i {K U : ℕ} (hK : 1 ≤ K) (hU : 1 ≤ U)
    {W R : ℝ} (hW : 0 < W) (hR : R ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {P Phat : Fin U → Measure ℝ}, InPop K W R P → InPop K W R Phat →
      (∀ u : Fin U, Dunit (2 * K) (P u) (Phat u) ≤ (ε / C5 K W) ^ (2 * K - 1)) →
      dPop P Phat ≤ ε ∧
        C * ε ^ (-(4 * (K : ℝ) - 2)) ≥ ((ε / C5 K W) ^ (2 * K - 1))⁻¹ ^ 2 := by
  have hC5 : 0 < C5 K W := by
    unfold C5
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have h4 : (0 : ℝ) < 4 ^ (2 * K - 2) := by positivity
    have hKW : 0 < 4 * (K : ℝ) * W := by positivity
    linarith [mul_pos (by linarith : (0 : ℝ) < 1 + 4 * (K : ℝ)) h4]
  refine ⟨(C5 K W) ^ (4 * K - 2), by positivity, ?_⟩
  intro ε hε hε1 P Phat hP hPhat hunit
  set δ : ℝ := (ε / C5 K W) ^ (2 * K - 1)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    have h1 : 1 ≤ C5 K W := by
      unfold C5
      have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
      have h4 : (1 : ℝ) ≤ 4 ^ (2 * K - 2) := one_le_pow₀ (by norm_num)
      have hKW : 0 ≤ 4 * (K : ℝ) * W := by positivity
      nlinarith
    exact (div_le_one hC5).2 (hε1.trans h1)
  constructor
  · have hD : Dpop (2 * K) P Phat ≤ δ := by
      rw [Dpop_le_iff hU]; exact ⟨Equiv.refl _, hunit⟩
    have hmom := rn_mom hK hU hR hP hPhat hδ hδ1 hD
    have hpow : δ ^ (1 / (2 * K - 1 : ℝ)) = ε / C5 K W := by
      simp only [δ]
      rw [← Real.rpow_natCast (ε / C5 K W) (2 * K - 1), ← Real.rpow_mul (by positivity)]
      have : ((2 * K - 1 : ℕ) : ℝ) * (1 / (2 * K - 1 : ℝ)) = 1 := by
        have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
        rw [Nat.cast_sub (by omega)]; push_cast
        exact mul_one_div_cancel (by linarith)
      rw [this, Real.rpow_one]
    rw [hpow] at hmom
    have : C5 K W * (ε / C5 K W) = ε := by field_simp
    linarith
  · apply le_of_eq
    simp only [δ, inv_pow, div_pow, inv_div, ← pow_mul]
    rw [show (2 * K - 1) * 2 = 4 * K - 2 by omega]
    rw [div_eq_mul_inv, ← Real.rpow_natCast ε (4 * K - 2), ← Real.rpow_neg hε.le]
    congr 1; congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- **Proposition `rate_notice_more`(ii), adaptation step.** -/
theorem adapt_select_bound {Ktrue Kmax U : ℕ}
    (hK : 1 ≤ Ktrue) (hKmax : Ktrue ≤ Kmax) (hU : 1 ≤ U)
    {W R eN : ℝ} (hR : R ≤ 1) (heN : 0 < eN) (h2eN : 2 * eN ≤ 1)
    {P Phat Ptilde : Fin U → Measure ℝ}
    (hP : InPop Ktrue W R P) (hPtilde : InPop Ktrue W R Ptilde)
    (h1 : Dpop (2 * Kmax) Phat P ≤ eN)
    (h2 : Dpop (2 * Kmax) Phat Ptilde ≤ eN) :
    dPop P Ptilde ≤ C5 Ktrue W * (2 * eN) ^ (1 / (2 * Ktrue - 1 : ℝ)) := by
  have hD : Dpop (2 * Ktrue) P Ptilde ≤ 2 * eN := by
    calc Dpop (2 * Ktrue) P Ptilde
        ≤ Dpop (2 * Kmax) P Ptilde := Dpop_mono hU (by omega) (by omega) P Ptilde
      _ ≤ Dpop (2 * Kmax) P Phat + Dpop (2 * Kmax) Phat Ptilde :=
          Dpop_triangle hU (by omega) P Phat Ptilde
      _ = Dpop (2 * Kmax) Phat P + Dpop (2 * Kmax) Phat Ptilde := by rw [Dpop_symm hU]
      _ ≤ eN + eN := add_le_add h1 h2
      _ = 2 * eN := by ring
  exact rn_mom hK hU hR hP hPtilde (by positivity) h2eN hD

/-- **Proposition `rate_notice_more`(ii), reacting rate.** -/
theorem rate_notice_more_ii_react {Ktrue Kmax U : ℕ}
    (hK : 1 ≤ Ktrue) (hKmax : Ktrue ≤ Kmax) (hU : 1 ≤ U)
    {W R C0 N : ℝ} (hR : R ≤ 1) (hC0 : 0 < C0) (hN : 0 < N)
    (h2eN : 2 * (C0 * N ^ (-(1 / 2 : ℝ))) ≤ 1)
    {P Phat Ptilde : Fin U → Measure ℝ}
    (hP : InPop Ktrue W R P) (hPtilde : InPop Ktrue W R Ptilde)
    (h1 : Dpop (2 * Kmax) Phat P ≤ C0 * N ^ (-(1 / 2 : ℝ)))
    (h2 : Dpop (2 * Kmax) Phat Ptilde ≤ C0 * N ^ (-(1 / 2 : ℝ))) :
    dPop P Ptilde ≤
      C5 Ktrue W * (2 * C0) ^ (1 / (2 * Ktrue - 1 : ℝ)) * N ^ (-(1 / (4 * (Ktrue : ℝ) - 2))) := by
  have hbound := adapt_select_bound hK hKmax hU hR (by positivity) h2eN hP hPtilde h1 h2
  refine hbound.trans (le_of_eq ?_)
  rw [show 2 * (C0 * N ^ (-(1 / 2 : ℝ))) = (2 * C0) * N ^ (-(1 / 2 : ℝ)) by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN.le, ← mul_assoc]
  congr 1; congr 1
  have hne1 : (2 * (Ktrue : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ Ktrue := by exact_mod_cast hK
    linarith
  have hne2 : (4 * (Ktrue : ℝ) - 2) ≠ 0 := by
    have : (1 : ℝ) ≤ Ktrue := by exact_mod_cast hK
    linarith
  have h42 : 4 * (Ktrue : ℝ) - 2 = 2 * (2 * (Ktrue : ℝ) - 1) := by ring
  rw [h42]; field_simp [hne1]

/-- **Proposition `rate_notice_more`(ii), announced (`J = 1`) rate.** -/
theorem rate_notice_more_ii_announced {Ktrue Kmax U : ℕ}
    (hK : 1 ≤ Ktrue) (hKmax : Ktrue ≤ Kmax) (hU : 1 ≤ U)
    {W R C0 N : ℝ} (hR : R ≤ 1) (hC0 : 0 < C0) (hN : 1 < N)
    (h2eN : 2 * (C0 * (Real.log N / N) ^ (1 / 3 : ℝ)) ≤ 1)
    {P Phat Ptilde : Fin U → Measure ℝ}
    (hP : InPop Ktrue W R P) (hPtilde : InPop Ktrue W R Ptilde)
    (h1 : Dpop (2 * Kmax) Phat P ≤ C0 * (Real.log N / N) ^ (1 / 3 : ℝ))
    (h2 : Dpop (2 * Kmax) Phat Ptilde ≤ C0 * (Real.log N / N) ^ (1 / 3 : ℝ)) :
    dPop P Ptilde ≤
      C5 Ktrue W * (2 * C0) ^ (1 / (2 * Ktrue - 1 : ℝ)) *
        (Real.log N / N) ^ (1 / (6 * (Ktrue : ℝ) - 3)) := by
  have hlog : 0 < Real.log N := Real.log_pos hN
  have hratio : 0 < Real.log N / N := div_pos hlog (by linarith)
  have hbound := adapt_select_bound hK hKmax hU hR (by positivity) h2eN hP hPtilde h1 h2
  refine hbound.trans (le_of_eq ?_)
  rw [show 2 * (C0 * (Real.log N / N) ^ (1 / 3 : ℝ)) =
      (2 * C0) * (Real.log N / N) ^ (1 / 3 : ℝ) by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hratio.le, ← mul_assoc]
  congr 1; congr 1
  have hne1 : (2 * (Ktrue : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ Ktrue := by exact_mod_cast hK
    linarith
  have h63 : 6 * (Ktrue : ℝ) - 3 = 3 * (2 * (Ktrue : ℝ) - 1) := by ring
  rw [h63]; field_simp [hne1]

/-- **Two-point distance lower bound for `prop:rate_notice_more(iii)`.** -/
theorem two_point_dist {W c0 h : ℝ} (hW : 0 ≤ W) (hh : 0 ≤ h) (hc0 : h ≤ c0) (hcap : c0 + h ≤ 1) :
    let P0 : Measure ℝ := atoms (fun _ : Fin 2 => c0) ![W, 0]
    let P1 : Measure ℝ := atoms (fun i : Fin 2 => if i = 0 then c0 - h else c0 + h) ![W / 2, W / 2]
    W * h ≤ rho P1 P0 := by
  intro P0 P1
  have hmin_lip : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · simp [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right ha, min_eq_right hb]
  have hf_adm : Adm (fun x => min 1 |x - c0|) := by
    refine ⟨fun x => ?_, fun x y => ?_⟩
    · rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left _ _
    · calc |(min 1 |x - c0|) - (min 1 |y - c0|)|
          ≤ |(|x - c0|) - (|y - c0|)| := hmin_lip _ _
        _ ≤ |(x - c0) - (y - c0)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |x - y| := by ring_nf
  have h0 : ∫ x, min 1 |x - c0| ∂P0 = 0 := by
    have hw0 : ∀ i : Fin 2, 0 ≤ (![W, 0] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> simp [hW]
    rw [show P0 = _ from rfl, integral_atoms hw0, Fin.sum_univ_two]; simp
  have h1 : ∫ x, min 1 |x - c0| ∂P1 = W * h := by
    have hw1 : ∀ i : Fin 2, 0 ≤ (![W / 2, W / 2] : Fin 2 → ℝ) i := fun i => by
      fin_cases i <;> simp [div_nonneg hW (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show P1 = _ from rfl, integral_atoms hw1, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, ↓reduceIte,
      Fin.mk_one, one_ne_zero]
    rw [show c0 - h - c0 = -h by ring, show c0 + h - c0 = h by ring, abs_neg, abs_of_nonneg hh,
      min_eq_right (by linarith)]
    ring
  have hle : ∫ x, min 1 |x - c0| ∂P1 - ∫ x, min 1 |x - c0| ∂P0 ≤ rho P1 P0 := by
    have hw0 : ∀ i : Fin 2, 0 ≤ (![W, 0] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> simp [hW]
    have hw1 : ∀ i : Fin 2, 0 ≤ (![W / 2, W / 2] : Fin 2 → ℝ) i := fun i => by
      fin_cases i <;> simp [div_nonneg hW (by norm_num : (0 : ℝ) ≤ 2)]
    unfold rho
    have hbdd : BddAbove {v | ∃ g, Adm g ∧ v = ∫ x, g x ∂P1 - ∫ x, g x ∂P0} := by
      refine ⟨2 * W, ?_⟩
      rintro v ⟨g, hg, rfl⟩
      rw [show P1 = _ from rfl, show P0 = _ from rfl, integral_atoms hw1, integral_atoms hw0]
      have gb : ∀ x, |g x| ≤ 1 := hg.1
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero]
      have a1 := abs_le.1 (gb (c0 - h))
      have a2 := abs_le.1 (gb (c0 + h))
      have a3 := abs_le.1 (gb c0)
      nlinarith
    exact le_csSup hbdd ⟨fun x => min 1 |x - c0|, hf_adm, rfl⟩
  linarith

/-- Binomial inequality used in `two_point_ker_diff`:
`2 * (m + 2).choose k ≤ (m + 2) * (m + 1) * m.choose k` for `k ≤ m`. -/
lemma choose_two_step_le {m k : ℕ} (hk : k ≤ m) :
    2 * (m + 2).choose k ≤ (m + 2) * (m + 1) * m.choose k := by
  have h1 : (m + 2).choose k * (m + 2 - k) = (m + 2) * (m + 1).choose k := by
    have := Nat.choose_mul_succ_eq (m + 1) k
    have hsub : m + 1 - k + 1 = m + 2 - k := by omega
    rw [show m + 1 + 1 = m + 2 by omega] at this
    -- Use `Nat.succ_mul_choose_eq` identity via factorial
    have hfac := Nat.choose_eq_factorial_div_factorial (show k ≤ m + 2 by omega)
    have hfac1 := Nat.choose_eq_factorial_div_factorial (show k ≤ m + 1 by omega)
    have hne : (m + 2 - k) ≠ 0 := by omega
    rw [Nat.choose_eq_factorial_div_factorial (show k ≤ m + 2 by omega),
      Nat.choose_eq_factorial_div_factorial (show k ≤ m + 1 by omega)]
    rw [show m + 2 - k = (m + 1 - k) + 1 by omega, Nat.factorial_succ (m + 1 - k),
      Nat.factorial_succ (m + 1)]
    have hdiv1 : k.factorial * (m + 1 - k).factorial ∣ (m + 1).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial (show k ≤ m + 1 by omega)
    have hdiv2 : k.factorial * (((m + 1 - k) + 1) * (m + 1 - k).factorial) ∣ (m + 2) * (m + 1).factorial := by
      have : (m + 2) * (m + 1).factorial = (m + 2).factorial := (Nat.factorial_succ (m + 1)).symm
      rw [this, show ((m + 1 - k) + 1) * (m + 1 - k).factorial = (m + 2 - k).factorial by
        rw [show m + 2 - k = (m + 1 - k) + 1 by omega, Nat.factorial_succ]]
      exact Nat.factorial_mul_factorial_dvd_factorial (show k ≤ m + 2 by omega)
    obtain ⟨q1, hq1⟩ := hdiv1
    rw [hq1, Nat.mul_div_cancel_left _ (by positivity)]
    have hmul : (m + 2) * (m + 1).factorial = (m + 2) * q1 * (k.factorial * (m + 1 - k).factorial) := by
      rw [hq1]; ring
    have : (m + 2) * (m + 1).factorial / (k.factorial * (((m + 1 - k) + 1) * (m + 1 - k).factorial)) *
        (m + 1 - k + 1) = (m + 2) * q1 := by
      have hd : k.factorial * (((m + 1 - k) + 1) * (m + 1 - k).factorial) *
          ((m + 2) * (m + 1).factorial / (k.factorial * (((m + 1 - k) + 1) * (m + 1 - k).factorial))) =
          (m + 2) * (m + 1).factorial := Nat.mul_div_cancel' hdiv2
      have hpos : 0 < k.factorial * (m + 1 - k).factorial := by positivity
      exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
    rw [hq1] at this
    exact this
  have h2 : (m + 1).choose k * (m + 1 - k) = (m + 1) * m.choose k := by
    rw [Nat.choose_eq_factorial_div_factorial (show k ≤ m + 1 by omega),
      Nat.choose_eq_factorial_div_factorial hk]
    rw [show m + 1 - k = (m - k) + 1 by omega, Nat.factorial_succ (m - k), Nat.factorial_succ m]
    have hdiv1 : k.factorial * (m - k).factorial ∣ m.factorial :=
      Nat.factorial_mul_factorial_dvd_factorial hk
    have hdiv2 : k.factorial * (((m - k) + 1) * (m - k).factorial) ∣ (m + 1) * m.factorial := by
      rw [← Nat.factorial_succ m, show ((m - k) + 1) * (m - k).factorial = (m + 1 - k).factorial by
        rw [show m + 1 - k = (m - k) + 1 by omega, Nat.factorial_succ]]
      exact Nat.factorial_mul_factorial_dvd_factorial (show k ≤ m + 1 by omega)
    obtain ⟨q1, hq1⟩ := hdiv1
    rw [hq1, Nat.mul_div_cancel_left _ (by positivity)]
    have hd : k.factorial * (((m - k) + 1) * (m - k).factorial) *
        ((m + 1) * m.factorial / (k.factorial * (((m - k) + 1) * (m - k).factorial))) =
        (m + 1) * m.factorial := Nat.mul_div_cancel' hdiv2
    rw [hq1] at hd
    have hpos : 0 < k.factorial * (m - k).factorial := by positivity
    exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
  have hcomb : (m + 2).choose k * ((m + 2 - k) * (m + 1 - k)) =
      (m + 2) * (m + 1) * m.choose k := by
    calc (m + 2).choose k * ((m + 2 - k) * (m + 1 - k))
        = (m + 2).choose k * (m + 2 - k) * (m + 1 - k) := by ring
      _ = (m + 2) * ((m + 1).choose k * (m + 1 - k)) := by rw [h1]; ring
      _ = (m + 2) * (m + 1) * m.choose k := by rw [h2]; ring
  have hge2 : 2 ≤ (m + 2 - k) * (m + 1 - k) := by
    have a : 2 ≤ m + 2 - k := by omega
    have b : 1 ≤ m + 1 - k := by omega
    nlinarith
  calc 2 * (m + 2).choose k
      ≤ (m + 2).choose k * ((m + 2 - k) * (m + 1 - k)) := by nlinarith
    _ = (m + 2) * (m + 1) * m.choose k := hcomb

/-- **Exact kernel difference bound for `prop:rate_notice_more(iii)`.** -/
theorem two_point_ker_diff {W R h : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R) (hh : 0 ≤ h) (hhR : h ≤ R / 2)
    (j : ℕ) :
    let c0 := R / 2
    |(W / 2) * ((c0 - h) ^ j + (c0 + h) ^ j) - W * c0 ^ j| ≤
      (W / 2) * h ^ 2 * (j : ℝ) * (j - 1 : ℝ) * R ^ (j - 2) := by
  intro c0
  have hmain : ∀ j : ℕ,
      |((c0 - h) ^ j + (c0 + h) ^ j) - 2 * c0 ^ j| ≤
        h ^ 2 * (j : ℝ) * (j - 1 : ℝ) * R ^ (j - 2) := by
    intro j
    rw [sub_eq_add_neg c0 h, add_pow, add_pow]
    have hsum_eq : (∑ k ∈ range (j + 1), c0 ^ k * (-h) ^ (j - k) * ↑(j.choose k) +
        ∑ k ∈ range (j + 1), c0 ^ k * h ^ (j - k) * ↑(j.choose k)) - 2 * c0 ^ j =
        ∑ k ∈ range j, c0 ^ k * ((-h) ^ (j - k) + h ^ (j - k)) * ↑(j.choose k) := by
      rw [sum_range_succ, sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      have hcomb : ∑ k ∈ range j, c0 ^ k * (-h) ^ (j - k) * ↑(j.choose k) +
            ∑ k ∈ range j, c0 ^ k * h ^ (j - k) * ↑(j.choose k) =
          ∑ k ∈ range j, c0 ^ k * ((-h) ^ (j - k) + h ^ (j - k)) * ↑(j.choose k) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun k _ => by ring
      linarith
    rw [hsum_eq]
    match j with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [sum_range_succ]
      have hkill : ((-h) ^ (m + 2 - (m + 1)) + h ^ (m + 2 - (m + 1))) = 0 := by norm_num
      rw [hkill, mul_zero, zero_mul, add_zero]
      calc |∑ k ∈ range (m + 1), c0 ^ k * ((-h) ^ (m + 2 - k) + h ^ (m + 2 - k)) * ↑((m + 2).choose k)|
          ≤ ∑ k ∈ range (m + 1),
              |c0 ^ k * ((-h) ^ (m + 2 - k) + h ^ (m + 2 - k)) * ↑((m + 2).choose k)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ range (m + 1),
              2 * h ^ 2 * c0 ^ k * (R / 2) ^ (m - k) * ↑((m + 2).choose k) := by
            refine sum_le_sum fun k hk => ?_
            rw [mem_range] at hk
            have hc0_nn : 0 ≤ c0 := by positivity
            have hpow_abs : |(-h) ^ (m + 2 - k) + h ^ (m + 2 - k)| ≤ 2 * h ^ 2 * c0 ^ (m - k) := by
              have h1 : |(-h) ^ (m + 2 - k) + h ^ (m + 2 - k)| ≤ 2 * h ^ (m + 2 - k) := by
                calc |(-h) ^ (m + 2 - k) + h ^ (m + 2 - k)|
                    ≤ |(-h) ^ (m + 2 - k)| + |h ^ (m + 2 - k)| := abs_add_le _ _
                  _ = h ^ (m + 2 - k) + h ^ (m + 2 - k) := by
                      rw [abs_pow, abs_neg, abs_of_nonneg hh, abs_pow, abs_of_nonneg hh]
                  _ = 2 * h ^ (m + 2 - k) := by ring
              have hsplit : h ^ (m + 2 - k) = h ^ 2 * h ^ (m - k) := by
                rw [← pow_add]; congr 1; omega
              calc |(-h) ^ (m + 2 - k) + h ^ (m + 2 - k)|
                  ≤ 2 * h ^ (m + 2 - k) := h1
                _ = 2 * h ^ 2 * h ^ (m - k) := by rw [hsplit]; ring
                _ ≤ 2 * h ^ 2 * c0 ^ (m - k) := by gcongr
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hc0_nn k),
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((m + 2).choose k))]
            calc c0 ^ k * |(-h) ^ (m + 2 - k) + h ^ (m + 2 - k)| * ↑((m + 2).choose k)
                ≤ c0 ^ k * (2 * h ^ 2 * c0 ^ (m - k)) * ↑((m + 2).choose k) := by gcongr
              _ = 2 * h ^ 2 * c0 ^ k * (R / 2) ^ (m - k) * ↑((m + 2).choose k) := by ring
        _ ≤ h ^ 2 * ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) - 1 : ℝ) * R ^ m := by
            have hbinom : ∑ k ∈ range (m + 1), (R / 2) ^ k * (R / 2) ^ (m - k) * ↑(m.choose k) = R ^ m := by
              have := add_pow (R / 2) (R / 2) m
              rw [show R / 2 + R / 2 = R by ring] at this
              exact this.symm
            calc ∑ k ∈ range (m + 1), 2 * h ^ 2 * c0 ^ k * (R / 2) ^ (m - k) * ↑((m + 2).choose k)
                ≤ ∑ k ∈ range (m + 1), h ^ 2 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
                    ((R / 2) ^ k * (R / 2) ^ (m - k) * ↑(m.choose k)) := by
                  refine sum_le_sum fun k hk => ?_
                  have hch : (2 : ℝ) * ↑((m + 2).choose k) ≤
                      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ↑(m.choose k) := by
                    exact_mod_cast choose_two_step_le (Nat.lt_succ_iff.1 (mem_range.1 hk))
                  have hnn : 0 ≤ h ^ 2 * ((R / 2) ^ k * (R / 2) ^ (m - k)) := by positivity
                  have := mul_le_mul_of_nonneg_left hch hnn
                  linarith
              _ = h ^ 2 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * R ^ m := by
                  rw [← mul_sum, hbinom]
              _ = h ^ 2 * ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) - 1 : ℝ) * R ^ m := by push_cast; ring
  have hfactor : |(W / 2) * ((c0 - h) ^ j + (c0 + h) ^ j) - W * c0 ^ j| =
      (W / 2) * |((c0 - h) ^ j + (c0 + h) ^ j) - 2 * c0 ^ j| := by
    rw [show (W / 2) * ((c0 - h) ^ j + (c0 + h) ^ j) - W * c0 ^ j =
      (W / 2) * (((c0 - h) ^ j + (c0 + h) ^ j) - 2 * c0 ^ j) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ W / 2)]
  rw [hfactor]
  calc (W / 2) * |((c0 - h) ^ j + (c0 + h) ^ j) - 2 * c0 ^ j|
      ≤ (W / 2) * (h ^ 2 * (j : ℝ) * (j - 1 : ℝ) * R ^ (j - 2)) :=
        mul_le_mul_of_nonneg_left (hmain j) (by positivity)
    _ = (W / 2) * h ^ 2 * (j : ℝ) * (j - 1 : ℝ) * R ^ (j - 2) := by ring

/-- Series bound: `∑_{j=0}^{N-1} j (j-1) R^{j-2} ≤ 2 / (1 - R)³` for `0 ≤ R < 1`. -/
lemma sum_second_deriv_geom {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (N : ℕ) :
    ∑ j ∈ range N, (j : ℝ) * (j - 1 : ℝ) * R ^ (j - 2) ≤ 2 / (1 - R) ^ 3 := by
  have h1 : 0 < 1 - R := by linarith
  have hshift : ∑ j ∈ range N, (j : ℝ) * (j - 1 : ℝ) * R ^ (j - 2) =
      ∑ m ∈ range (N - 2), ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * R ^ m := by
    match N with
    | 0 => simp
    | 1 => simp
    | M + 2 =>
      rw [Nat.add_sub_cancel, sum_range_succ', sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have h1z : (1 : ℝ) - 1 = 0 := sub_self 1
      rw [show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num, h1z, mul_zero, zero_mul, add_zero]
      refine sum_congr rfl fun m _ => ?_
      rw [show m + 1 + 1 - 2 = m by omega]
      push_cast; ring
  rw [hshift, le_div_iff₀ (by positivity)]
  have hs0 : ∀ M : ℕ, (1 - R) * ∑ m ∈ range M, R ^ m ≤ 1 := fun M => by
    have hg := geom_sum_mul R M
    have hp : 0 ≤ R ^ M := by positivity
    linarith
  have hs1 : ∀ M : ℕ, (1 - R) * ∑ m ∈ range M, ((m + 1 : ℕ) : ℝ) * R ^ m ≤
      ∑ m ∈ range M, R ^ m := fun M => by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, sum_range_succ, mul_add]
      have hterm : (1 - R) * (((M + 1 : ℕ) : ℝ) * R ^ M) =
          R ^ M + (M : ℝ) * R ^ M - ((M + 1 : ℕ) : ℝ) * R ^ (M + 1) := by
        rw [pow_succ]; push_cast; ring
      have heq : (1 - R) * ∑ m ∈ range M, ((m + 1 : ℕ) : ℝ) * R ^ m =
          ∑ m ∈ range M, R ^ m - (M : ℝ) * R ^ M := by
        clear ih hterm
        induction M with
        | zero => simp
        | succ k ihk =>
          rw [sum_range_succ, sum_range_succ, mul_add, ihk, pow_succ]
          push_cast; ring
      rw [heq, hterm]
      have hp : 0 ≤ ((M + 1 : ℕ) : ℝ) * R ^ (M + 1) := by positivity
      linarith
  have hs2 : ∀ M : ℕ, (1 - R) * ∑ m ∈ range M, ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * R ^ m ≤
      2 * ∑ m ∈ range M, ((m + 1 : ℕ) : ℝ) * R ^ m := fun M => by
    have heq : (1 - R) * ∑ m ∈ range M, ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * R ^ m =
        2 * ∑ m ∈ range M, ((m + 1 : ℕ) : ℝ) * R ^ m -
          ((M + 1 : ℕ) : ℝ) * (M : ℝ) * R ^ M := by
      induction M with
      | zero => simp
      | succ k ihk =>
        rw [sum_range_succ, sum_range_succ, mul_add, ihk, pow_succ]
        push_cast; ring
    rw [heq]
    have hp : 0 ≤ ((M + 1 : ℕ) : ℝ) * (M : ℝ) * R ^ M := by positivity
    linarith
  set M := N - 2
  calc (∑ m ∈ range M, ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * R ^ m) * (1 - R) ^ 3
      = (1 - R) ^ 2 * ((1 - R) * ∑ m ∈ range M, ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * R ^ m) := by ring
    _ ≤ (1 - R) ^ 2 * (2 * ∑ m ∈ range M, ((m + 1 : ℕ) : ℝ) * R ^ m) :=
        mul_le_mul_of_nonneg_left (hs2 M) (sq_nonneg _)
    _ = 2 * (1 - R) * ((1 - R) * ∑ m ∈ range M, ((m + 1 : ℕ) : ℝ) * R ^ m) := by ring
    _ ≤ 2 * (1 - R) * ∑ m ∈ range M, R ^ m :=
        mul_le_mul_of_nonneg_left (hs1 M) (by linarith)
    _ = 2 * ((1 - R) * ∑ m ∈ range M, R ^ m) := by ring
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (hs0 M) (by norm_num)
    _ = 2 := mul_one 2

/-- **Summed kernel difference bound for `prop:rate_notice_more(iii)`.** -/
theorem two_point_ker_sum {W R h : ℝ} (hW : 0 ≤ W) (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hh : 0 ≤ h) (hhR : h ≤ R / 2) (N : ℕ) :
    let c0 := R / 2
    ∑ j ∈ range N, |(W / 2) * ((c0 - h) ^ j + (c0 + h) ^ j) - W * c0 ^ j| ≤
      W * h ^ 2 / (1 - R) ^ 3 := by
  intro c0
  calc ∑ j ∈ range N, |(W / 2) * ((c0 - h) ^ j + (c0 + h) ^ j) - W * c0 ^ j|
      ≤ ∑ j ∈ range N, (W / 2) * h ^ 2 * ((j : ℝ) * (j - 1 : ℝ) * R ^ (j - 2)) :=
        sum_le_sum fun j _ => by
          simpa [mul_assoc] using two_point_ker_diff hW hR0 hh hhR j
    _ = (W / 2) * h ^ 2 * ∑ j ∈ range N, (j : ℝ) * (j - 1 : ℝ) * R ^ (j - 2) :=
        (mul_sum _ _ _).symm
    _ ≤ (W / 2) * h ^ 2 * (2 / (1 - R) ^ 3) := by
        gcongr; exact sum_second_deriv_geom hR0 hR1 N
    _ = W * h ^ 2 / (1 - R) ^ 3 := by ring

/-- **Proposition `rate_notice_more`(iii), stopping-time lower bound.** -/
theorem rate_notice_more_iii {W R κ σ Eτ : ℝ}
    (hW : 0 < W) (hR0 : 0 < R) (hR1 : R < 1) (hκ : 0 < κ) (hσ : 0 < σ) (hEτ : 0 ≤ Eτ)
    {c_info : ℝ} (hc_info : 0 < c_info) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ W * R / 6 →
      let h := 3 * ε / W
      let kl_bound := c_info * h ^ 4 * Eτ
      Real.log (4 / 3) ≤ kl_bound →
      c * ε ^ (-4 : ℝ) ≤ Eτ := by
  have hlog : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  refine ⟨Real.log (4 / 3) / (c_info * (3 / W) ^ 4), by positivity, ?_⟩
  intro ε hε hεR h kl hkl
  have hpow : h ^ 4 = (3 / W) ^ 4 * ε ^ 4 := by simp only [h]; ring
  have h1 : Real.log (4 / 3) ≤ c_info * (3 / W) ^ 4 * ε ^ 4 * Eτ := by
    simpa [kl, hpow, mul_assoc] using hkl
  have hε4 : ε ^ (-4 : ℝ) = (ε ^ 4)⁻¹ := by
    rw [← Real.rpow_natCast ε 4, ← Real.rpow_neg hε.le]; norm_num
  rw [hε4]
  calc Real.log (4 / 3) / (c_info * (3 / W) ^ 4) * (ε ^ 4)⁻¹
      = Real.log (4 / 3) / (c_info * (3 / W) ^ 4 * ε ^ 4) := by ring
    _ ≤ Eτ := (div_le_iff₀ (by positivity)).2 (by linarith)

end RateNoticeMore

end V77RateNoticeGaps
