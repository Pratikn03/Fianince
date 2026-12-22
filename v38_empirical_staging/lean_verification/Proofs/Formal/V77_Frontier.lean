import Mathlib
import Proofs.Formal.V77_BangBang

/-!
# `thm:constructive_frontier` (i)–(iii)

The three costs are the paper's closed forms; `Lzero_is_minimal_zero_audit_loss` and
`Laudit_is_minimal_audited_loss` connect the first two to the certifying policies of
`V77_BangBang.lean` (they are the minimal losses at `q = 0` and at `q ≥ 1/m` over a balanced-spread
class). The batch-auction cost `L_FBA` is a primitive functional form in the paper and here.
The pod-count statements take `p_M` with the diffusive law `M p_M² → c_p` as input; that law is
`thm:unified_netting_scaling` (i).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set MFNettingAtom V77BangBang

namespace V77Frontier

/-- Zero-audit firm-netted cost `D_0/p²`. -/
noncomputable def Lzero (D0 p : ℝ) : ℝ := D0 / p ^ 2
/-- Audited gross-kink cost `D_0 + c/m`. -/
noncomputable def Laudit (D0 c m : ℝ) : ℝ := D0 + c / m
/-- Batch-auction cost `½ γ σ² Δ + c_FBA`. -/
noncomputable def Lfba (γ σ cF Δ : ℝ) : ℝ := 1 / 2 * γ * σ ^ 2 * Δ + cF
/-- The frontier. -/
noncomputable def Lstar (D0 c m γ σ cF p Δ : ℝ) : ℝ :=
  min (Lzero D0 p) (min (Laudit D0 c m) (Lfba γ σ cF Δ))
/-- `p*² = D_0/(D_0 + c/m)`. -/
noncomputable def pstar2 (D0 c m : ℝ) : ℝ := D0 / (D0 + c / m)
/-- `p_FBA*²(Δ) = D_0/L_FBA(Δ)`. -/
noncomputable def pfba2 (D0 γ σ cF Δ : ℝ) : ℝ := D0 / Lfba γ σ cF Δ
/-- `Δ_BC* = 2/(γσ²) (D_0 + c/m - c_FBA)`. -/
noncomputable def ΔBC (D0 c m γ σ cF : ℝ) : ℝ := 2 / (γ * σ ^ 2) * (D0 + c / m - cF)

section link
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {u0 : Ω → ℝ}

/-- `L_zero` is the least loss among certifying zero-audit policies. -/
theorem Lzero_is_minimal_zero_audit_loss (hm : Measurable u0) (hu0 : Integrable u0 μ)
    {gbar m α c : ℝ} {K : Set (Twin μ)} (hK : SpreadClass μ u0 gbar K) (hm1 : 1 < m)
    (hg : 0 < gbar) (hα : 0 < α) (hp : 0 < pAtom μ u0) :
    IsLeast {L | ∃ τ, Certifies μ u0 K m τ 0 ∧ L = loss α c τ 0}
      (Lzero (Dliq α gbar) (pAtom μ u0)) := by
  have hm0 : 0 < m := by linarith
  have hmi : 0 < 1 / m := by positivity
  constructor
  · refine ⟨gbar / pAtom μ u0, (certifies_iff hm hu0 hK hm0 hg).2
      (Or.inl ⟨rfl, by rw [mul_div_cancel₀ _ hp.ne'], by positivity⟩), ?_⟩
    unfold Lzero Dliq loss; field_simp; ring
  · rintro L ⟨τ, hc, rfl⟩
    rcases (certifies_iff hm hu0 hK hm0 hg).1 hc with ⟨-, hl, hτ⟩ | ⟨h, -, -⟩
    · unfold Lzero Dliq loss
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ hg.le hl 2
      nlinarith
    · linarith

/-- `L_audit` is the least loss among certifying policies with `q ≥ 1/m`. -/
theorem Laudit_is_minimal_audited_loss (hm : Measurable u0) (hu0 : Integrable u0 μ)
    {gbar m α c : ℝ} {K : Set (Twin μ)} (hK : SpreadClass μ u0 gbar K) (hm1 : 1 < m)
    (hg : 0 < gbar) (hα : 0 < α) (hc : 0 < c) :
    IsLeast {L | ∃ τ q, 1 / m ≤ q ∧ Certifies μ u0 K m τ q ∧ L = loss α c τ q}
      (Laudit (Dliq α gbar) c m) := by
  have hm0 : 0 < m := by linarith
  have hmi : 0 < 1 / m := by positivity
  constructor
  · refine ⟨gbar, 1 / m, le_rfl, (certifies_iff hm hu0 hK hm0 hg).2
      (Or.inr ⟨le_rfl, by rw [div_le_one hm0]; exact hm1.le, le_rfl⟩), ?_⟩
    unfold Laudit Dliq loss; ring
  · rintro L ⟨τ, q, hq, hcert, rfl⟩
    rcases (certifies_iff hm hu0 hK hm0 hg).1 hcert with ⟨h, -, -⟩ | ⟨-, -, hτ⟩
    · linarith
    · have a1 : 1 / 2 * α * gbar ^ 2 ≤ 1 / 2 * α * τ ^ 2 := by gcongr
      have a2 := mul_le_mul_of_nonneg_left hq hc.le
      rw [mul_one_div] at a2
      unfold Laudit Dliq loss; linarith
end link

variable {D0 c m γ σ cF p Δ : ℝ}

theorem pstar2_mem (hD : 0 < D0) (hc : 0 < c) (hm : 1 < m) : pstar2 D0 c m ∈ Ioo (0 : ℝ) 1 := by
  have : 0 < c / m := by positivity
  exact ⟨by unfold pstar2; positivity, by unfold pstar2; rw [div_lt_one (by positivity)]; linarith⟩

lemma Lfba_pos (hγ : 0 < γ) (hσ : 0 < σ) (hcF : 0 ≤ cF) (hΔ : 0 < Δ) : 0 < Lfba γ σ cF Δ := by
  unfold Lfba; positivity

lemma div_sq_lt_iff (hD : 0 < D0) (hp : 0 < p) {L : ℝ} (hL : 0 < L) :
    D0 / p ^ 2 < L ↔ D0 / L < p ^ 2 := by
  rw [div_lt_iff₀ (by positivity), div_lt_iff₀ hL, mul_comm]

lemma lt_div_sq_iff (hD : 0 < D0) (hp : 0 < p) {L : ℝ} (hL : 0 < L) :
    L < D0 / p ^ 2 ↔ p ^ 2 < D0 / L := by
  rw [lt_div_iff₀ (by positivity), lt_div_iff₀ hL, mul_comm]

/-- **`thm:constructive_frontier` (i), threshold and exact gain.** (B) strictly dominates (A) iff
`p² < p*²`, and the gain is `D_0(p⁻² - 1) - c/m`. -/
theorem frontier_i (hD : 0 < D0) (hc : 0 < c) (hm : 1 < m) (hp : 0 < p) :
    (Laudit D0 c m < Lzero D0 p ↔ p ^ 2 < pstar2 D0 c m) ∧
    Lzero D0 p - Laudit D0 c m = D0 * ((p ^ 2)⁻¹ - 1) - c / m := by
  have hm0 : 0 < m := by linarith
  have : 0 < c / m := by positivity
  refine ⟨lt_div_sq_iff (L := D0 + c / m) hD hp (by positivity), ?_⟩
  unfold Lzero Laudit; rw [div_eq_mul_inv]; ring

/-- **(i), pod-count threshold.** In leading diffusive order, i.e. for `p² = c_p/M` exactly,
`p² < p*²` iff `M > M* = c_p (1 + c/(m D_0))`. -/
theorem frontier_i_pod_threshold (hD : 0 < D0) (hc : 0 < c) (hm : 1 < m) {cp M : ℝ}
    (hcp : 0 < cp) (hM : 0 < M) (hpM : p ^ 2 = cp / M) :
    p ^ 2 < pstar2 D0 c m ↔ cp * (1 + c / (m * D0)) < M := by
  have hm0 : 0 < m := by linarith
  have h1 : 0 < c / m := by positivity
  have e : cp * (1 + c / (m * D0)) = cp * (D0 + c / m) / D0 := by field_simp
  rw [hpM, pstar2, e, div_lt_div_iff₀ hM (by positivity), div_lt_iff₀ hD, mul_comm D0 M]

/-- **(i), `Θ(M)` gain.** If `M p_M² → c_p > 0` (the diffusive law), the gain is `Θ(M)`; more
precisely `gain/M → D_0/c_p`. -/
theorem frontier_i_gain_theta (hD : 0 < D0) {cp : ℝ} (hcp : 0 < cp) {P : ℕ → ℝ}
    (hlim : Tendsto (fun M : ℕ => (M : ℝ) * P M ^ 2) atTop (𝓝 cp)) :
    Tendsto (fun M : ℕ => (Lzero D0 (P M) - Laudit D0 c m) / M) atTop (𝓝 (D0 / cp)) ∧
    (fun M : ℕ => Lzero D0 (P M) - Laudit D0 c m) =Θ[atTop] (fun M : ℕ => (M : ℝ)) := by
  have hM := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 : Tendsto (fun M : ℕ => D0 / ((M : ℝ) * P M ^ 2) - Laudit D0 c m / M) atTop
      (𝓝 (D0 / cp - 0)) :=
    (tendsto_const_nhds.div hlim hcp.ne').sub (hM.const_div_atTop _)
  have h2 : Tendsto (fun M : ℕ => (Lzero D0 (P M) - Laudit D0 c m) / M) atTop (𝓝 (D0 / cp)) := by
    rw [sub_zero] at h1
    refine h1.congr fun M => ?_
    unfold Lzero; rw [sub_div, div_div, mul_comm]
  refine ⟨h2, ?_⟩
  have h3 := h2.inv₀ (by positivity : D0 / cp ≠ 0)
  simp only [inv_div] at h3
  exact Asymptotics.isTheta_of_div_tendsto_nhds_ne_zero h3 (by positivity)

/-- **`thm:constructive_frontier` (ii).** Strict three-way partition, `Δ_BC*` form and the unique
triple-indifference junction. "Uniquely achieves `L*`" is: strictly below both other costs. -/
theorem frontier_ii (hD : 0 < D0) (hc : 0 < c) (hm : 1 < m) (hγ : 0 < γ) (hσ : 0 < σ)
    (hcF : 0 ≤ cF) (hp : 0 < p) (hΔ : 0 < Δ) :
    ((Lzero D0 p < Laudit D0 c m ∧ Lzero D0 p < Lfba γ σ cF Δ) ↔
        max (pstar2 D0 c m) (pfba2 D0 γ σ cF Δ) < p ^ 2) ∧
    ((Laudit D0 c m < Lzero D0 p ∧ Laudit D0 c m < Lfba γ σ cF Δ) ↔
        p ^ 2 < pstar2 D0 c m ∧ Laudit D0 c m < Lfba γ σ cF Δ) ∧
    (Laudit D0 c m < Lfba γ σ cF Δ ↔ ΔBC D0 c m γ σ cF < Δ) ∧
    ((Lfba γ σ cF Δ < Laudit D0 c m ∧ Lfba γ σ cF Δ < Lzero D0 p) ↔
        Lfba γ σ cF Δ < Laudit D0 c m ∧ p ^ 2 < pfba2 D0 γ σ cF Δ) ∧
    ((Lzero D0 p = Laudit D0 c m ∧ Laudit D0 c m = Lfba γ σ cF Δ) ↔
        Lfba γ σ cF Δ = D0 + c / m ∧ p ^ 2 = pstar2 D0 c m) := by
  have hm0 : 0 < m := by linarith
  have hcm : 0 < c / m := by positivity
  have hA : 0 < Laudit D0 c m := by unfold Laudit; positivity
  have hF := Lfba_pos hγ hσ hcF hΔ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [max_lt_iff]
    exact and_congr (div_sq_lt_iff hD hp hA) (div_sq_lt_iff hD hp hF)
  · exact and_congr_left fun _ => lt_div_sq_iff hD hp hA
  · unfold Laudit Lfba ΔBC
    rw [div_mul_eq_mul_div (2 : ℝ), div_lt_iff₀ (by positivity : 0 < γ * σ ^ 2)]
    constructor <;> intro h <;> nlinarith
  · exact and_congr_right fun _ => lt_div_sq_iff hD hp hF
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2.symm, ?_⟩
      have h1' : D0 / p ^ 2 = D0 + c / m := h1
      rw [div_eq_iff (by positivity)] at h1'
      unfold pstar2; rw [eq_div_iff (by positivity)]; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1.symm⟩
      unfold Lzero Laudit pstar2 at *
      rw [h2]; field_simp

/-- The junction, when it exists, is a single point `(p, Δ)`. (Existence at a feasible positive `Δ`
needs `c_FBA < L_audit` and `Δ_BC* ≥ Δ_min`; the paper does not say this.) -/
theorem frontier_ii_junction_unique (hD : 0 < D0) (hc : 0 < c) (hm : 1 < m) (hγ : 0 < γ)
    (hσ : 0 < σ) {p' Δ' : ℝ} (hp : 0 < p) (hp' : 0 < p')
    (h : Lfba γ σ cF Δ = D0 + c / m ∧ p ^ 2 = pstar2 D0 c m)
    (h' : Lfba γ σ cF Δ' = D0 + c / m ∧ p' ^ 2 = pstar2 D0 c m) : p = p' ∧ Δ = Δ' := by
  refine ⟨(sq_eq_sq₀ hp.le hp'.le).1 (h.2.trans h'.2.symm), ?_⟩
  have := h.1.trans h'.1.symm
  unfold Lfba at this
  have hk : 0 < 1 / 2 * γ * σ ^ 2 := by positivity
  exact mul_left_cancel₀ hk.ne' (by linarith)

/-- **(iii), uniform bound.** The frontier never exceeds `min(L_audit, L_FBA(Δ))`, and its infimum
over feasible `Δ ≥ Δ_min` is at most `min(D_0 + c/m, L_FBA(Δ_min))`, a constant free of the atom
(hence of the pod count). -/
theorem frontier_iii_bound (hD : 0 < D0) (hc : 0 < c) (hm : 1 < m) (hγ : 0 < γ)
    (hσ : 0 < σ) (hcF : 0 ≤ cF) {Δmin : ℝ} (hΔ : 0 < Δmin) (p : ℝ) :
    (∀ Δ, Lstar D0 c m γ σ cF p Δ ≤ min (D0 + c / m) (Lfba γ σ cF Δ)) ∧
    ⨅ Δ : Ici Δmin, Lstar D0 c m γ σ cF p Δ ≤ min (D0 + c / m) (Lfba γ σ cF Δmin) := by
  have h1 : ∀ Δ, Lstar D0 c m γ σ cF p Δ ≤ min (D0 + c / m) (Lfba γ σ cF Δ) :=
    fun Δ => min_le_right _ _
  refine ⟨h1, ?_⟩
  refine (ciInf_le ?_ (⟨Δmin, self_mem_Ici⟩ : Ici Δmin)).trans (h1 _)
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨Δ, hΔ'⟩, rfl⟩
  have hcm : 0 < c / m := by positivity
  refine le_min (by unfold Lzero; positivity) (le_min (by unfold Laudit; positivity) ?_)
  exact (Lfba_pos hγ hσ hcF (hΔ.trans_le hΔ')).le

/-- **(iii), comparative statics.** With `p² = c_p/M`: raising `M` or `m` preserves (B)-over-(A);
raising `m` strictly lowers `Δ_BC*`; raising `c` preserves the failure of (B) against (A) and
against (C) (region (B) shrinks); raising `Δ` strictly raises `L_FBA`, so region (C) shrinks. -/
theorem frontier_iii_statics (hD : 0 < D0) (hc : 0 < c) (hm : 1 < m) (hγ : 0 < γ)
    (hσ : 0 < σ) :
    (∀ cp M M' : ℝ, 0 < cp → 0 < M → M ≤ M' → cp / M < pstar2 D0 c m →
        cp / M' < pstar2 D0 c m) ∧
    (∀ m', m < m' → pstar2 D0 c m < pstar2 D0 c m' ∧
        ΔBC D0 c m' γ σ cF < ΔBC D0 c m γ σ cF) ∧
    (∀ c', c < c' → pstar2 D0 c' m < pstar2 D0 c m ∧
        ΔBC D0 c m γ σ cF < ΔBC D0 c' m γ σ cF) ∧
    (∀ Δ Δ', Δ < Δ' → Lfba γ σ cF Δ < Lfba γ σ cF Δ') := by
  have hm0 : 0 < m := by linarith
  have hcm : 0 < c / m := by positivity
  have hk : 0 < 2 / (γ * σ ^ 2) := by positivity
  refine ⟨fun cp M M' hcp hM hMM h => ?_, fun m' hmm => ?_, fun c' hcc => ?_, fun Δ Δ' h => ?_⟩
  · exact (div_le_div_of_nonneg_left hcp.le hM hMM).trans_lt h
  · have h1 : c / m' < c / m := div_lt_div_of_pos_left hc hm0 hmm
    have h2 : 0 < c / m' := div_pos hc (hm0.trans hmm)
    refine ⟨div_lt_div_of_pos_left hD (by linarith) (by linarith), ?_⟩
    unfold ΔBC
    exact mul_lt_mul_of_pos_left (by linarith) hk
  · have h1 : c / m < c' / m := div_lt_div_of_pos_right hcc hm0
    refine ⟨div_lt_div_of_pos_left hD (by linarith) (by linarith), ?_⟩
    unfold ΔBC
    exact mul_lt_mul_of_pos_left (by linarith) hk
  · unfold Lfba
    have : 0 < 1 / 2 * γ * σ ^ 2 := by positivity
    linarith [mul_lt_mul_of_pos_left h this]

end V77Frontier
