import PublicationRevision54b
import PublicationRevision6
import PublicationRevision15
import PublicationRevision19
import PublicationRevision49
import CurrentProofs.Paper1EquilibriumCut

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Paper1Revision54

open Paper1Revision42 Paper1Revision49

/-! ## The group's problem against a fixed test -/

noncomputable def groupCost (P : ℝ → ℝ) (k L δ0 c N : ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  k * (δ0 - δ) ^ 2 + L * P (c * N * δ ^ n)

def IsOptimalDistance (P : ℝ → ℝ) (k L δ0 c N : ℝ) (n : ℕ) (δ : ℝ) : Prop :=
  δ ∈ Icc 0 δ0 ∧ ∀ δ' ∈ Icc 0 δ0, groupCost P k L δ0 c N n δ ≤ groupCost P k L δ0 c N n δ'

theorem exists_optimal {P : ℝ → ℝ} (hP : Continuous P) (k L δ0 c N : ℝ) (n : ℕ)
    (hδ0 : 0 ≤ δ0) : ∃ δ, IsOptimalDistance P k L δ0 c N n δ := by
  have hcont : Continuous (groupCost P k L δ0 c N n) := by
    unfold groupCost; fun_prop
  obtain ⟨δ, hδ, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hδ0) hcont.continuousOn
  exact ⟨δ, hδ, fun δ' hδ' => hmin hδ'⟩

theorem groupCost_zero {P : ℝ → ℝ} {k L δ0 c N : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    groupCost P k L δ0 c N n 0 = k * δ0 ^ 2 + L * P 0 := by
  simp [groupCost, zero_pow (by omega : n ≠ 0)]

theorem optimal_pos {P : ℝ → ℝ} {α k L δ0 c N : ℝ} {n : ℕ} (hn : 3 ≤ n) (hk : 0 < k)
    (hδ0 : 0 < δ0) (hL : 0 ≤ L) (hc : 0 ≤ c) (hN : 0 ≤ N) (hP0 : P 0 = α)
    (hpin : ∀ J, 0 ≤ J → P J - α ≤ Real.sqrt (J / 2)) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N n δ) : 0 < δ := by
  rcases hopt.1.1.lt_or_eq with h | h
  · exact h
  exfalso
  set M := L ^ 2 * c * N / 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have hK : 0 < k ^ 2 * δ0 ^ 2 := by positivity
  set ε := min (min δ0 1) (k ^ 2 * δ0 ^ 2 / (M + 1)) with hε
  have hεpos : 0 < ε := lt_min (lt_min hδ0 one_pos) (by positivity)
  have hεδ0 : ε ≤ δ0 := (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hεK : ε ≤ k ^ 2 * δ0 ^ 2 / (M + 1) := min_le_right _ _
  have hcmp := hopt.2 ε ⟨hεpos.le, hεδ0⟩
  rw [← h, groupCost_zero (by omega), hP0] at hcmp
  unfold groupCost at hcmp
  have hJ : 0 ≤ c * N * ε ^ n := by positivity
  have hpinε := hpin _ hJ
  have h1 : k * δ0 * ε ≤ L * Real.sqrt (c * N * ε ^ n / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hpinε hL,
      mul_nonneg hk.le (mul_nonneg hεpos.le (sub_nonneg.mpr hεδ0))]
  have h2 : (k * δ0 * ε) ^ 2 ≤ L ^ 2 * (c * N * ε ^ n / 2) := by
    have h0 : 0 ≤ k * δ0 * ε := by positivity
    have := pow_le_pow_left₀ h0 h1 2
    have e : (L * Real.sqrt (c * N * ε ^ n / 2)) ^ 2 = L ^ 2 * (c * N * ε ^ n / 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [e] at this
    exact this
  have h3 : ε ^ n ≤ ε ^ 3 := pow_le_pow_of_le_one hεpos.le hε1 hn
  have h4 : k ^ 2 * δ0 ^ 2 * ε ^ 2 ≤ M * ε * ε ^ 2 := by
    have hcN : 0 ≤ L ^ 2 * (c * N) := by positivity
    have h3' : L ^ 2 * (c * N * ε ^ n / 2) ≤ L ^ 2 * (c * N * ε ^ 3 / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left h3 hcN]
    calc k ^ 2 * δ0 ^ 2 * ε ^ 2 = (k * δ0 * ε) ^ 2 := by ring
      _ ≤ L ^ 2 * (c * N * ε ^ n / 2) := h2
      _ ≤ L ^ 2 * (c * N * ε ^ 3 / 2) := h3'
      _ = M * ε * ε ^ 2 := by rw [hM]; ring
  have h5 : k ^ 2 * δ0 ^ 2 ≤ M * ε := by
    have hε2 : 0 < ε ^ 2 := by positivity
    nlinarith
  have h6 : M * ε < k ^ 2 * δ0 ^ 2 := by
    calc M * ε ≤ M * (k ^ 2 * δ0 ^ 2 / (M + 1)) := mul_le_mul_of_nonneg_left hεK hM0
      _ < k ^ 2 * δ0 ^ 2 := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
  linarith

theorem optimal_lower {P : ℝ → ℝ} {α k L δ0 c N : ℝ} {n : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hδ0 : 0 < δ0) (hL : 0 ≤ L) (hc : 0 ≤ c) (hN : 0 ≤ N) (hge : ∀ J, α ≤ P J)
    (hpin : ∀ J, 0 ≤ J → P J - α ≤ Real.sqrt (J / 2)) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N n δ) (hδ : 0 < δ) (h3 : 3 * δ ≤ δ0) :
    2 * k ^ 2 * δ0 ^ 2 ≤ δ ^ (n - 2) * (L ^ 2 * c * N * 2 ^ n) := by
  have hcmp := hopt.2 (2 * δ) ⟨by linarith, by linarith⟩
  unfold groupCost at hcmp
  have hdbl := Paper1Revision6.compare_double k δ0 δ hk.le hδ.le h3
  have hJ2 : 0 ≤ c * N * (2 * δ) ^ n := by positivity
  have hp := hpin _ hJ2
  have hg := hge (c * N * δ ^ n)
  have h : k * δ0 * δ ≤ L * Real.sqrt (c * N * (2 * δ) ^ n / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hp hL, mul_le_mul_of_nonneg_left hg hL]
  exact Paper1Revision6.paradox_lower L c N k δ0 δ n hn hL hc hN hδ hk.le hδ0.le h

theorem optimal_upper {P : ℝ → ℝ} {α β Jbar k L δ0 c N : ℝ} {n : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hδ0 : 0 < δ0) (hL : 0 ≤ L) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hN : 0 ≤ N) (hP0 : P 0 = α)
    (henv : ∀ J, 0 ≤ J → β * min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β * Real.sqrt Jbar) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N n δ) (hδ : 0 < δ) :
    c * N * δ ^ n < Jbar ∧ δ ^ (n - 2) * (L ^ 2 * β ^ 2 * c * N) ≤ 4 * k ^ 2 * δ0 ^ 2 := by
  have hcmp := hopt.2 0 ⟨le_rfl, hδ0.le⟩
  rw [groupCost_zero (by omega), hP0] at hcmp
  unfold groupCost at hcmp
  have hcz := Paper1Revision6.compare_zero k δ0 δ hk.le hδ.le hopt.1.2
  simp only [sub_zero] at hcz
  have hJ0 : 0 ≤ c * N * δ ^ n := by positivity
  have hgain : L * (P (c * N * δ ^ n) - α) ≤ k * δ0 ^ 2 - k * (δ0 - δ) ^ 2 := by nlinarith
  have hJlt : c * N * δ ^ n < Jbar := by
    by_contra hcon
    push Not at hcon
    have hmin : min (Real.sqrt (c * N * δ ^ n)) (Real.sqrt Jbar) = Real.sqrt Jbar :=
      min_eq_right (Real.sqrt_le_sqrt hcon)
    have he := henv _ hJ0
    rw [hmin] at he
    have h1 : L * (β * Real.sqrt Jbar) ≤ L * (P (c * N * δ ^ n) - α) :=
      mul_le_mul_of_nonneg_left he hL
    nlinarith [hcz.2]
  have hmin : min (Real.sqrt (c * N * δ ^ n)) (Real.sqrt Jbar) = Real.sqrt (c * N * δ ^ n) :=
    min_eq_left (Real.sqrt_le_sqrt hJlt.le)
  have he := henv _ hJ0
  rw [hmin] at he
  have h : L * β * Real.sqrt (c * N * δ ^ n) ≤ 2 * k * δ0 * δ := by
    have h1 := mul_le_mul_of_nonneg_left he hL
    nlinarith [hcz.1]
  exact ⟨hJlt, Paper1Revision6.paradox_upper L β c N k δ0 δ n hn hL hβ hc hN hδ hk.le hδ0.le h⟩

/-! ## The Gaussian one-sided test -/

noncomputable def beta1 (α : ℝ) : ℝ := Real.sqrt 2 * stdPDF (zq α)

noncomputable def Jbar1 (α : ℝ) : ℝ := zq α ^ 2 / 2

theorem beta1_pos (α : ℝ) : 0 < beta1 α := by
  have := stdPDF_pos (zq α); unfold beta1; positivity

theorem beta1_mul_sqrt_Jbar1 {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) :
    beta1 α * Real.sqrt (Jbar1 α) = zq α * stdPDF (zq α) := by
  have hz : 0 < zq α := zq_pos h0 h1
  have hbar : Real.sqrt 2 * Real.sqrt (zq α ^ 2 / 2) = zq α := by
    rw [← Real.sqrt_mul (by norm_num), show 2 * (zq α ^ 2 / 2) = zq α ^ 2 by ring,
      Real.sqrt_sq hz.le]
  calc beta1 α * Real.sqrt (Jbar1 α)
      = stdPDF (zq α) * (Real.sqrt 2 * Real.sqrt (zq α ^ 2 / 2)) := by
        unfold beta1 Jbar1; ring
    _ = zq α * stdPDF (zq α) := by rw [hbar]; ring

theorem paradox_oneSided {α k L δ0 c N : ℝ} {n : ℕ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hn : 3 ≤ n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N) :
    (∃ δ, IsOptimalDistance (Pd1 α) k L δ0 c N n δ) ∧
    ∀ δ, IsOptimalDistance (Pd1 α) k L δ0 c N n δ →
      0 < δ ∧
      (3 * δ ≤ δ0 → 2 * k ^ 2 * δ0 ^ 2 / (2 ^ n * L ^ 2 * c * N) ≤ δ ^ (n - 2)) ∧
      (k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α) →
        c * N * δ ^ n < Jbar1 α ∧
        δ ^ (n - 2) ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * c * N)) := by
  have hα1' : α < 1 := by linarith
  refine ⟨exists_optimal (continuous_Pd1 α) k L δ0 c N n hδ0.le, fun δ hopt => ?_⟩
  have hpin : ∀ J, 0 ≤ J → Pd1 α J - α ≤ Real.sqrt (J / 2) :=
    fun J _ => oneSided_pinsker hα0 hα1' J
  have hpos := optimal_pos hn hk hδ0 hL.le hc.le hN.le (Pd1_zero hα0 hα1') hpin hopt
  refine ⟨hpos, fun h3 => ?_, fun hst => ?_⟩
  · have hlow := optimal_lower (by omega) hk hδ0 hL.le hc.le hN.le (Pd1_ge hα0 hα1') hpin hopt
      hpos h3
    rw [div_le_iff₀ (by positivity)]
    calc 2 * k ^ 2 * δ0 ^ 2 ≤ δ ^ (n - 2) * (L ^ 2 * c * N * 2 ^ n) := hlow
      _ = δ ^ (n - 2) * (2 ^ n * L ^ 2 * c * N) := by ring
  · have henv : ∀ J, 0 ≤ J → beta1 α * min (Real.sqrt J) (Real.sqrt (Jbar1 α)) ≤ Pd1 α J - α :=
      fun J _ => oneSided_power_envelope hα0 hα1 J
    have hup := optimal_upper (by omega) hk hδ0 hL.le (beta1_pos α).le hc.le hN.le
      (Pd1_zero hα0 hα1') henv hst hopt hpos
    refine ⟨hup.1, ?_⟩
    rw [le_div_iff₀ (by have := beta1_pos α; positivity)]
    exact hup.2

/-! ## The two-sided test -/

theorem paradox_twoSided {α k L δ0 c N : ℝ} {n : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hn : 3 ≤ n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N) :
    (∃ δ, IsOptimalDistance (Pd2 α) k L δ0 c N n δ) ∧
    ∀ δ, IsOptimalDistance (Pd2 α) k L δ0 c N n δ →
      0 < δ ∧
      (3 * δ ≤ δ0 → 2 * k ^ 2 * δ0 ^ 2 / (2 ^ n * L ^ 2 * c * N) ≤ δ ^ (n - 2)) ∧
      (k * δ0 ^ 2 < L * beta2 α * Jbar2 α →
        δ ^ (n - 1) ≤ 2 * k * δ0 / (L * beta2 α * c * N)) := by
  refine ⟨exists_optimal (continuous_Pd2 α) k L δ0 c N n hδ0.le, fun δ hopt => ?_⟩
  have hpin : ∀ J, 0 ≤ J → Pd2 α J - α ≤ Real.sqrt (J / 2) :=
    fun J _ => twoSided_pinsker hα0 hα1 J
  have hpos := optimal_pos hn hk hδ0 hL.le hc.le hN.le (Pd2_zero hα0 hα1) hpin hopt
  refine ⟨hpos, fun h3 => ?_, fun hst => ?_⟩
  · have hlow := optimal_lower (by omega) hk hδ0 hL.le hc.le hN.le (Pd2_ge hα0 hα1) hpin hopt
      hpos h3
    rw [div_le_iff₀ (by positivity)]
    calc 2 * k ^ 2 * δ0 ^ 2 ≤ δ ^ (n - 2) * (L ^ 2 * c * N * 2 ^ n) := hlow
      _ = δ ^ (n - 2) * (2 ^ n * L ^ 2 * c * N) := by ring
  · have hcmp := hopt.2 0 ⟨le_rfl, hδ0.le⟩
    rw [groupCost_zero (by omega)] at hcmp
    unfold groupCost at hcmp
    exact CurrentMM.p1_twosided_crowding (Pd2 α) k δ0 L (beta2 α) (Jbar2 α) c N α δ n
      (by omega) hk hδ0 hL (beta2_pos hα0 hα1) hc hN hpos.le (Pd2_zero hα0 hα1)
      (fun J hJ => twoSided_power_envelope hα0 hα1 hJ) hst hcmp


/-! ## Divergence and detection at the optimal distance -/

theorem paradox_oneSided_divergence {α k L δ0 c N : ℝ} {n : ℕ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hn : 3 ≤ n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N)
    (hst : k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α)) {δ : ℝ}
    (hopt : IsOptimalDistance (Pd1 α) k L δ0 c N n δ) :
    c * N * δ ^ n ≤ (2 * k * δ0 / (L * beta1 α)) ^ 2 * δ0 ^ 2 ∧
    α ≤ Pd1 α (c * N * δ ^ n) ∧ Pd1 α (c * N * δ ^ n) - α ≤ Real.sqrt (c * N * δ ^ n / 2) := by
  obtain ⟨hpos, -, hup⟩ := (paradox_oneSided hα0 hα1 hn hk hδ0 hL hc hN).2 δ hopt
  have hb := beta1_pos α
  have hB : (2 * k * δ0 / (L * beta1 α)) ^ 2 / (c * N) =
      4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * c * N) := by
    field_simp; ring
  refine ⟨Paper1Revision15.divergence_collapse_general c N δ δ0 _ n (by omega) hc hN hpos.le
    hopt.1.2 hδ0.le (by positivity) (by rw [hB]; exact (hup hst).2), Pd1_ge hα0 (by linarith) _,
    oneSided_pinsker hα0 (by linarith) _⟩

theorem paradox_oneSided_n4 {α k L δ0 c N : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c) (hN : 0 < N)
    (hst : k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α)) {δ : ℝ}
    (hopt : IsOptimalDistance (Pd1 α) k L δ0 c N 4 δ) :
    δ ^ 2 ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * c * N) ∧
    c * N * δ ^ 4 ≤ 16 * k ^ 4 * δ0 ^ 4 / (L ^ 4 * beta1 α ^ 4 * c * N) ∧
    Pd1 α (c * N * δ ^ 4) - α ≤
      2 * Real.sqrt 2 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * Real.sqrt (c * N)) := by
  obtain ⟨-, -, hup⟩ := (paradox_oneSided hα0 hα1 (le_refl _ |>.trans' (by norm_num)) hk hδ0 hL hc
    hN).2 δ hopt
  have h2 : δ ^ 2 ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * c * N) := by
    simpa using (hup hst).2
  have hJ := Paper1Revision19.crowding_divergence_bound c N δ k δ0 L (beta1 α) hc hN hL
    (beta1_pos α) h2
  have htv := Paper1Revision19.tv_bound_from_divergence c N (c * N * δ ^ 4) k δ0 L (beta1 α) hc hN
    hL (beta1_pos α) hJ
  exact ⟨h2, hJ, (oneSided_pinsker hα0 (by linarith) _).trans htv⟩

/-! ## Tag decoupling (Theorem `n:paradox`(iv)) -/

theorem tag_decoupling {π k L δ0 c N : ℝ} {n : ℕ} (hk : 0 < k) (hL : 0 ≤ L) (hδ0 : 0 ≤ δ0)
    (δ : ℝ) : IsOptimalDistance (fun _ => π) k L δ0 c N n δ ↔ δ = δ0 := by
  constructor
  · rintro ⟨_, h⟩
    have h1 := h δ0 ⟨hδ0, le_rfl⟩
    unfold groupCost at h1
    have h2 := Paper1Revision15.tagging_decoupling k δ0 δ π L hk.le hL
    exact Paper1Revision15.supervisor_no_test_unique k δ0 δ hk (by linarith)
  · rintro rfl
    refine ⟨⟨hδ0, le_rfl⟩, fun δ' _ => ?_⟩
    unfold groupCost
    exact Paper1Revision15.tagging_decoupling k δ δ' π L hk.le hL

/-! ## Asymptotics (Theorem `n:paradox`(iii)) -/

theorem paradox_oneSided_asymptotics {α k L δ0 c : ℝ} {n : ℕ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hn : 3 ≤ n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c)
    (hst : k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α)) (δ : ℕ → ℝ)
    (hδ : ∀ N : ℕ, IsOptimalDistance (Pd1 α) k L δ0 c N n (δ N)) :
    Tendsto δ atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => c * N * δ N ^ n) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => Pd1 α (c * N * δ N ^ n)) atTop (𝓝 α) ∧
    Tendsto (fun N : ℕ => k * (δ0 - δ N) ^ 2) atTop (𝓝 (k * δ0 ^ 2)) ∧
    (∀ᶠ N : ℕ in atTop, 2 * k ^ 2 * δ0 ^ 2 / (2 ^ n * L ^ 2 * c) / N ≤ δ N ^ (n - 2) ∧
        δ N ^ (n - 2) ≤ 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * c) / N) := by
  have hb := beta1_pos α
  set B := 4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * beta1 α ^ 2 * c) with hBdef
  have hBpos : 0 < B := by positivity
  have hup : ∀ N : ℕ, 1 ≤ N → δ N ^ (n - 2) ≤ B / N := fun N hN => by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have := (((paradox_oneSided hα0 hα1 hn hk hδ0 hL hc hN').2 (δ N) (hδ N)).2.2 hst).2
    rw [hBdef, div_div]; exact this
  have hpos : ∀ N : ℕ, 1 ≤ N → 0 < δ N := fun N hN => by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    exact ((paradox_oneSided hα0 hα1 hn hk hδ0 hL hc hN').2 (δ N) (hδ N)).1
  have hm : 1 ≤ n - 2 := by omega
  -- δ → 0
  have hlim : Tendsto δ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (B / ε ^ (n - 2))
    refine ⟨N0 + 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hNgt : B / ε ^ (n - 2) < N := by
      have : (N0 : ℝ) ≤ N := by exact_mod_cast (show N0 ≤ N by omega)
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ N).1.1]
    by_contra hcon
    push Not at hcon
    have h1 : ε ^ (n - 2) ≤ δ N ^ (n - 2) := pow_le_pow_left₀ hε.le hcon _
    have h2 := hup N hN1
    have hεm : 0 < ε ^ (n - 2) := by positivity
    have h3 : B / N < ε ^ (n - 2) := by
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hεm] at hNgt
      linarith
    linarith
  -- J* ≤ c B δ²
  have hJle : ∀ N : ℕ, 1 ≤ N → c * N * δ N ^ n ≤ c * B * δ N ^ 2 := fun N hN => by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have e : δ N ^ n = δ N ^ (n - 2) * δ N ^ 2 := by rw [← pow_add]; congr 1; omega
    have h2 := hup N hN
    have h3 : (N : ℝ) * δ N ^ (n - 2) ≤ B := by
      rw [le_div_iff₀ hNpos] at h2; linarith
    rw [e]
    have hδ2 : 0 ≤ δ N ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h3 (mul_nonneg hc.le hδ2)]
  have hJlim : Tendsto (fun N : ℕ => c * N * δ N ^ n) atTop (𝓝 0) := by
    have hu : Tendsto (fun N : ℕ => c * B * δ N ^ 2) atTop (𝓝 0) := by
      have := (hlim.pow 2).const_mul (c * B)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_ hu
    · have := (hδ N).1.1; positivity
    · filter_upwards [eventually_ge_atTop 1] with N hN
      exact hJle N hN
  refine ⟨hlim, hJlim, ?_, ?_, ?_⟩
  · have hupper : Tendsto (fun N : ℕ => α + Real.sqrt (c * N * δ N ^ n / 2)) atTop (𝓝 α) := by
      have := ((hJlim.div_const 2).sqrt).const_add α
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun N => Pd1_ge hα0 (by linarith) _)
      (fun N => by have := oneSided_pinsker hα0 (by linarith) (c * N * δ N ^ n); linarith)
  · have := ((tendsto_const_nhds (x := δ0)).sub hlim).pow 2 |>.const_mul k
    simpa using this
  · have hsmall : ∀ᶠ N : ℕ in atTop, δ N < δ0 / 3 :=
      hlim.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hsmall, eventually_ge_atTop 1] with N hsm hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h := ((paradox_oneSided hα0 hα1 hn hk hδ0 hL hc hN').2 (δ N) (hδ N))
    refine ⟨?_, hup N hN⟩
    rw [div_div]
    exact h.2.1 (by linarith)

/-! ## Proposition `prop:endogenous_supervisor`: the detection probability as the rejection
probability of the actual tests -/

noncomputable def P1meas (α s : ℝ) : ℝ := (gaussianReal s 1).real (Ioi (zq α))

theorem P1meas_eq : P1meas = P1 := by
  funext α s; exact oneSided_power α s

noncomputable def P2meas (α s : ℝ) : ℝ :=
  (gaussianReal s 1).real (Ioi (zq (α / 2))) + (gaussianReal s 1).real (Iio (-zq (α / 2)))

theorem P2meas_eq : P2meas = P2 := by
  funext α s
  unfold P2meas P2 T2
  rw [gaussianReal_real_Ioi, gaussianReal_real_Iio]
  ring_nf

theorem P2meas_reject {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (s : ℝ) :
    P2meas α s = (gaussianReal s 1).real {x : ℝ | zq (α / 2) < |x|} := by
  rw [P2meas_eq, twoSided_power h0 h1]

theorem P1meas_mostPowerful {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {s : ℝ} (hs : 0 ≤ s) :
    IsGreatest (levelPowers α s) (P1meas α s) := by
  rw [P1meas_eq]; exact isGreatest_levelPowers h0 h1 hs


section Supervisor

variable {αmin αbar k L d₀ c n V cmin : ℝ} {C : ℝ → ℝ}

theorem S11_2_i_oneSided (hαmin : 0 < αmin) (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L)
    (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n) (hstake : k * d₀ ^ 2 < L * (1 - αbar))
    {ε : ℝ} (hε : 0 < ε) :
    (∀ α ∈ Icc αmin αbar, ∀ s, 0 ≤ s → IsGreatest (levelPowers α s) (P1meas α s)) ∧
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d, IsBestResponse (P1meas α) k L d₀ c n N d →
      0 < d ∧ d < d₀ ∧ |d / dstar1 k L d₀ c n N α - 1| < ε ∧
      |info c n N d / Jstar1 k L d₀ c n N α - 1| < ε ∧
      |P1meas α (snr c n N d) - α| < ε ∧ |k * (d₀ - d) ^ 2 - k * d₀ ^ 2| < ε :=
  by
  refine ⟨fun α hα _ hs => P1meas_mostPowerful (hαmin.trans_le hα.1) (by linarith [hα.2]) hs, ?_⟩
  rw [P1meas_eq]
  exact oneSided_crowding_asymptotics hαmin hαbar hk hL hd₀ hc hn hstake hε

theorem S11_2_i_twoSided (hαmin : 0 < αmin) (hαα : αmin ≤ αbar) (hαbar : αbar < 1 / 2)
    (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) {ε : ℝ} (hε : 0 < ε) :
    (∀ α ∈ Icc αmin αbar, ∀ s,
      P2meas α s = (gaussianReal s 1).real {x : ℝ | zq (α / 2) < |x|}) ∧
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d, IsBestResponse (P2meas α) k L d₀ c n N d →
      0 < d ∧ d < d₀ ∧
      |d / (2 * k * d₀ / (n * L * c2 α * (c * N))) ^ (1 / (n - 1)) - 1| < ε ∧
      |info c n N d / Jstar2 k L d₀ c n N α - 1| < ε ∧
      |P2meas α (snr c n N d) - α| < ε ∧ |k * (d₀ - d) ^ 2 - k * d₀ ^ 2| < ε :=
  by
  refine ⟨fun α hα s => P2meas_reject (hαmin.trans_le hα.1) (by linarith [hα.2]) s, ?_⟩
  rw [P2meas_eq]
  exact twoSided_crowding_asymptotics hαmin hαα hαbar hk hL hd₀ hc hn hstake hε

theorem S11_2_i_lowStakes {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hk : 0 < k) (hL : 0 < L)
    (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n) (hlow : L * (1 - α) < k * d₀ ^ 2) :
    (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P1meas α) k L d₀ c n N d → d₀ - ε < d) ∧
    (∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P1meas α) k L d₀ c n N d →
      1 - η < P1meas α (snr c n N d)) := by
  rw [P1meas_eq]; exact oneSided_lowStakes hα0 hα1 hk hL hd₀ hc hn hlow

theorem S11_2_ii_commitment (hαmin : 0 < αmin) (hαbar : αbar < 1 / 2) (hk : 0 < k)
    (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n) (hstake : k * d₀ ^ 2 < L * (1 - αbar))
    (hV : 0 ≤ V) (hcmin : 0 < cmin) (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0) :
    ∀ᶠ N : ℕ in atTop, ∀ sel : ℝ → ℝ,
      (∀ α ∈ insert 0 (Icc αmin αbar), IsTraderBR P1meas k L d₀ c n N α (sel α)) →
      ∀ α ∈ insert 0 (Icc αmin αbar),
        (IsMaxOn (fun a => supPay P1meas V C c n N a (sel a)) (insert 0 (Icc αmin αbar)) α ↔
          α = 0) := by
  rw [P1meas_eq]
  exact gaussian_commitment_selects_zero hαmin hαbar hk hL hd₀ hc hn hstake hV hcmin hC hC0

theorem S11_2_ii_simultaneous_oneSided (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) (hcmin : 0 < cmin)
    (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0)
    (hworth : C αmin < V * (1 - αmin)) (hcheap : ∀ α ∈ Icc αmin αbar, C αmin ≤ C α) :
    ∀ᶠ N : ℕ in atTop,
      (¬ ∃ α ∈ insert 0 (Icc αmin αbar), ∃ d ∈ Icc 0 d₀,
        (∀ α' ∈ insert 0 (Icc αmin αbar),
          supPay P1meas V C c n N α' d ≤ supPay P1meas V C c n N α d) ∧
        (∀ d' ∈ Icc 0 d₀, traderLoss P1meas k L d₀ c n N α d ≤
          traderLoss P1meas k L d₀ c n N α d')) ∧
      (∀ (ι κ : Type) [Fintype ι] [Fintype κ]
        (μ : Mixture ι (insert 0 (Icc αmin αbar))) (ν : Mixture κ (Icc 0 d₀)),
        IsMixedNash (insert 0 (Icc αmin αbar)) P1meas k L d₀ c n V C N μ ν →
        ¬ ∃ α, ∀ i, 0 < μ.w i → μ.pt i = α) ∧
      (∃ (μ : Mixture (Fin 2) (insert 0 (Icc αmin αbar))) (ν : Mixture (Fin 2) (Icc 0 d₀)),
        IsMixedNash (insert 0 (Icc αmin αbar)) P1meas k L d₀ c n V C N μ ν ∧
        μ.pt 0 = 0 ∧ μ.pt 1 = αmin ∧ 0 < μ.w 1 ∧ μ.w 1 < 1 ∧
        0 < ν.w 0 ∧ 0 < ν.w 1 ∧ ν.pt 0 < ν.pt 1) := by
  have hmem : αmin ∈ Icc αmin αbar := ⟨le_rfl, hαα⟩
  have hV : 0 ≤ V := by
    have h1 := hcmin.trans_le (hC αmin hmem)
    by_contra h; push Not at h
    nlinarith
  rw [P1meas_eq]
  filter_upwards [gaussian_no_pure_equilibrium hαmin hαα hαbar hk hL hd₀ hc hn hstake hV hcmin hC
      hC0 hworth,
    oneSided_equilibrium_randomizes hαmin hαα hαbar hk hL hd₀ hc hn hstake hV hcmin hC hC0 hworth,
    oneSided_mixed_equilibrium hαmin hαα hαbar hk hL hd₀ hc hn hstake hcmin hC hC0 hworth hcheap]
    with N h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem S11_2_ii_simultaneous_twoSided (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) (hcmin : 0 < cmin)
    (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0)
    (hworth : C αmin < V * (1 - αmin)) (hcheap : ∀ α ∈ Icc αmin αbar, C αmin ≤ C α) :
    ∀ᶠ N : ℕ in atTop,
      (¬ ∃ α ∈ insert 0 (Icc αmin αbar), ∃ d ∈ Icc 0 d₀,
        (∀ α' ∈ insert 0 (Icc αmin αbar),
          supPay P2meas V C c n N α' d ≤ supPay P2meas V C c n N α d) ∧
        (∀ d' ∈ Icc 0 d₀, traderLoss P2meas k L d₀ c n N α d ≤
          traderLoss P2meas k L d₀ c n N α d')) ∧
      (∀ (ι κ : Type) [Fintype ι] [Fintype κ]
        (μ : Mixture ι (insert 0 (Icc αmin αbar))) (ν : Mixture κ (Icc 0 d₀)),
        IsMixedNash (insert 0 (Icc αmin αbar)) P2meas k L d₀ c n V C N μ ν →
        ¬ ∃ α, ∀ i, 0 < μ.w i → μ.pt i = α) ∧
      (∃ (μ : Mixture (Fin 2) (insert 0 (Icc αmin αbar))) (ν : Mixture (Fin 2) (Icc 0 d₀)),
        IsMixedNash (insert 0 (Icc αmin αbar)) P2meas k L d₀ c n V C N μ ν ∧
        μ.pt 0 = 0 ∧ μ.pt 1 = αmin ∧ 0 < μ.w 1 ∧ μ.w 1 < 1 ∧
        0 < ν.w 0 ∧ 0 < ν.w 1 ∧ ν.pt 0 < ν.pt 1) := by
  rw [P2meas_eq]
  exact twoSided_simultaneous_game hαmin hαα hαbar hk hL hd₀ hc hn hstake hcmin hC hC0 hworth
    hcheap

theorem S11_2_ii_jump_counterexample {c₀ γ : ℝ} (hαmin : 0 < αmin) (hαα : αmin < αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n) (hV : 0 < V)
    (hγ : 0 < γ) (hworth : c₀ + γ < V * (1 - αmin)) :
    ∀ᶠ N : ℕ in atTop, ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
      (μ : Mixture ι (insert 0 (Icc αmin αbar))) (ν : Mixture κ (Icc 0 d₀)),
      ¬ IsMixedNash (insert 0 (Icc αmin αbar)) P2meas k L d₀ c n V
        (jumpCost αmin c₀ γ (V * (1 / stdPDF (zq (αmin / 2))))) N μ ν := by
  rw [P2meas_eq]
  exact twoSided_no_mixed_equilibrium_of_jump hαmin hαα hαbar hk hd₀ hc hn hV hγ hworth

theorem S11_2_i_theMinimizer (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∃ d, IsBestResponse (P1meas α) k L d₀ c n N d ∧
      (∀ d', IsBestResponse (P1meas α) k L d₀ c n N d' → d' = d) ∧
      0 < d ∧ d < d₀ ∧ |d / dstar1 k L d₀ c n N α - 1| < ε ∧
      |info c n N d / Jstar1 k L d₀ c n N α - 1| < ε ∧
      |P1meas α (snr c n N d) - α| < ε ∧ |k * (d₀ - d) ^ 2 - k * d₀ ^ 2| < ε := by
  rw [P1meas_eq]
  exact oneSided_theMinimizer hαmin hαα hαbar hk hL hd₀ hc hn hstake hε

end Supervisor


/-! ## The first-order envelopes of Revision 15 at the Gaussian tests -/

theorem rpow_half_eq_sqrt {d : ℝ} (hd : 0 ≤ d) (m : ℕ) : d ^ ((m : ℝ) / 2) = Real.sqrt (d ^ m) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd]
  congr 1; ring

theorem foc_envelope_oneSided {αmin αbar k L d₀ c : ℝ} {m : ℕ} (hαmin : 0 < αmin)
    (hαα : αmin ≤ αbar) (hαbar : αbar < 1 / 2) (hm : 3 ≤ m) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d,
      IsBestResponse (P1meas α) k L d₀ c (m : ℝ) N d →
      (m : ℝ) * L * beta1 α * Real.sqrt (c * N * d ^ m) ≤ 4 * k * d₀ * d ∧
      d ^ (m - 2) ≤ (4 * k * d₀ / ((m : ℝ) * L * beta1 α)) ^ 2 / (c * N) := by
  rw [P1meas_eq]
  have hF := oneSided_powerFamily hαmin hαbar
  have hzpos : 0 < zq αbar := zq_pos (by linarith) hαbar
  have hm2 : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  filter_upwards [eventually_interior hF (fun α hα => hα.2) hk hL hd₀ hc hm2 hstake,
    uniform_snr_small (n := (m : ℝ)) hF (fun α hα => hα.2) hk.le hL hd₀.le hc (by linarith)
      hstake hzpos,
    eventually_ge_atTop 1] with N hint hsnr hN1 α hα d hbr
  obtain ⟨hd, hdd⟩ := hint α hα d hbr
  have hsz := hsnr α hα d hbr
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hfoc := oneSided_foc hc.le hd hdd hbr
  have hzα : zq αbar ≤ zq α := zq_antitone (hαmin.trans_le hα.1) hα.2 (by linarith)
  have hz : 0 < zq α := hzpos.trans_le hzα
  have hs0 : 0 ≤ snr c m N d := snr_nonneg c m N d
  have hφ : stdPDF (zq α) ≤ stdPDF (snr c m N d - zq α) := stdPDF_le_of_abs_le (by
    rw [abs_of_pos hz, abs_le]; constructor <;> linarith)
  have hA : 0 ≤ Real.sqrt (2 * c * N) * ((m : ℝ) / 2 * d ^ ((m : ℝ) / 2 - 1)) := by positivity
  have h1 : L * stdPDF (zq α) * (Real.sqrt (2 * c * N) * ((m : ℝ) / 2 * d ^ ((m : ℝ) / 2 - 1)))
      ≤ 2 * k * d₀ := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ hL.le) hA
    nlinarith
  have hpow : d ^ ((m : ℝ) / 2 - 1) * d = d ^ ((m : ℝ) / 2) := by
    rw [Real.rpow_sub_one hd.ne']; field_simp
  have hsq : Real.sqrt (2 * c * N) * d ^ ((m : ℝ) / 2) =
      Real.sqrt 2 * Real.sqrt (c * N * d ^ m) := by
    rw [rpow_half_eq_sqrt hd.le, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by norm_num)]
    congr 1; ring
  have h2 : L * stdPDF (zq α) * ((m : ℝ) / 2) * (Real.sqrt 2 * Real.sqrt (c * N * d ^ m)) ≤
      2 * k * d₀ * d := by
    have := mul_le_mul_of_nonneg_right h1 hd.le
    rw [← hsq, ← hpow]
    nlinarith
  have h3 : (m : ℝ) * L * beta1 α * Real.sqrt (c * N * d ^ m) ≤ 4 * k * d₀ * d := by
    unfold beta1; nlinarith
  exact ⟨h3, Paper1Revision15.trader_crowding_envelope L (beta1 α) c N k d₀ d m (by omega) hL
    (beta1_pos α) hc hNpos hd hk.le hd₀.le h3⟩

theorem foc_envelope_twoSided {αmin αbar k L d₀ c : ℝ} {m : ℕ} (hαmin : 0 < αmin)
    (hαα : αmin ≤ αbar) (hαbar : αbar < 1 / 2) (hm : 3 ≤ m) (hk : 0 < k) (hL : 0 < L)
    (hd₀ : 0 < d₀) (hc : 0 < c) (hstake : k * d₀ ^ 2 < L * (1 - αbar)) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d,
      IsBestResponse (P2meas α) k L d₀ c (m : ℝ) N d →
      (m : ℝ) * L * beta2 α * c * N * d ^ (m - 1) ≤ 2 * k * d₀ ∧
      d ^ (m - 1) ≤ (2 * k * d₀ / ((m : ℝ) * L * beta2 α)) / (c * N) := by
  rw [P2meas_eq]
  have hF := twoSided_powerFamily hαmin hαα hαbar
  have hwpos : 0 < zq (αbar / 2) := zq_pos (by linarith) (by linarith)
  have hm2 : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  filter_upwards [eventually_interior hF (fun α hα => hα.2) hk hL hd₀ hc hm2 hstake,
    uniform_snr_small (n := (m : ℝ)) hF (fun α hα => hα.2) hk.le hL hd₀.le hc (by linarith)
      hstake hwpos,
    eventually_ge_atTop 1] with N hint hsnr hN1 α hα d hbr
  obtain ⟨hd, hdd⟩ := hint α hα d hbr
  have hsw := hsnr α hα d hbr
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hα0 : 0 < α := hαmin.trans_le hα.1
  have hα1 : α < 1 := by linarith [hα.2]
  have hfoc := twoSided_foc hc.le hd hdd hbr
  have hwα : zq (αbar / 2) ≤ zq (α / 2) := zq_antitone (by linarith) (by linarith [hα.2])
    (by linarith)
  have hw : 0 < zq (α / 2) := hwpos.trans_le hwα
  have hs0 : 0 ≤ snr c m N d := snr_nonneg c m N d
  have hlow := twoSided_deriv_lower hw hs0 (by linarith)
  have hA : 0 ≤ Real.sqrt (2 * c * N) * ((m : ℝ) / 2 * d ^ ((m : ℝ) / 2 - 1)) := by positivity
  have hβ : beta2 α = 2 * zq (α / 2) * stdPDF (zq (α / 2)) / (1 + 2 * zq (α / 2) ^ 2) := rfl
  have h1 : L * (beta2 α * snr c m N d) *
      (Real.sqrt (2 * c * N) * ((m : ℝ) / 2 * d ^ ((m : ℝ) / 2 - 1))) ≤ 2 * k * d₀ := by
    rw [hβ]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hL.le) hA
    nlinarith
  have hsnr_eq : snr c m N d = Real.sqrt (2 * c * N) * d ^ ((m : ℝ) / 2) := snr_eq N hc.le hd.le
  have hprod : snr c m N d * (Real.sqrt (2 * c * N) * ((m : ℝ) / 2 * d ^ ((m : ℝ) / 2 - 1))) =
      (m : ℝ) * c * N * d ^ (m - 1) := by
    rw [hsnr_eq]
    have hsq : Real.sqrt (2 * c * N) * Real.sqrt (2 * c * N) = 2 * c * N :=
      Real.mul_self_sqrt (by positivity)
    have hp : d ^ ((m : ℝ) / 2) * d ^ ((m : ℝ) / 2 - 1) = d ^ (m - 1) := by
      rw [← Real.rpow_add hd, show (m : ℝ) / 2 + ((m : ℝ) / 2 - 1) = ((m - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_natCast]
    calc Real.sqrt (2 * c * N) * d ^ ((m : ℝ) / 2) *
          (Real.sqrt (2 * c * N) * ((m : ℝ) / 2 * d ^ ((m : ℝ) / 2 - 1)))
        = (Real.sqrt (2 * c * N) * Real.sqrt (2 * c * N)) * ((m : ℝ) / 2) *
          (d ^ ((m : ℝ) / 2) * d ^ ((m : ℝ) / 2 - 1)) := by ring
      _ = (m : ℝ) * c * N * d ^ (m - 1) := by rw [hsq, hp]; ring
  have h2 : (m : ℝ) * L * beta2 α * c * N * d ^ (m - 1) ≤ 2 * k * d₀ := by
    have e : L * (beta2 α * snr c m N d) *
        (Real.sqrt (2 * c * N) * ((m : ℝ) / 2 * d ^ ((m : ℝ) / 2 - 1))) =
        L * beta2 α * ((m : ℝ) * c * N * d ^ (m - 1)) := by
      rw [← hprod]; ring
    rw [e] at h1
    linarith
  exact ⟨h2, Paper1Revision15.composite_glrt_envelope L (beta2 α) c N k d₀ d m (by omega) hL
    (beta2_pos hα0 hα1) hc hNpos h2⟩


/-! ## The supervisor's payoffs against the crowding group (Revision 15, items 6–7) -/

theorem supervisor_payoffs_oneSided {α k L δ0 c Vdet cmin Cα : ℝ} {n : ℕ} (hα0 : 0 < α)
    (hα1 : α < 1 / 2) (hn : 3 ≤ n) (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hc : 0 < c)
    (hst : k * δ0 ^ 2 < L * beta1 α * Real.sqrt (Jbar1 α)) (hcmin : 0 < cmin)
    (hC : cmin ≤ Cα) (hworth : Cα < Vdet * (1 - α)) (δ : ℕ → ℝ)
    (hδ : ∀ N : ℕ, IsOptimalDistance (Pd1 α) k L δ0 c N n (δ N)) :
    ∀ᶠ N : ℕ in atTop,
      0 < Vdet * (Pd1 α (c * N * δ0 ^ n) - α) - Cα ∧
      Vdet * (Pd1 α (c * N * δ N ^ n) - α) - Cα < 0 := by
  have hV : 0 < Vdet := by
    by_contra h; push Not at h
    nlinarith
  obtain ⟨-, hJ, -, -, -⟩ := paradox_oneSided_asymptotics hα0 hα1 hn hk hδ0 hL hc hst δ hδ
  -- the premium at the separated distance tends to `1 - α`
  have hsep : Tendsto (fun N : ℕ => Pd1 α (c * N * δ0 ^ n)) atTop (𝓝 1) := by
    have hpos : 0 < 2 * c * δ0 ^ n := by positivity
    have h1 : Tendsto (fun N : ℕ => Real.sqrt (2 * (c * N * δ0 ^ n)) - zq α) atTop atTop := by
      have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hpos
      have h3 := Real.tendsto_sqrt_atTop.comp h2
      have h4 := tendsto_atTop_add_const_right atTop (-zq α) h3
      refine h4.congr fun N => ?_
      simp only [Function.comp]
      rw [show 2 * (c * (N : ℝ) * δ0 ^ n) = 2 * c * δ0 ^ n * N by ring]
      ring
    exact tendsto_Phi_atTop.comp h1
  have hev1 : ∀ᶠ N : ℕ in atTop, 0 < Vdet * (Pd1 α (c * N * δ0 ^ n) - α) - Cα := by
    have hlim : Tendsto (fun N : ℕ => Vdet * (Pd1 α (c * N * δ0 ^ n) - α) - Cα) atTop
        (𝓝 (Vdet * (1 - α) - Cα)) :=
      ((hsep.sub_const α).const_mul Vdet).sub_const Cα
    exact hlim.eventually (lt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ N : ℕ in atTop, Vdet * Real.sqrt (c * N * δ N ^ n / 2) < cmin := by
    have hlim : Tendsto (fun N : ℕ => Vdet * Real.sqrt (c * N * δ N ^ n / 2)) atTop (𝓝 0) := by
      have := ((hJ.div_const 2).sqrt).const_mul Vdet
      simpa using this
    exact hlim.eventually (gt_mem_nhds hcmin)
  filter_upwards [hev1, hev2] with N h1 h2
  exact Paper1Revision15.simultaneous_no_pure_ne Vdet (Pd1 α (c * N * δ0 ^ n))
    (Pd1 α (c * N * δ N ^ n)) α (Real.sqrt (c * N * δ N ^ n / 2)) cmin Cα hV.le hC (by linarith)
    (oneSided_pinsker hα0 (by linarith) _) h2

end Paper1Revision54
