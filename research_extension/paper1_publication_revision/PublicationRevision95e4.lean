import PublicationRevision95e3

/-!
# Paper 1, revision 95e, part 4: linear values and quadratic costs (Proposition T4.2, Corollary T4.3)

The game of part 3 with payoffs `π_j(e) = b_j e`, cost function `C(z) = z²/2` and welfare `U(e) = ∑ χ_j n_j e_j`.
Parts (i) to (iii) of Proposition T4.2 follow from Theorem T4.4 and the explicit best response; part (iv) uses the
sharper share bound `z ≤ b_j/c`. In Corollary T4.3 the cost of routing into a band is `c_0 (ρ_k - ρ_j)² z²/2` with the
measured rates `ρ_j = r_c + Δη s_j`, and a class reaches the neighboring classes in the order of the rates.
-/

set_option autoImplicit false

namespace Paper1Revision95E

open Filter Topology Set
open scoped BigOperators

/-! ### One channel -/

/-- `ψ_j(d, c) = max_{0 ≤ z ≤ 1} (b_j d z - c z²/2)`, as a supremum. -/
noncomputable def psi (b d c : ℝ) : ℝ := sSup ((fun z : ℝ => b*d*z-c*z^2/2) '' Icc 0 1)

/-- The share `min{1, b d⁺/c}`. -/
noncomputable def share (b d c : ℝ) : ℝ := min 1 (b*max d 0/c)

theorem share_mem {b d c : ℝ} (hb : 0 < b) (hc : 0 < c) : share b d c ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (mul_nonneg hb.le (le_max_right _ _)) hc.le), min_le_left _ _⟩

theorem share_gap {b d c z : ℝ} (hb : 0 < b) (hc : 0 < c) (hz : z ∈ Icc (0:ℝ) 1) :
    c*(z-share b d c)^2/2 ≤ (b*d*share b d c-c*share b d c^2/2)-(b*d*z-c*z^2/2) := by
  unfold share
  rcases le_total d 0 with hd | hd
  · rw [max_eq_right hd, mul_zero, zero_div, min_eq_right zero_le_one]
    nlinarith [mul_nonneg hz.1 (mul_nonneg hb.le (neg_nonneg.mpr hd))]
  rw [max_eq_left hd]
  rcases le_total (b*d/c) 1 with h | h
  · rw [min_eq_right h]
    apply le_of_eq
    field_simp
    ring
  · rw [min_eq_left h]
    have hbd : c ≤ b*d := by rwa [one_le_div hc] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hbd)]

/-- The maximum in `ψ` is attained, and only at the printed share. -/
theorem psi_isGreatest {b d c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IsGreatest ((fun z : ℝ => b*d*z-c*z^2/2) '' Icc 0 1) (psi b d c) ∧
    psi b d c = b*d*share b d c-c*share b d c^2/2 ∧
    ∀ z ∈ Icc (0:ℝ) 1, b*d*z-c*z^2/2 = psi b d c → z = share b d c := by
  have hG : IsGreatest ((fun z : ℝ => b*d*z-c*z^2/2) '' Icc 0 1) (b*d*share b d c-c*share b d c^2/2) := by
    refine ⟨⟨_, share_mem hb hc, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h1 := share_gap (d := d) hb hc hz
    have : 0 ≤ c*(z-share b d c)^2/2 := by positivity
    show b*d*z-c*z^2/2 ≤ _
    linarith
  have e : psi b d c = b*d*share b d c-c*share b d c^2/2 := hG.csSup_eq
  refine ⟨e ▸ hG, e, fun z hz h => ?_⟩
  have h1 := share_gap (d := d) hb hc hz
  rw [e] at h
  have h2 : (z-share b d c)^2 ≤ 0 := by
    by_contra h3
    have := mul_pos hc (not_le.mp h3)
    linarith
  have := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h2 (sq_nonneg _))
  linarith

/-! ### The linear game -/

section Linear

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι]

/-- Private payoff `b_j e`. -/
def linPay (b : ι → ℝ) (j : ι) (e : ℝ) : ℝ := b j*e

/-- The cost function `z²/2`. -/
noncomputable def quadCost (z : ℝ) : ℝ := z^2/2

/-- Welfare `∑ χ_j n_j e_j`. -/
def linWelfare (χ n : ι → ℝ) (e : ι → ℝ) : ℝ := ∑ j, χ j*n j*e j

/-- The linear game satisfies the general assumptions, with `β = B = b`, `κ_C = 1/2` and `L_j = χ_j |n_j|`. -/
theorem linear_primitives {χ n b : ι → ℝ} {E : ι → Finset ι} (hχ : ∀ j, 0 ≤ χ j) (hb : ∀ j, 0 < b j)
    (hE : ∀ j, (E j).Nonempty) :
    GeneralPrimitives χ b b (fun j => χ j*|n j|) (linPay b) quadCost (1/2) (linWelfare χ n) E where
  share := hχ
  slope_pos := hb
  slope_le := fun _ => le_rfl
  slope := fun j s _ t _ _ => ⟨le_of_eq (by unfold linPay; ring), le_of_eq (by unfold linPay; ring)⟩
  cost_continuous := by unfold quadCost; fun_prop
  cost_zero := by unfold quadCost; norm_num
  cost_mono := fun s hs t ht hst => by
    unfold quadCost
    have := pow_lt_pow_left₀ hst hs.1 two_ne_zero
    linarith
  cost_pos := by norm_num
  cost_quad := fun z _ => le_of_eq (by unfold quadCost; ring)
  lipschitz := fun e _ e' _ => by
    unfold linWelfare
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hχ j)]
  channel := hE

/-- **T4.2(i).** The pair `(k, z)` is a best response of class `j` exactly when `k ∈ E_j` maximizes
`ψ_j(x_k - x_j, c_{jk})` over `E_j` and `z = min{1, b_j(x_k - x_j)⁺/c_{jk}}`; such a pair exists. -/
theorem appendix_T4_2_i {b : ι → ℝ} {E : ι → Finset ι} {c : ι → ι → ℝ} (hb : ∀ j, 0 < b j)
    (hE : ∀ j, (E j).Nonempty) (hc : ∀ j, ∀ k ∈ E j, 0 < c j k) (x : ι → ℝ) (j : ι) :
    (∀ k z, IsReply (linPay b j) quadCost (E j) (c j) x j (k, z) ↔
      k ∈ E j ∧ (∀ k' ∈ E j, psi (b j) (x k'-x j) (c j k') ≤ psi (b j) (x k-x j) (c j k)) ∧
        z = min 1 (b j*max (x k-x j) 0/c j k)) ∧
    ∃ k z, IsReply (linPay b j) quadCost (E j) (c j) x j (k, z) := by
  have e (k : ι) (z : ℝ) : linPay b j (eff x j (k, z))-c j k*quadCost z =
      b j*x j+(b j*(x k-x j)*z-c j k*z^2/2) := by unfold linPay eff quadCost; ring
  have hiff (k : ι) (z : ℝ) : IsReply (linPay b j) quadCost (E j) (c j) x j (k, z) ↔
      k ∈ E j ∧ (∀ k' ∈ E j, psi (b j) (x k'-x j) (c j k') ≤ psi (b j) (x k-x j) (c j k)) ∧
        z = share (b j) (x k-x j) (c j k) := by
    constructor
    · rintro ⟨hk, hz, hbest⟩
      dsimp only at hk hz hbest
      have hbest' : ∀ k' ∈ E j, ∀ z' ∈ Icc (0:ℝ) 1,
          b j*(x k'-x j)*z'-c j k'*z'^2/2 ≤ b j*(x k-x j)*z-c j k*z^2/2 := fun k' hk' z' hz' => by
        have := hbest k' hk' z' hz'
        rw [e, e] at this; linarith
      obtain ⟨hG, -, hu⟩ := psi_isGreatest (d := x k-x j) (hb j) (hc j k hk)
      have hval : b j*(x k-x j)*z-c j k*z^2/2 = psi (b j) (x k-x j) (c j k) := by
        apply le_antisymm (hG.2 ⟨z, hz, rfl⟩)
        obtain ⟨z', hz', e'⟩ := hG.1
        rw [← e']; exact hbest' k hk z' hz'
      refine ⟨hk, fun k' hk' => ?_, hu z hz hval⟩
      obtain ⟨z', hz', e'⟩ := (psi_isGreatest (d := x k'-x j) (hb j) (hc j k' hk')).1.1
      rw [← e', ← hval]; exact hbest' k' hk' z' hz'
    · rintro ⟨hk, hmax, rfl⟩
      refine ⟨hk, share_mem (hb j) (hc j k hk), fun k' hk' z' hz' => ?_⟩
      rw [e, e, ← (psi_isGreatest (d := x k-x j) (hb j) (hc j k hk)).2.1]
      have h1 := (psi_isGreatest (d := x k'-x j) (hb j) (hc j k' hk')).1.2 ⟨z', hz', rfl⟩
      have h2 := hmax k' hk'
      simp only at h1
      linarith
  refine ⟨hiff, ?_⟩
  obtain ⟨k, hk, hmax⟩ := (E j).exists_max_image (fun k => psi (b j) (x k-x j) (c j k)) (hE j)
  exact ⟨k, _, (hiff k _).mpr ⟨hk, hmax, rfl⟩⟩

theorem linWelfare_const (χ n : ι → ℝ) (θ : ℝ) : linWelfare χ n (fun _ => θ) = (∑ j, χ j*n j)*θ := by
  unfold linWelfare; rw [Finset.sum_mul]

/-- The uniform cut is worth `max{0, ∑ χ_j n_j}`. -/
theorem linear_valueUniform (χ n : ι → ℝ) : valueUniform (linWelfare χ n) = max 0 (∑ j, χ j*n j) := by
  apply IsGreatest.csSup_eq
  simp only [linWelfare_const]
  constructor
  · rcases le_total 0 (∑ j, χ j*n j) with h | h
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [max_eq_right h]; ring⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [max_eq_left h]; ring⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    rcases le_total 0 (∑ j, χ j*n j) with h | h
    · exact (mul_le_of_le_one_right h hθ.2).trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg h hθ.1).trans (le_max_left _ _)

/-- The audit trail is worth `∑ χ_j max{n_j, 0}`. -/
theorem linear_valueAudit {χ : ι → ℝ} (n : ι → ℝ) (hχ : ∀ j, 0 ≤ χ j) :
    valueAudit (linWelfare χ n) = ∑ j, χ j*max (n j) 0 := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨fun j => if 0 ≤ n j then 1 else 0, fun j => ?_, ?_⟩
    · dsimp only; split_ifs <;> norm_num
    · unfold linWelfare
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      split_ifs with h
      · rw [max_eq_left h]; ring
      · rw [max_eq_right (not_le.mp h).le]; ring
  · rintro _ ⟨x, hx, rfl⟩
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hχ j)
    rcases le_total 0 (n j) with h | h
    · exact (mul_le_of_le_one_right h (hx j).2).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg h (hx j).1).trans (le_max_right _ _)

/-- `W_C(c)` of the linear game: welfare is `∑ χ_j (n_j e_j - c_{jk} z²/2)`. -/
noncomputable def linValueTags (χ n : ι → ℝ) (c : ι → ι → ℝ) (ρ : (ι → ℝ) → ι → ι × ℝ) : ℝ :=
  sSup ((fun x => ∑ j, χ j*(n j*eff x j (ρ x j)-c j (ρ x j).1*(ρ x j).2^2/2)) '' Cube ι)

theorem linValueTags_eq (χ n : ι → ℝ) (c : ι → ι → ℝ) (ρ : (ι → ℝ) → ι → ι × ℝ) :
    linValueTags χ n c ρ = valueTags (linWelfare χ n) χ quadCost c ρ := by
  unfold linValueTags valueTags
  congr 1
  refine image_congr fun x _ => ?_
  unfold netWelfare linWelfare quadCost
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **T4.2(ii).** `max{0, ∑ χ_j n_j} ≤ W_C(c) ≤ ∑ χ_j max{n_j, 0}` for every positive cost profile. -/
theorem appendix_T4_2_ii {χ n b : ι → ℝ} {E : ι → Finset ι} {c : ι → ι → ℝ} (hχ : ∀ j, 0 ≤ χ j)
    (hb : ∀ j, 0 < b j) (hE : ∀ j, (E j).Nonempty) (hc : ∀ j, ∀ k ∈ E j, 0 < c j k)
    {ρ : (ι → ℝ) → ι → ι × ℝ} (hρ : IsSelection (linPay b) quadCost E c ρ) :
    max 0 (∑ j, χ j*n j) ≤ linValueTags χ n c ρ ∧ linValueTags χ n c ρ ≤ ∑ j, χ j*max (n j) 0 := by
  rw [linValueTags_eq, ← linear_valueUniform, ← linear_valueAudit n hχ]
  exact appendix_T4_4_i (linear_primitives hχ hb hE) hc hρ

/-- The coarse value `max_x ∑ χ_j n_j max_{k ∈ E_j ∪ {j}} x_k`. -/
noncomputable def linCoarse (χ n : ι → ℝ) (E : ι → Finset ι) : ℝ :=
  sSup ((fun x => ∑ j, χ j*n j*reach E x j) '' Cube ι)

theorem linCoarse_isGreatest {χ n b : ι → ℝ} {E : ι → Finset ι} (hχ : ∀ j, 0 ≤ χ j) (hb : ∀ j, 0 < b j)
    (hE : ∀ j, (E j).Nonempty) :
    IsGreatest ((fun x => ∑ j, χ j*n j*reach E x j) '' Cube ι) (linCoarse χ n E) :=
  (appendix_T4_4_maxima (linear_primitives (n := n) hχ hb hE)).2.2

/-- **T4.2(iii).** With costs `ε c̄`, `W_C` is within `ε ∑ χ_j(|n_j|/(2b_j) + 1/2) max c̄_j` of the coarse value,
which is attained, and tends to it as `ε → 0` for every family of selections. -/
theorem appendix_T4_2_iii {χ n b : ι → ℝ} {E : ι → Finset ι} {cbar : ι → ι → ℝ} (hχ : ∀ j, 0 ≤ χ j)
    (hb : ∀ j, 0 < b j) (hE : ∀ j, (E j).Nonempty) (hc : ∀ j, ∀ k ∈ E j, 0 < cbar j k) :
    IsGreatest ((fun x => ∑ j, χ j*n j*reach E x j) '' Cube ι) (linCoarse χ n E) ∧
    (∀ ε, 0 < ε → ∀ ρ, IsSelection (linPay b) quadCost E (fun j k => ε*cbar j k) ρ →
      |linValueTags χ n (fun j k => ε*cbar j k) ρ-linCoarse χ n E| ≤
        ε*∑ j, χ j*(|n j|/(2*b j)+1/2)*(E j).sup' (hE j) (cbar j)) ∧
    ∀ ρ : ℝ → (ι → ℝ) → ι → ι × ℝ,
      (∀ ε, 0 < ε → IsSelection (linPay b) quadCost E (fun j k => ε*cbar j k) (ρ ε)) →
      Tendsto (fun ε => linValueTags χ n (fun j k => ε*cbar j k) (ρ ε)) (𝓝[>] 0) (𝓝 (linCoarse χ n E)) := by
  have h := linear_primitives (n := n) hχ hb hE
  refine ⟨linCoarse_isGreatest hχ hb hE, fun ε hε ρ hρ => ?_, fun ρ hρ => ?_⟩
  · rw [linValueTags_eq]
    refine (appendix_T4_4_ii h hc hε hρ).trans (le_of_eq ?_)
    rw [mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hb j).ne'
    unfold quadCost
    field_simp
  · simp only [linValueTags_eq]
    exact valueTags_tendsto_coarse h hc ρ hρ

/-- **T4.2(iv).** With costs `ε c̄`, `W_C` is within `ε⁻¹ ∑ χ_j(|n_j| b_j + b_j²)/min c̄_j` of `W_A`, and tends to it as
`ε → ∞` for every family of selections. -/
theorem appendix_T4_2_iv {χ n b : ι → ℝ} {E : ι → Finset ι} {cbar : ι → ι → ℝ} (hχ : ∀ j, 0 ≤ χ j)
    (hb : ∀ j, 0 < b j) (hE : ∀ j, (E j).Nonempty) (hc : ∀ j, ∀ k ∈ E j, 0 < cbar j k) :
    (∀ ε, 0 < ε → ∀ ρ, IsSelection (linPay b) quadCost E (fun j k => ε*cbar j k) ρ →
      |linValueTags χ n (fun j k => ε*cbar j k) ρ-∑ j, χ j*max (n j) 0| ≤
        ε⁻¹*∑ j, χ j*(|n j| * b j+b j^2)/(E j).inf' (hE j) (cbar j)) ∧
    ∀ ρ : ℝ → (ι → ℝ) → ι → ι × ℝ,
      (∀ ε, 0 < ε → IsSelection (linPay b) quadCost E (fun j k => ε*cbar j k) (ρ ε)) →
      Tendsto (fun ε => linValueTags χ n (fun j k => ε*cbar j k) (ρ ε)) atTop (𝓝 (∑ j, χ j*max (n j) 0)) := by
  have h := linear_primitives (n := n) hχ hb hE
  refine ⟨fun ε hε ρ hρ => ?_, fun ρ hρ => ?_⟩
  · rw [linValueTags_eq, ← linear_valueAudit n hχ]
    have hm (j : ι) : 0 < (E j).inf' (hE j) (cbar j) := (Finset.lt_inf'_iff _).mpr (hc j)
    refine sSup_image_close cube_nonempty h.bddAbove fun x hx => ?_
    have hj (j : ι) : |eff x j (ρ x j)-x j| ≤ b j/(ε*(E j).inf' (hE j) (cbar j)) ∧
        0 ≤ ε*cbar j (ρ x j).1*quadCost (ρ x j).2 ∧
        ε*cbar j (ρ x j).1*quadCost (ρ x j).2 ≤ b j^2/(ε*(E j).inf' (hE j) (cbar j)) := by
      have hr := ((appendix_T4_2_i hb hE (fun j k hk => mul_pos hε (hc j k hk)) x j).1 _ _).mp (hρ x hx j)
      obtain ⟨hk, -, hz⟩ := hr
      have hz01 := (hρ x hx j).2.1
      have hck : 0 < ε*cbar j (ρ x j).1 := mul_pos hε (hc j _ hk)
      have hle : ε*(E j).inf' (hE j) (cbar j) ≤ ε*cbar j (ρ x j).1 :=
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ hk) hε.le
      have hd1 : |x (ρ x j).1-x j| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(hx (ρ x j).1).1, (hx (ρ x j).1).2, (hx j).1, (hx j).2]
      have hmax : max (x (ρ x j).1-x j) 0 ≤ 1 := max_le ((le_abs_self _).trans hd1) zero_le_one
      have hzc : (ρ x j).2*(ε*cbar j (ρ x j).1) ≤ b j := by
        have h1 : (ρ x j).2 ≤ b j*max (x (ρ x j).1-x j) 0/(ε*cbar j (ρ x j).1) := by
          conv_lhs => rw [hz]
          exact min_le_right _ _
        have h2 := (le_div_iff₀ hck).mp h1
        exact h2.trans (mul_le_of_le_one_right (hb j).le hmax)
      have hm' : 0 < ε*(E j).inf' (hE j) (cbar j) := mul_pos hε (hm j)
      have hzb : (ρ x j).2 ≤ b j/(ε*(E j).inf' (hE j) (cbar j)) := by
        rw [le_div_iff₀ hm']
        exact (mul_le_mul_of_nonneg_left hle hz01.1).trans hzc
      refine ⟨?_, mul_nonneg hck.le (h.cost_nonneg hz01), ?_⟩
      · have e : eff x j (ρ x j)-x j = (ρ x j).2*(x (ρ x j).1-x j) := by unfold eff; ring
        rw [e, abs_mul, abs_of_nonneg hz01.1]
        exact (mul_le_of_le_one_right hz01.1 hd1).trans hzb
      · calc ε*cbar j (ρ x j).1*quadCost (ρ x j).2 = (ρ x j).2*(ε*cbar j (ρ x j).1)*(ρ x j).2/2 := by
              unfold quadCost; ring
          _ ≤ (ρ x j).2*(ε*cbar j (ρ x j).1)*(ρ x j).2 := by
              have := mul_nonneg (mul_nonneg hz01.1 hck.le) hz01.1
              linarith
          _ ≤ b j*(b j/(ε*(E j).inf' (hE j) (cbar j))) := mul_le_mul hzc hzb hz01.1 (hb j).le
          _ = _ := by ring
    refine (welfare_close h _ ρ hx (reply_eff_mem hρ hx) (fun j => (hj j).1) (fun j => (hj j).2.1)
      (fun j => (hj j).2.2)).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hm j).ne'
    field_simp
  · simp only [linValueTags_eq]
    rw [← linear_valueAudit n hχ]
    exact valueTags_tendsto_audit h hc ρ hρ

/-! ### Corollary T4.3 -/

open Classical in
/-- The neighboring classes of `j` in the order of the scores `s`: no class has a score strictly in between. -/
noncomputable def neighbors (s : ι → ℝ) (j : ι) : Finset ι :=
  Finset.univ.filter fun k => k ≠ j ∧ ∀ l, ¬ (min (s j) (s k) < s l ∧ s l < max (s j) (s k))

theorem neighbors_nonempty [Nontrivial ι] (s : ι → ℝ) (hs : Function.Injective s) (j : ι) :
    (neighbors s j).Nonempty := by
  classical
  obtain ⟨k0, hk0⟩ := exists_ne j
  obtain ⟨k, hk, hmin⟩ := (Finset.univ.erase j).exists_min_image (fun k => |s k-s j|)
    ⟨k0, Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ _⟩⟩
  have hkj := (Finset.mem_erase.mp hk).1
  refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj, fun l hl => ?_⟩⟩
  have hlj : l ≠ j := by
    rintro rfl
    rcases le_total (s l) (s k) with h | h
    · rw [min_eq_left h] at hl; exact lt_irrefl _ hl.1
    · rw [max_eq_left h] at hl; exact lt_irrefl _ hl.2
  have h1 := hmin l (Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ _⟩)
  have hne : s k ≠ s j := fun h => hkj (hs h)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_right h.le, max_eq_left h.le] at hl
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith [hl.2])] at h1
    linarith [hl.1]
  · rw [min_eq_left h.le, max_eq_right h.le] at hl
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith [hl.1])] at h1
    linarith [hl.2]

theorem mem_neighbors_ne {s : ι → ℝ} {j k : ι} (h : k ∈ neighbors s j) : k ≠ j := by
  classical
  exact (Finset.mem_filter.mp h).2.1

/-- With two classes each one is the neighbor of the other. -/
theorem neighbors_two (s : ι → ℝ) (h2 : Fintype.card ι = 2) {j k : ι} (hk : k ≠ j) : k ∈ neighbors s j := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, fun l hl => ?_⟩
  have hu : ({j, k} : Finset ι) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hk.symm, h2])
  have hl' : l ∈ ({j, k} : Finset ι) := hu ▸ Finset.mem_univ l
  rcases Finset.mem_insert.mp hl' with rfl | hl'
  · rcases le_total (s l) (s k) with h | h
    · rw [min_eq_left h] at hl; exact lt_irrefl _ hl.1
    · rw [max_eq_left h] at hl; exact lt_irrefl _ hl.2
  · rw [Finset.mem_singleton] at hl'
    subst hl'
    rcases le_total (s j) (s l) with h | h
    · rw [max_eq_right h] at hl; exact lt_irrefl _ hl.2
    · rw [min_eq_right h] at hl; exact lt_irrefl _ hl.1

/-- The cost `c_0 (ρ_k - ρ_j)²` of moving one unit between the bands of the rates `ρ_j = r_c + Δη s_j`. -/
def bandCost (c0 rc Δ : ℝ) (s : ι → ℝ) (j k : ι) : ℝ := c0*((rc+Δ*s k)-(rc+Δ*s j))^2

theorem bandCost_eq (c0 rc Δ : ℝ) (s : ι → ℝ) : bandCost c0 rc Δ s = fun j k => Δ^2*(c0*(s k-s j)^2) := by
  funext j k; unfold bandCost; ring

/-- **T4.3.** Labels assigned from the rates `r_c + Δη s_j` (distinct `s_j`), routing into a neighboring band at cost
`c_0 (Δη)² (s_k - s_j)² z²/2`. For every `Δη > 0` and every selection of best responses the value of class tags is
within `A (Δη)²` of the coarse value, with `A` the printed constant of T4.2(iii), free of `Δη`. -/
theorem appendix_T4_3_bound [Nontrivial ι] {χ n b s : ι → ℝ} {c0 : ℝ} (rc : ℝ) (hχ : ∀ j, 0 ≤ χ j)
    (hb : ∀ j, 0 < b j) (hc0 : 0 < c0) (hs : Function.Injective s) :
    ∀ Δ, 0 < Δ → ∀ ρ, IsSelection (linPay b) quadCost (neighbors s) (bandCost c0 rc Δ s) ρ →
      |linValueTags χ n (bandCost c0 rc Δ s) ρ-linCoarse χ n (neighbors s)| ≤
        Δ^2*∑ j, χ j*(|n j|/(2*b j)+1/2)*(neighbors s j).sup' (neighbors_nonempty s hs j)
          (fun k => c0*(s k-s j)^2) := by
  have hc : ∀ j, ∀ k ∈ neighbors s j, 0 < c0*(s k-s j)^2 := fun j k hk =>
    mul_pos hc0 (sq_pos_of_ne_zero (sub_ne_zero.mpr fun h => mem_neighbors_ne hk (hs h)))
  intro Δ hΔ ρ hρ
  rw [bandCost_eq] at hρ ⊢
  exact (appendix_T4_2_iii hχ hb (neighbors_nonempty s hs) hc).2.1 (Δ^2) (pow_pos hΔ 2) ρ hρ

/-- **T4.3, two classes.** The coarse value is `max{0, ∑ χ_j n_j}`, the value of the uniform cut, and the gain of
behavior-based tags over it tends to zero as `Δη → 0`, for every family of selections. -/
theorem appendix_T4_3_two {χ n b s : ι → ℝ} {c0 : ℝ} (rc : ℝ) (h2 : Fintype.card ι = 2) (hχ : ∀ j, 0 ≤ χ j)
    (hb : ∀ j, 0 < b j) (hc0 : 0 < c0) (hs : Function.Injective s) (ρ : ℝ → (ι → ℝ) → ι → ι × ℝ)
    (hρ : ∀ Δ, 0 < Δ → IsSelection (linPay b) quadCost (neighbors s) (bandCost c0 rc Δ s) (ρ Δ)) :
    linCoarse χ n (neighbors s) = max 0 (∑ j, χ j*n j) ∧
    Tendsto (fun Δ => linValueTags χ n (bandCost c0 rc Δ s) (ρ Δ)-max 0 (∑ j, χ j*n j)) (𝓝[>] 0) (𝓝 0) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have e : linCoarse χ n (neighbors s) = max 0 (∑ j, χ j*n j) := by
    rw [← linear_valueUniform]
    exact valueCoarse_complete (linWelfare χ n) (neighbors s) fun j k hk => neighbors_two s h2 hk
  refine ⟨e, ?_⟩
  rw [← e, tendsto_iff_dist_tendsto_zero]
  set A := ∑ j, χ j*(|n j|/(2*b j)+1/2)*(neighbors s j).sup' (neighbors_nonempty s hs j) (fun k => c0*(s k-s j)^2)
  have hlim : Tendsto (fun Δ : ℝ => Δ^2*A) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun Δ : ℝ => Δ^2*A := by fun_prop
    have h0 := hcont.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  rw [Real.dist_eq, sub_zero]
  exact appendix_T4_3_bound rc hχ hb hc0 hs Δ hΔ _ (hρ Δ hΔ)

/-- **T4.3, audit trails.** When routing is impossible (`z = 0` for every class) the best welfare is
`∑ χ_j max{n_j, 0}`, whatever the spacing, the routing cost and the scores. -/
theorem appendix_T4_3_audit {χ : ι → ℝ} (n s : ι → ℝ) (c0 rc Δ : ℝ) (hχ : ∀ j, 0 ≤ χ j) :
    linValueTags χ n (bandCost c0 rc Δ s) (fun _ j => (j, 0)) = ∑ j, χ j*max (n j) 0 := by
  rw [← linear_valueAudit n hχ]
  unfold linValueTags valueAudit linWelfare eff
  congr 1
  refine image_congr fun x _ => Finset.sum_congr rfl fun j _ => ?_
  simp only
  ring

/-- Selections exist in the linear game, so the results above are not empty. -/
theorem linear_selection_exists {χ n b : ι → ℝ} {E : ι → Finset ι} (hχ : ∀ j, 0 ≤ χ j) (hb : ∀ j, 0 < b j)
    (hE : ∀ j, (E j).Nonempty) (c : ι → ι → ℝ) : ∃ ρ, IsSelection (linPay b) quadCost E c ρ :=
  exists_selection (linear_primitives (n := n) hχ hb hE) c

end Linear

end Paper1Revision95E
