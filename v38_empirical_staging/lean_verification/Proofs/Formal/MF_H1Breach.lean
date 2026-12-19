import Mathlib

/-!
# Deriving (H1): algebraic cores of the breach results (Main, after `prop:mf_joint_sat`)

Formalization of the algebraic cores only of the main-text section "Deriving (H1) instead of
assuming it" and its Online Supplement companion `sec:h1_supp`.

Setting: a real inner-product space `V` stands for L²(σ(z)) of mean-zero functions of the
public state, with ⟪u, v⟫ = E[u v]. Predictable flow m, predicted return ρ = f - λ m,
sleeve signals s₁ (incumbent) and s₂ (twin). Everything here is exact algebra plus
Cauchy–Schwarz; no probability, no equilibrium existence (Lemma `lem:h1_potential`) and no
limit argument (Corollary `cor:h1_trilemma_derived`) is formalized.

Main results
* `breach_identity`          : Main Proposition `prop:h1_identity` (exact identity, any quadratic W).
* `linear_cost_closed_form`  : Supplement Proposition `prop:h1_linear` (linear marginal costs).
* `kink_closed_form`, `kink_sign_iff` : Supplement Corollary `cor:h1_feearb` (fee arbitrage).
* `twin_floor`, `twin_floor_Wx` : Main Proposition `prop:h1_floor` (Cauchy–Schwarz floor).
* `informed_locus`, `informed_floor` : Main Remark `rem:h1_informed` (frictionless copycat locus).
* `variance_change_identity`, `variance_change_pos_iff` : Supplement Lemma `lem:h1_distfree`.
-/

open RealInnerProductSpace

namespace MFH1Breach

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Main Proposition `prop:h1_identity` (exact breach identity). For any quadratic functional
`W(m) = κ‖m - m*‖² (+ const)`, with `m_A = b + w₁ᴬ s₁`, `m_B = b + w₁ᴮ s₁ + w₂ s₂`,
`ρ_B = f - λ m_B`, `ρ* = f - λ m*`:
`κ(‖m_B - m*‖² - ‖m_A - m*‖²) = (2κ/λ)·[Δw₁(⟪s₁,ρ*⟫ - ⟪s₁,ρ_B⟫) + w₂(⟪s₂,ρ*⟫ - ⟪s₂,ρ_B⟫)] - κ‖Δm‖²`. -/
theorem breach_identity (s₁ s₂ b f mstar : V) (lam kap w1A w1B w2 : ℝ) (hlam : lam ≠ 0) :
    kap * (‖(b + w1B • s₁ + w2 • s₂) - mstar‖ ^ 2 - ‖(b + w1A • s₁) - mstar‖ ^ 2)
      = (2 * kap / lam) *
          ((w1B - w1A) * (⟪s₁, f - lam • mstar⟫ - ⟪s₁, f - lam • (b + w1B • s₁ + w2 • s₂)⟫)
            + w2 * (⟪s₂, f - lam • mstar⟫ - ⟪s₂, f - lam • (b + w1B • s₁ + w2 • s₂)⟫))
        - kap * ‖(w1B - w1A) • s₁ + w2 • s₂‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_comm]
  field_simp
  ring

/-- Supplement Proposition `prop:h1_linear` (scalar core). Linear marginal costs `θₖ + γₖ w`; `P₂ = ⟪s₂,ρ_A⟫`,
`Eₖ = ⟪sₖ,ρ*⟫`, Gram entries `σᵢⱼ`; `MC₁ᴬ = θ₁ + γ₁ w₁ᴬ = ⟪s₁,ρ_A⟫` (incumbent FOC at A).
The two first-order conditions at B (`hB1`, `hB2`) force `Δw₁ = -β w₂` and `w₂ = (P₂ - θ₂)/H`,
and the change in `W = κ‖m - m*‖²` equals the closed form
`κ w₂ [2(e_d - r)/λ + w₂‖d‖²]`, `r = P₂ - β MC₁ᴬ`, `e_d = E₂ - β E₁`. -/
theorem linear_cost_closed_form
    (lam kap s11 s12 s22 ga1 ga2 th1 th2 w1A P2 E1 E2 dw1 w2 beta H : ℝ)
    (hD1 : lam * s11 + ga1 ≠ 0) (hbeta : beta = lam * s12 / (lam * s11 + ga1))
    (hHdef : H = lam * (s22 - beta * s12) + ga2) (hH : H ≠ 0)
    (hB1 : (th1 + ga1 * w1A) - lam * (dw1 * s11 + w2 * s12) = th1 + ga1 * (w1A + dw1))
    (hB2 : P2 - lam * (dw1 * s12 + w2 * s22) = th2 + ga2 * w2) :
    dw1 = -beta * w2 ∧ w2 = (P2 - th2) / H ∧
    kap * (2 * (dw1 * (E1 - (th1 + ga1 * w1A)) + w2 * (E2 - P2)) / lam
        + (dw1 ^ 2 * s11 + 2 * dw1 * w2 * s12 + w2 ^ 2 * s22))
      = kap * ((P2 - th2) / H) * (2 * ((E2 - beta * E1) - (P2 - beta * (th1 + ga1 * w1A))) / lam
          + ((P2 - th2) / H) * (s22 - 2 * beta * s12 + beta ^ 2 * s11)) := by
  have hb' : beta * (lam * s11 + ga1) = lam * s12 := by
    rw [hbeta, div_mul_cancel₀ _ hD1]
  have hprod : (dw1 + beta * w2) * (lam * s11 + ga1) = 0 := by
    linear_combination (-1 : ℝ) * hB1 + w2 * hb'
  have hdw1 : dw1 = -beta * w2 := by
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · exact absurd h hD1
  have h2 : w2 * H = P2 - th2 := by
    rw [hHdef]
    rw [hdw1] at hB2
    linear_combination (-1 : ℝ) * hB2
  have hw2 : w2 = (P2 - th2) / H := by
    rw [eq_div_iff hH]; exact h2
  refine ⟨hdw1, hw2, ?_⟩
  rw [← hw2, hdw1]
  ring

/-- Scalar core of Supplement Corollary `cor:h1_feearb`: kinked (constant-marginal-cost) incumbent, frictionless twin.
`β` is the regression coefficient of `s₂` on `s₁` (`c = β a`) and `S = e - β c = σ_{2|1}`. -/
theorem kink_scalar (lam a c e θ P2 dw1 w2 β S : ℝ) (hlam : lam ≠ 0) (ha : a ≠ 0)
    (hβ : c = β * a) (hS : S = e - β * c) (hSne : S ≠ 0)
    (h1 : lam * (dw1 * a + w2 * c) = 0)
    (h2 : P2 - lam * (dw1 * c + w2 * e) = 0) :
    -2 * lam * (dw1 * θ + w2 * P2) + lam ^ 2 * (dw1 ^ 2 * a + 2 * dw1 * w2 * c + w2 ^ 2 * e)
      = ((β * θ) ^ 2 - (P2 - β * θ) ^ 2) / S := by
  have h1' : dw1 * a + w2 * c = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hlam
    · exact h
  have hprod : (dw1 + β * w2) * a = 0 := by
    linear_combination h1' - w2 * hβ
  have hdw1 : dw1 = -β * w2 := by
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · exact absurd h ha
  have hP2 : P2 = lam * w2 * S := by
    linear_combination h2 - lam * w2 * hS + lam * c * hdw1
  rw [eq_div_iff hSne, hP2, hdw1, hS, hβ]
  ring

/-- Supplement Corollary `cor:h1_feearb` (fee arbitrage versus fresh information). Incumbent with constant marginal
cost `θ` (gross kink) at A and B, frictionless twin, `Δ = Δw₁ s₁ + w₂ s₂`. Then
`‖ρ_B‖² - ‖ρ_A‖² = ((βθ)² - r²)/σ_{2|1}` with `β = ⟪s₁,s₂⟫/‖s₁‖²`, `r = ⟪s₂,ρ_A⟫ - βθ`,
`σ_{2|1} = ‖s₂‖² - ⟪s₁,s₂⟫²/‖s₁‖²`. -/
theorem kink_closed_form (s₁ s₂ ρA : V) (lam θ dw1 w2 : ℝ) (hlam : lam ≠ 0)
    (hs1 : ‖s₁‖ ^ 2 ≠ 0) (hσ : ‖s₂‖ ^ 2 - ⟪s₁, s₂⟫ ^ 2 / ‖s₁‖ ^ 2 ≠ 0)
    (hA : ⟪s₁, ρA⟫ = θ)
    (hB1 : ⟪s₁, ρA - lam • (dw1 • s₁ + w2 • s₂)⟫ = θ)
    (hB2 : ⟪s₂, ρA - lam • (dw1 • s₁ + w2 • s₂)⟫ = 0) :
    ‖ρA - lam • (dw1 • s₁ + w2 • s₂)‖ ^ 2 - ‖ρA‖ ^ 2
      = ((⟪s₁, s₂⟫ / ‖s₁‖ ^ 2 * θ) ^ 2 - (⟪s₂, ρA⟫ - ⟪s₁, s₂⟫ / ‖s₁‖ ^ 2 * θ) ^ 2)
          / (‖s₂‖ ^ 2 - ⟪s₁, s₂⟫ ^ 2 / ‖s₁‖ ^ 2) := by
  have e1 : ⟪s₁, ρA - lam • (dw1 • s₁ + w2 • s₂)⟫
      = ⟪s₁, ρA⟫ - lam * (dw1 * ‖s₁‖ ^ 2 + w2 * ⟪s₁, s₂⟫) := by
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have e2 : ⟪s₂, ρA - lam • (dw1 • s₁ + w2 • s₂)⟫
      = ⟪s₂, ρA⟫ - lam * (dw1 * ⟪s₁, s₂⟫ + w2 * ‖s₂‖ ^ 2) := by
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm s₁ s₂]
  have h1 : lam * (dw1 * ‖s₁‖ ^ 2 + w2 * ⟪s₁, s₂⟫) = 0 := by linarith [e1 ▸ hB1]
  have h2 : ⟪s₂, ρA⟫ - lam * (dw1 * ⟪s₁, s₂⟫ + w2 * ‖s₂‖ ^ 2) = 0 := by rw [← e2]; exact hB2
  have lhs : ‖ρA - lam • (dw1 • s₁ + w2 • s₂)‖ ^ 2 - ‖ρA‖ ^ 2
      = -2 * lam * (dw1 * θ + w2 * ⟪s₂, ρA⟫)
        + lam ^ 2 * (dw1 ^ 2 * ‖s₁‖ ^ 2 + 2 * dw1 * w2 * ⟪s₁, s₂⟫ + w2 ^ 2 * ‖s₂‖ ^ 2) := by
    rw [← hA]
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_comm]
    ring
  rw [lhs]
  have hβ : ⟪s₁, s₂⟫ = ⟪s₁, s₂⟫ / ‖s₁‖ ^ 2 * ‖s₁‖ ^ 2 := by rw [div_mul_cancel₀ _ hs1]
  have hS : ‖s₂‖ ^ 2 - ⟪s₁, s₂⟫ ^ 2 / ‖s₁‖ ^ 2
      = ‖s₂‖ ^ 2 - ⟪s₁, s₂⟫ / ‖s₁‖ ^ 2 * ⟪s₁, s₂⟫ := by ring
  exact kink_scalar lam (‖s₁‖ ^ 2) ⟪s₁, s₂⟫ (‖s₂‖ ^ 2) θ ⟪s₂, ρA⟫ dw1 w2
    (⟪s₁, s₂⟫ / ‖s₁‖ ^ 2) (‖s₂‖ ^ 2 - ⟪s₁, s₂⟫ ^ 2 / ‖s₁‖ ^ 2) hlam hs1 hβ hS hσ h1 h2

/-- Sign of Supplement Corollary `cor:h1_feearb`: with `σ_{2|1} > 0`, awakening raises `W_ρ` iff `|r| < |βθ|`. -/
theorem kink_sign_iff (bt r σ : ℝ) (hσ : 0 < σ) :
    0 < (bt ^ 2 - r ^ 2) / σ ↔ |r| < |bt| := by
  rw [div_pos_iff_of_pos_right hσ, sub_pos]
  exact sq_lt_sq

/-- Main Proposition `prop:h1_floor` (Cauchy–Schwarz floor). If the twin's KKT condition gives
`⟪s₂, f - λ m_B⟫ ≤ μ` (marginal gross profit at most its marginal cost `μ`) and `μ ≤ ⟪s₂,f⟫`,
then `λ²‖m_B‖² ≥ (⟪s₂,f⟫ - μ)²/‖s₂‖²`. -/
theorem twin_floor (s₂ f mB : V) (lam μ : ℝ) (hlam : 0 < lam) (hs2 : s₂ ≠ 0)
    (hkkt : ⟪s₂, f - lam • mB⟫ ≤ μ) (hμ : μ ≤ ⟪s₂, f⟫) :
    (⟪s₂, f⟫ - μ) ^ 2 / ‖s₂‖ ^ 2 ≤ lam ^ 2 * ‖mB‖ ^ 2 := by
  have hn : 0 < ‖s₂‖ := norm_pos_iff.mpr hs2
  have hexp : ⟪s₂, f - lam • mB⟫ = ⟪s₂, f⟫ - lam * ⟪s₂, mB⟫ := by
    simp only [inner_sub_right, real_inner_smul_right]
  have hcs : ⟪s₂, mB⟫ ≤ ‖s₂‖ * ‖mB‖ := real_inner_le_norm s₂ mB
  have h0 : 0 ≤ ⟪s₂, f⟫ - μ := sub_nonneg.mpr hμ
  have hle : ⟪s₂, f⟫ - μ ≤ lam * (‖s₂‖ * ‖mB‖) := by
    have : ⟪s₂, f⟫ - μ ≤ lam * ⟪s₂, mB⟫ := by linarith
    exact this.trans (mul_le_mul_of_nonneg_left hcs hlam.le)
  rw [div_le_iff₀ (by positivity)]
  have := pow_le_pow_left₀ h0 hle 2
  nlinarith [this]

/-- Main Proposition `prop:h1_floor` for `W = Var(x) = λ²(‖m‖² + σ_η²)`. -/
theorem twin_floor_Wx (s₂ f mB : V) (lam μ σeta2 : ℝ) (hlam : 0 < lam) (hs2 : s₂ ≠ 0)
    (hkkt : ⟪s₂, f - lam • mB⟫ ≤ μ) (hμ : μ ≤ ⟪s₂, f⟫) :
    lam ^ 2 * σeta2 + (⟪s₂, f⟫ - μ) ^ 2 / ‖s₂‖ ^ 2 ≤ lam ^ 2 * (‖mB‖ ^ 2 + σeta2) := by
  have := twin_floor s₂ f mB lam μ hlam hs2 hkkt hμ
  nlinarith [this]

/-- Main Remark `rem:h1_informed`: on the frictionless-twin locus `W₂ = k(φ - w)` with Gram `[[1,k],[k,1]]`,
`‖w z + W₂ sgn z‖² = k²φ² + (1-k²)w²`. -/
theorem informed_locus (k φ w : ℝ) :
    w ^ 2 + 2 * k * w * (k * (φ - w)) + (k * (φ - w)) ^ 2 = k ^ 2 * φ ^ 2 + (1 - k ^ 2) * w ^ 2 := by
  ring

theorem informed_floor (k φ w : ℝ) (hk : k ^ 2 ≤ 1) :
    k ^ 2 * φ ^ 2 ≤ w ^ 2 + 2 * k * w * (k * (φ - w)) + (k * (φ - w)) ^ 2 := by
  rw [informed_locus]
  nlinarith [sq_nonneg w]

/-- Supplement Lemma `lem:h1_distfree` (distribution-free). `‖q + d‖² - ‖q‖² = ‖d‖² + 2⟪q,d⟫` (variance change). -/
theorem variance_change_identity (q d : V) :
    ‖q + d‖ ^ 2 - ‖q‖ ^ 2 = ‖d‖ ^ 2 + 2 * ⟪q, d⟫ := by
  rw [norm_add_sq_real]
  ring

/-- Supplement Lemma `lem:h1_distfree`, exact sign condition in correlation form: for `q, d ≠ 0`,
`‖q+d‖² > ‖q‖²` iff `⟪q,d⟫/(‖q‖‖d‖) > -‖d‖/(2‖q‖)`. -/
theorem variance_change_pos_iff (q d : V) (hq : q ≠ 0) (hd : d ≠ 0) :
    ‖q‖ ^ 2 < ‖q + d‖ ^ 2 ↔ -(‖d‖ / (2 * ‖q‖)) < ⟪q, d⟫ / (‖q‖ * ‖d‖) := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hd' : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have key : ‖q‖ ^ 2 < ‖q + d‖ ^ 2 ↔ 0 < ‖d‖ ^ 2 + 2 * ⟪q, d⟫ := by
    rw [← sub_pos, variance_change_identity]
  rw [key, lt_div_iff₀ (by positivity)]
  constructor
  · intro h
    have : -(‖d‖ / (2 * ‖q‖)) * (‖q‖ * ‖d‖) = -(‖d‖ ^ 2) / 2 := by
      field_simp
    rw [this]; linarith
  · intro h
    have : -(‖d‖ / (2 * ‖q‖)) * (‖q‖ * ‖d‖) = -(‖d‖ ^ 2) / 2 := by
      field_simp
    rw [this] at h; linarith

end MFH1Breach

#print axioms MFH1Breach.breach_identity
#print axioms MFH1Breach.linear_cost_closed_form
#print axioms MFH1Breach.kink_scalar
#print axioms MFH1Breach.kink_closed_form
#print axioms MFH1Breach.kink_sign_iff
#print axioms MFH1Breach.twin_floor
#print axioms MFH1Breach.twin_floor_Wx
#print axioms MFH1Breach.informed_locus
#print axioms MFH1Breach.informed_floor
#print axioms MFH1Breach.variance_change_identity
#print axioms MFH1Breach.variance_change_pos_iff
