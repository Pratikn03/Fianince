import Proofs.Formal.V77_KyleCertificate
import Proofs.Formal.V77_KyleUnique

/-!
# `thm:kyle_unique` with no remaining hypothesis

Joins the kernel-checked box inequality of `V77_KyleCertificate` to `V77_KyleUnique`.
-/

open Real MeasureTheory ProbabilityTheory

namespace V77KyleU

/-- The box inequality, from the kernel-checked certificate. -/
theorem kyleBox : KyleBox := by
  intro r h T h1 h2 h3 h4 h5
  have hr : 0 < r := lt_of_lt_of_le (by norm_num) h1
  have := V77KyleCertificate.box_pos h1 (h2.trans (by norm_num)) h3 h4 h5
  refine this.trans_eq ?_
  unfold Pnum V77KyleCertificate.k0 V77KyleCertificate.k1 V77KyleCertificate.k2 V77KyleCertificate.k3
    V77KyleCertificate.gg V77KyleCertificate.cc V77KyleCertificate.ps
  have hw : (1 + h) ≠ 0 := by positivity
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {V U : Ω → ℝ}
  {Q p : ℝ → ℝ}

/-- **`thm:kyle_unique` (C).** One-period Gaussian Kyle game, `1 ≤ N ≤ 18` informed traders, no fee. If a profile
of Borel strategies is an equilibrium and its aggregate order agrees a.e. with a continuous function, then
`x_i(v) = v/√N` a.e. for every `i`, and the price is `√N/(N+1) y` a.e. -/
theorem kyle_unique_C {N : ℕ} (hN : 1 ≤ N) (hN18 : N ≤ 18) {x : Fin N → ℝ → ℝ}
    (heq : KyleEquilibrium μ V U x p)
    (hcont : ∃ Qc : ℝ → ℝ, Continuous Qc ∧ (fun v => ∑ i, x i v) =ᵐ[volume] Qc) :
    (∀ᵐ v, ∀ i, x i v = v / √N) ∧ ∀ᵐ y, p y = √N / (N + 1) * y := by
  have h := kyle_unique_continuous kyleBox hN hN18 heq hcont
  refine ⟨h, ?_⟩
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hs0 : 0 < √(N:ℝ) := Real.sqrt_pos.2 hNp
  have hs := Real.sq_sqrt hNp.le
  have hQ : (fun v => ∑ i, x i v) =ᵐ[volume] fun v => √N * v := by
    filter_upwards [h] with v hv
    simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_assoc', div_eq_iff hs0.ne']; linear_combination -v * hs
  filter_upwards [heq.market.price_ae] with y hy
  rw [hy, kp_congr hQ, kp_linear, hs, add_comm]

/-- **`thm:kyle_unique` (P).** If the aggregate order is nondecreasing and `Q(v)` maximizes the potential
`Φ(v,q) = q v - q p̄(q)/N - (N-1)/N ∫₀^q p̄` for a.e. `v`, `1 ≤ N ≤ 18`, then `Q(v) = √N v` a.e. -/
theorem kyle_unique_P {N : ℕ} (hN : 1 ≤ N) (hN18 : N ≤ 18) (hm : KyleMarket μ V U Q p) (hmono : Monotone Q)
    (hmax : ∀ᵐ v, ∀ q, Phi N (fun t => ∫ ω, p (t + U ω) ∂μ) v q
      ≤ Phi N (fun t => ∫ ω, p (t + U ω) ∂μ) v (Q v)) :
    ∀ᵐ v, Q v = √N * v :=
  kyle_unique_potential kyleBox hN hN18 hm hmono hmax

/-- **The hypotheses of (P) are satisfiable** for every `N ≥ 1`: with the price `√N/(N+1) y`, the order `√N v` is
nondecreasing and maximizes the potential at every `v`. -/
theorem linear_maximizes_potential (hV : Measurable V) (hU : Measurable U) (lawV : μ.map V = gaussianReal 0 1)
    (lawU : μ.map U = gaussianReal 0 1) (indep : IndepFun V U μ) {N : ℕ} (hN : 1 ≤ N) :
    KyleMarket μ V U (fun v => √N * v) (fun y => √N / (N + 1) * y) ∧ Monotone (fun v : ℝ => √(N:ℝ) * v) ∧
    ∀ v q, Phi N (fun t => ∫ ω, √N / (N + 1) * (t + U ω) ∂μ) v q
      ≤ Phi N (fun t => ∫ ω, √N / (N + 1) * (t + U ω) ∂μ) v (√N * v) := by
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hs := Real.sq_sqrt hNp.le
  have hs0 : 0 < √(N:ℝ) := Real.sqrt_pos.2 hNp
  have hkp : kp (fun v => √(N:ℝ) * v) = fun y => √N / (N + 1) * y := by
    ext y; rw [kp_linear, hs, add_comm]
  refine ⟨⟨hV, hU, lawV, lawU, indep, by fun_prop, by fun_prop, ?_⟩, fun a b h => mul_le_mul_of_nonneg_left h hs0.le, fun v q => ?_⟩
  · have := kp_condExp hV hU lawV lawU indep (Q := fun v => √(N:ℝ) * v) (by fun_prop)
    rwa [hkp] at this
  have hP : (fun t => ∫ ω, √(N:ℝ) / (N + 1) * (t + U ω) ∂μ) = fun t => √N / (N + 1) * t := by
    ext t
    have e : ∫ ω, √(N:ℝ) / (N + 1) * (t + U ω) ∂μ = ∫ u, √(N:ℝ) / (N + 1) * (t + u) ∂(μ.map U) := by
      rw [integral_map hU.aemeasurable (by fun_prop : Measurable _).aestronglyMeasurable]
    rw [e, lawU, integral_const_mul, integral_add (integrable_const _) EG.id.integrable]
    have := integral_id_gam
    simp [this]
  rw [hP]
  have hΦ : ∀ q, Phi N (fun t => √(N:ℝ) / (N + 1) * t) v q = q * v - √N / (2 * N) * q ^ 2 := by
    intro q
    unfold Phi
    rw [intervalIntegral.integral_const_mul, integral_id]
    field_simp; ring
  rw [hΦ, hΦ]
  have key : (√(N:ℝ) * v * v - √N / (2 * N) * (√N * v) ^ 2) - (q * v - √N / (2 * N) * q ^ 2)
      = √N / (2 * N) * (q - √N * v) ^ 2 := by
    field_simp
    linear_combination (2 * v * q - 2 * √(N:ℝ) * v ^ 2) * hs
  have : 0 ≤ √(N:ℝ) / (2 * N) * (q - √N * v) ^ 2 := by positivity
  linarith

end V77KyleU

#print axioms V77KyleU.kyleBox
#print axioms V77KyleU.kyle_unique_C
#print axioms V77KyleU.kyle_unique_P
#print axioms V77KyleU.linear_maximizes_potential
