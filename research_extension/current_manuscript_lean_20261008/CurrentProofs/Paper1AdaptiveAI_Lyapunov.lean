import Mathlib
import CurrentProofs.Paper1AdaptiveAI_Core

/-!
# Paper 1 — Section 6 Tier-1 Promotion: Exact 3×3 Lyapunov, Boundary Limits, Schur Equivalence, ODE Escape, Rent Dissipation, and 4D Characteristic Polynomial

Promotes the Section 6 Tier-2 (SymPy) and Tier-3 (paper) analytical steps into Tier-1
machine-checked Lean 4.34.1 proofs:

1. **Exact 3×3 Lyapunov Matrix Solution (`lyapunov_eps_eq`, `lyapunov_F_eq`, `lyapunov_full_eq`, `C_r_eq_from_lyapunov`)**:
   Proves `H(Φ) Σ(Φ) H(Φ)ᵀ + Ω = Σ(Φ)` identically across all 6 symmetric entries, and derives
   `C_r(Φ) = c_dpᵀ (H(Φ) Σ(Φ))_{·,3}` and `V_r(Φ) = Σ_{33}(Φ)` directly from the matrix system.
2. **Lemma 6.2 Ignition Derived from Lyapunov (`lyapunov_C0_eq_covZero`)**:
   Proves `C_r(0) = covZero a r ρ_F σ_F σ_ε` directly from the 3×3 Lyapunov solution.
3. **Theorem 6.3 Boundary Limits, Residue `C_+`, and Direct Regime I Equilibrium (`lyapunov_V_pole_residue`, `lyapunov_R_upper_limit`, `lyapunov_R_lower_limit`, `lyapunov_regime1_interior_eq`)**:
   Proves `lim_{Φ→Φ_max⁻} (Φ_max - Φ) V_r(Φ) = C_+`, `lim_{Φ→Φ_max⁻} R_r(Φ) = Λ_ai(a, r)`,
   `lim_{Φ→Φ_min⁺} R_r(Φ) = 1 + r`, and Regime I interior equilibrium existence directly for the
   true Lyapunov `R_r(Φ)` (with `V_r(Φ) > 0` on `(Φ_min, Φ_max)`).
4. **Lemma 6.1 Complex Jury-to-Schur Equivalence (`jury_implies_schur_complex`)**:
   Proves over `ℂ` that `q(1) > 0`, `q(-1) > 0`, and `q(0) < 1` imply every complex root
   `z : ℂ` of `z² - (a + r + Φ)z + (a r + Φ) = 0` satisfies `‖z‖ < 1`.
5. **Theorem 6.3 Finite-Time ODE Escape & Square-Root Scaling (`adapt_ode_escape_bound`, `adapt_ode_sqrt_enclosure`)**:
   Proves `δ(T)² ≤ δ(0)² - 2 γ T` (hence `T < δ(0)²/(2γ)`) and two-sided square-root scaling
   bounds from `HasDerivAt` and the Mean Value Theorem.
6. **Theorem 6.6 Regime I `J → ∞` Rent Dissipation & Cartel Interiority (`adapt_rent_dissipation_tendsto`, `adapt_cartel_strict_interior`)**:
   Proves `Π_tot(J) → 0` as `J → ∞` and existence of `Φ_cartel ∈ (0, Φ_0)` maximizing `Φ C_r(Φ)`.
7. **Theorem 6.8 Exact 4D Matrix Characteristic Polynomial (`adapt_4d_charpoly_factor`)**:
   Proves `det(λ I - H_2(Φ_1, Φ_2)) = (λ - ρ_F)(λ³ + d_2 λ² + d_1 λ + d_0)` directly for `4×4`
   matrices.
-/

namespace CurrentMM

open Matrix Real Filter Topology

/-! ## 1. Exact 3×3 Lyapunov System and `V_r`, `C_r`, `R_r` -/

/-- State transition matrix `H(Φ)` (alias of `stateMatrix`). -/
abbrev HMat3 (a r rho Phi : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  stateMatrix rho a r Phi

/-- Shock covariance matrix `Ω = B diag(σ_F², σ_ε²) Bᵀ`. -/
def OmegaMat3 (sF2 se2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![sF2, 0, sF2;
     0, se2, se2;
     sF2, se2, sF2 + se2]

/-- Common factored denominator `Δ(Φ)` (positive on `Sreg(a, r)`). -/
noncomputable def DeltaDen3 (a r rho Phi : ℝ) : ℝ :=
  (1 - r) * (1 - rho ^ 2) * (phiMax a r - Phi) * (2 * Phi + a * r + a + r + 1) *
    denomPhi a r rho Phi

/-- Noise (`σ_ε² = 1, σ_F² = 0`) Lyapunov solution entries. -/
noncomputable def s22_e (a r Phi : ℝ) : ℝ :=
  (Phi * r - Phi + a * r ^ 2 + a * r - r - 1) /
    ((a - 1) * (1 - a * r - Phi) * (2 * Phi + a * r + a + r + 1))

noncomputable def s23_e (a r Phi : ℝ) : ℝ :=
  (r + 1) / ((1 - a * r - Phi) * (2 * Phi + a * r + a + r + 1))

noncomputable def s33_e (a r Phi : ℝ) : ℝ :=
  2 / ((1 - a * r - Phi) * (2 * Phi + a * r + a + r + 1))

noncomputable def SigEps3 (a r Phi : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
     0, s22_e a r Phi, s23_e a r Phi;
     0, s23_e a r Phi, s33_e a r Phi]

/-- Fundamental (`σ_F² = 1, σ_ε² = 0`) Lyapunov solution entries. -/
noncomputable def s11_F (rho : ℝ) : ℝ := 1 / (1 - rho ^ 2)

noncomputable def s12_F (a r rho Phi : ℝ) : ℝ :=
  Phi * rho / ((1 - rho ^ 2) * denomPhi a r rho Phi)

noncomputable def s13_F (a r rho Phi : ℝ) : ℝ :=
  (1 - a * rho) / ((1 - rho ^ 2) * denomPhi a r rho Phi)

noncomputable def s22_F (a r rho Phi : ℝ) : ℝ :=
  (Phi ^ 2 * (Phi ^ 2 * rho ^ 2 + Phi ^ 2 * rho + 2 * Phi * a * r * rho ^ 2 +
      Phi * a * r * rho + Phi * a * rho + Phi * r * rho + Phi * rho ^ 2 - Phi * rho - Phi +
      a ^ 2 * r ^ 2 * rho ^ 2 + a ^ 2 * r * rho + a * r ^ 2 * rho + a * r * rho ^ 2 -
      a * r - a * rho - r * rho - 1)) /
    ((a - 1) * DeltaDen3 a r rho Phi)

noncomputable def s23_F (a r rho Phi : ℝ) : ℝ :=
  -(Phi * (Phi ^ 2 * rho ^ 2 + Phi ^ 2 * rho + 2 * Phi * a * r * rho ^ 2 +
      Phi * a * r * rho + Phi * a * rho + Phi * r * rho ^ 2 - Phi +
      a ^ 2 * r ^ 2 * rho ^ 2 + a ^ 2 * r * rho + a * r ^ 2 * rho ^ 2 + a * r * rho -
      a * r - a * rho - r - rho)) /
    DeltaDen3 a r rho Phi

noncomputable def s33_F (a r rho Phi : ℝ) : ℝ :=
  (Phi ^ 2 * a * rho ^ 2 + Phi ^ 2 * a * rho - Phi ^ 2 * rho ^ 2 - Phi ^ 2 * rho +
      2 * Phi * a ^ 2 * r * rho ^ 2 + Phi * a ^ 2 * r * rho + Phi * a ^ 2 * rho -
      2 * Phi * a * r * rho - Phi * a * rho ^ 2 - Phi * a - Phi * r * rho - Phi * rho ^ 2 +
      Phi * rho + Phi + a ^ 3 * r ^ 2 * rho ^ 2 + a ^ 3 * r * rho + a ^ 2 * r ^ 2 * rho ^ 2 -
      a ^ 2 * r ^ 2 * rho - a ^ 2 * r * rho ^ 2 + a ^ 2 * r * rho - a ^ 2 * r - a ^ 2 * rho -
      a * r ^ 2 * rho - a * r * rho ^ 2 + a * r * rho - a * r - a * rho + a + r * rho + 1) /
    DeltaDen3 a r rho Phi

noncomputable def SigFund3 (a r rho Phi : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![s11_F rho, s12_F a r rho Phi, s13_F a r rho Phi;
     s12_F a r rho Phi, s22_F a r rho Phi, s23_F a r rho Phi;
     s13_F a r rho Phi, s23_F a r rho Phi, s33_F a r rho Phi]

/-- Combined Lyapunov solution `Σ(Φ) = σ_F² Σ^(F)(Φ) + σ_ε² Σ^(ε)(Φ)`. -/
noncomputable def SigFull3 (a r rho sF2 se2 Phi : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  sF2 • SigFund3 a r rho Phi + se2 • SigEps3 a r Phi

/-- **Exact Lyapunov Verification (Noise Component):**
`H(Φ) Σ^(ε)(Φ) H(Φ)ᵀ + Ω(0, 1) = Σ^(ε)(Φ)`. -/
theorem lyapunov_eps_eq {a r rho Phi : ℝ} (ha : a ≠ 1)
    (h1 : 1 - a * r - Phi ≠ 0) (h2 : 2 * Phi + a * r + a + r + 1 ≠ 0) :
    HMat3 a r rho Phi * SigEps3 a r Phi * (HMat3 a r rho Phi).transpose + OmegaMat3 0 1 =
      SigEps3 a r Phi := by
  have ha' : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  set d2 := 2 * Phi + a * r + a + r + 1
  have hd2_ne : d2 ≠ 0 := h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [HMat3, stateMatrix, SigEps3, OmegaMat3, Matrix.add_apply,
       Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
     try (dsimp only [s22_e, s23_e, s33_e]
          try rw [show 2 * Phi + a * r + a + r + 1 = d2 from rfl]
          field_simp
          try (dsimp only [d2]; ring)))

/-- **Exact Lyapunov Verification (Fundamental Component):**
`H(Φ) Σ^(F)(Φ) H(Φ)ᵀ + Ω(1, 0) = Σ^(F)(Φ)`. -/
theorem lyapunov_F_eq {a r rho Phi : ℝ} (ha : a ≠ 1) (hr : r ≠ 1)
    (hrho : 1 - rho ^ 2 ≠ 0) (h1 : 1 - a * r - Phi ≠ 0)
    (h2 : 2 * Phi + a * r + a + r + 1 ≠ 0) (hD : denomPhi a r rho Phi ≠ 0) :
    HMat3 a r rho Phi * SigFund3 a r rho Phi * (HMat3 a r rho Phi).transpose + OmegaMat3 1 0 =
      SigFund3 a r rho Phi := by
  have ha' : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  have hr' : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  have hDel : DeltaDen3 a r rho Phi ≠ 0 := by
    unfold DeltaDen3 phiMax
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr' hrho) h1) h2) hD
  set d2 := 2 * Phi + a * r + a + r + 1
  have hd2_ne : d2 ≠ 0 := h2
  set dPhi := denomPhi a r rho Phi
  have hdPhi_ne : dPhi ≠ 0 := hD
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [HMat3, stateMatrix, SigFund3, OmegaMat3, Matrix.add_apply, Matrix.mul_apply,
       Matrix.transpose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
     try (dsimp only [s11_F, s12_F, s13_F, s22_F, s23_F, s33_F, DeltaDen3, phiMax]
          try rw [show denomPhi a r rho Phi = dPhi from rfl]
          try rw [show 2 * Phi + a * r + a + r + 1 = d2 from rfl]
          field_simp
          try (dsimp only [d2, dPhi])
          try unfold denomPhi
          ring))

/-- **Exact Lyapunov Verification (Full System):**
`H(Φ) Σ(Φ) H(Φ)ᵀ + Ω(σ_F², σ_ε²) = Σ(Φ)`. -/
theorem lyapunov_full_eq {a r rho sF2 se2 Phi : ℝ} (ha : a ≠ 1) (hr : r ≠ 1)
    (hrho : 1 - rho ^ 2 ≠ 0) (h1 : 1 - a * r - Phi ≠ 0)
    (h2 : 2 * Phi + a * r + a + r + 1 ≠ 0) (hD : denomPhi a r rho Phi ≠ 0) :
    HMat3 a r rho Phi * SigFull3 a r rho sF2 se2 Phi * (HMat3 a r rho Phi).transpose +
        OmegaMat3 sF2 se2 =
      SigFull3 a r rho sF2 se2 Phi := by
  have hOm : OmegaMat3 sF2 se2 = sF2 • OmegaMat3 1 0 + se2 • OmegaMat3 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [OmegaMat3, Matrix.add_apply, Matrix.smul_apply] <;> ring
  rw [SigFull3, hOm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  have hF := lyapunov_F_eq (a := a) (r := r) (rho := rho) (Phi := Phi) ha hr hrho h1 h2 hD
  have hE := lyapunov_eps_eq (a := a) (r := r) (rho := rho) (Phi := Phi) ha h1 h2
  calc
    sF2 • (HMat3 a r rho Phi * SigFund3 a r rho Phi * (HMat3 a r rho Phi).transpose) +
        se2 • (HMat3 a r rho Phi * SigEps3 a r Phi * (HMat3 a r rho Phi).transpose) +
        (sF2 • OmegaMat3 1 0 + se2 • OmegaMat3 0 1)
      = sF2 • (HMat3 a r rho Phi * SigFund3 a r rho Phi * (HMat3 a r rho Phi).transpose +
            OmegaMat3 1 0) +
        se2 • (HMat3 a r rho Phi * SigEps3 a r Phi * (HMat3 a r rho Phi).transpose +
            OmegaMat3 0 1) := by
          rw [smul_add, smul_add]; abel
    _ = sF2 • SigFund3 a r rho Phi + se2 • SigEps3 a r Phi := by rw [hF, hE]

/-- Stationary EMA variance `V_r(Φ) = Σ_{33}(Φ)`. -/
noncomputable def V_r (a r rho sF2 se2 Phi : ℝ) : ℝ :=
  sF2 * s33_F a r rho Phi + se2 * s33_e a r Phi

/-- Noise component of `C_r(Φ) = E[y_t Δp_{t+1}]`. -/
noncomputable def C_e (a r Phi : ℝ) : ℝ :=
  (2 * Phi ^ 2 + Phi * a * r + 3 * Phi * a + Phi * r - 3 * Phi + a ^ 2 * r + a ^ 2 - a * r - a) /
    ((1 - a * r - Phi) * (2 * Phi + a * r + a + r + 1))

/-- Fundamental component of `C_r(Φ) = E[y_t Δp_{t+1}]`. -/
noncomputable def C_F (a r rho Phi : ℝ) : ℝ :=
  (2 * Phi ^ 2 * a * rho ^ 3 - Phi ^ 2 * a * rho ^ 2 - Phi ^ 2 * a * rho + 2 * Phi ^ 2 * a -
      Phi ^ 2 * rho ^ 2 - Phi ^ 2 * rho + 3 * Phi * a ^ 2 * r * rho ^ 3 - Phi * a ^ 2 * r * rho +
      Phi * a ^ 2 * r + Phi * a ^ 2 * rho ^ 3 - Phi * a ^ 2 * rho ^ 2 + Phi * a ^ 2 +
      Phi * a * r * rho ^ 3 - 3 * Phi * a * r * rho ^ 2 - Phi * a * r * rho + Phi * a * r -
      Phi * a * rho ^ 3 - 2 * Phi * a * rho ^ 2 + Phi * a * rho - Phi * r * rho ^ 2 +
      Phi * rho ^ 2 + Phi * rho - Phi + a ^ 3 * r ^ 2 * rho ^ 3 + a ^ 3 * r * rho ^ 3 +
      a ^ 2 * r ^ 2 * rho ^ 3 - a ^ 2 * r ^ 2 * rho ^ 2 - a ^ 2 * r * rho ^ 2 - a ^ 2 * rho ^ 3 -
      a * r ^ 2 * rho ^ 2 - a * r * rho ^ 3 - a * rho ^ 3 + a * rho ^ 2 + r * rho ^ 2 + rho ^ 2) /
    ((1 - rho ^ 2) * (1 - a * r - Phi) * (2 * Phi + a * r + a + r + 1) * denomPhi a r rho Phi)

/-- Stationary profitability covariance `C_r(Φ) = E[y_t Δp_{t+1}]`. -/
noncomputable def C_r (a r rho sF2 se2 Phi : ℝ) : ℝ :=
  sF2 * C_F a r rho Phi + se2 * C_e a r Phi

/-- Normalized profitability ratio `R_r(Φ) = C_r(Φ) / V_r(Φ)`. -/
noncomputable def R_r (a r rho sF2 se2 Phi : ℝ) : ℝ :=
  C_r a r rho sF2 se2 Phi / V_r a r rho sF2 se2 Phi

/-- Exact match between `C_r(Φ)` and `c_dpᵀ (H(Φ) Σ(Φ))_{·,3}`. -/
theorem C_r_eq_from_lyapunov {a r rho sF2 se2 Phi : ℝ} (ha : a ≠ 1) (hr : r ≠ 1)
    (hrho : 1 - rho ^ 2 ≠ 0) (h1 : 1 - a * r - Phi ≠ 0)
    (h2 : 2 * Phi + a * r + a + r + 1 ≠ 0) (hD : denomPhi a r rho Phi ≠ 0) :
    rho * (HMat3 a r rho Phi * SigFull3 a r rho sF2 se2 Phi) 0 2 +
      (a - 1) * (HMat3 a r rho Phi * SigFull3 a r rho sF2 se2 Phi) 1 2 +
      Phi * (HMat3 a r rho Phi * SigFull3 a r rho sF2 se2 Phi) 2 2 =
      C_r a r rho sF2 se2 Phi := by
  have ha' : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  have hr' : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  have h2_s : 1 + a + a * r + Phi * 2 + r ≠ 0 := by convert h2 using 1; ring
  have hD_s : 1 - rho * Phi - rho * a - rho * r + rho ^ 2 * Phi + rho ^ 2 * a * r ≠ 0 := by
    unfold denomPhi at hD; convert hD using 1; ring
  have hDel : DeltaDen3 a r rho Phi ≠ 0 := by
    unfold DeltaDen3 phiMax
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr' hrho) h1) h2) hD
  set d2 := 2 * Phi + a * r + a + r + 1
  have hd2_ne : d2 ≠ 0 := h2
  set dPhi := denomPhi a r rho Phi
  have hdPhi_ne : dPhi ≠ 0 := hD
  simp [HMat3, stateMatrix, SigFull3, SigFund3, SigEps3, Matrix.mul_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  dsimp only [C_r, C_F, C_e, s11_F, s12_F, s13_F, s22_F, s23_F, s33_F, s22_e, s23_e, s33_e,
    DeltaDen3, phiMax]
  try rw [show denomPhi a r rho Phi = dPhi from rfl]
  try rw [show 2 * Phi + a * r + a + r + 1 = d2 from rfl]
  field_simp
  try dsimp only [d2, dPhi]
  try unfold denomPhi
  ring

/-! ## 2. Lemma 6.2 Derived Directly from Lyapunov -/

/-- **Lemma 6.2 (derived from Lyapunov):** `C_r(0)` equals `covZero a r ρ_F σ_F σ_ε`. -/
theorem lyapunov_C0_eq_covZero {a r rho sF se : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    C_r a r rho (sF ^ 2) (se ^ 2) 0 = covZero a r rho sF se := by
  have ha' : 1 + a ≠ 0 := by linarith
  have hr' : 1 + r ≠ 0 := by linarith
  have hrho : 1 - rho ^ 2 ≠ 0 := by nlinarith
  have har : 1 - a * r ≠ 0 := by nlinarith
  have hrr : 1 - r * rho ≠ 0 := by nlinarith
  have harho : 1 - a * rho ≠ 0 := by nlinarith
  have hden2 : 2 * (0 : ℝ) + a * r + a + r + 1 ≠ 0 := by nlinarith
  have hD0 : denomPhi a r rho 0 ≠ 0 := by
    unfold denomPhi; simp only [zero_mul, sub_zero]; exact mul_ne_zero harho hrr
  unfold C_r C_F C_e denomPhi covZero
  have h1r : 1 - r ≠ 0 := by linarith
  have hden2' : 2 * (0 : ℝ) + a * r + a + r + 1 ≠ 0 := hden2
  have hD0_s : 1 + a * r * rho ^ 2 - a * rho - r * rho ≠ 0 := by
    have heq : 1 + a * r * rho ^ 2 - a * rho - r * rho = (1 - a * rho) * (1 - r * rho) := by ring
    rw [heq]; exact mul_ne_zero harho hrr
  field_simp
  try field_simp
  ring

/-! ## 3. Theorem 6.3 Pole Residue, Universal Limits, and Direct Regime I Equilibrium -/

/-- **Theorem 6.3 (exact simple-pole residue from Lyapunov):**
`lim_{Φ → Φ_max⁻} (Φ_max - Φ) V_r(Φ) = C_+`. -/
theorem lyapunov_V_pole_residue {a r rho sF se : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    Tendsto (fun Phi => (phiMax a r - Phi) * V_r a r rho (sF ^ 2) (se ^ 2) Phi)
      (𝓝[<] phiMax a r) (𝓝 (residueCPlus a r rho sF se)) := by
  let g : ℝ → ℝ := fun Phi =>
    sF ^ 2 * ((Phi ^ 2 * a * rho ^ 2 + Phi ^ 2 * a * rho - Phi ^ 2 * rho ^ 2 - Phi ^ 2 * rho +
        2 * Phi * a ^ 2 * r * rho ^ 2 + Phi * a ^ 2 * r * rho + Phi * a ^ 2 * rho -
        2 * Phi * a * r * rho - Phi * a * rho ^ 2 - Phi * a - Phi * r * rho - Phi * rho ^ 2 +
        Phi * rho + Phi + a ^ 3 * r ^ 2 * rho ^ 2 + a ^ 3 * r * rho + a ^ 2 * r ^ 2 * rho ^ 2 -
        a ^ 2 * r ^ 2 * rho - a ^ 2 * r * rho ^ 2 + a ^ 2 * r * rho - a ^ 2 * r - a ^ 2 * rho -
        a * r ^ 2 * rho - a * r * rho ^ 2 + a * r * rho - a * r - a * rho + a + r * rho + 1) /
      ((1 - r) * (1 - rho ^ 2) * (2 * Phi + a * r + a + r + 1) * denomPhi a r rho Phi)) +
    se ^ 2 * (2 / (2 * Phi + a * r + a + r + 1))
  have hden2 : 2 * phiMax a r + a * r + a + r + 1 ≠ 0 := by unfold phiMax; nlinarith
  have hDmax : denomPhi a r rho (phiMax a r) ≠ 0 := by
    unfold denomPhi phiMax
    have h1 : 0 < (1 - rho) ^ 2 + rho * (1 - a) * (1 - r) := by
      have : 0 < (1 - rho) ^ 2 := sq_pos_of_pos (by linarith)
      have : 0 < rho * (1 - a) * (1 - r) := mul_pos (mul_pos hrho0 (by linarith)) (by linarith)
      linarith
    have hid : (1 - a * rho) * (1 - r * rho) - (1 - a * r) * rho * (1 - rho) =
        (1 - rho) ^ 2 + rho * (1 - a) * (1 - r) := by ring
    linarith
  have hr1' : 1 - r ≠ 0 := by linarith
  have hrho' : 1 - rho ^ 2 ≠ 0 := by nlinarith
  have hg_val : g (phiMax a r) = residueCPlus a r rho sF se := by
    dsimp only [g]
    unfold residueCPlus phiMax denomPhi at *
    have h3 : 3 + a + r - a * r ≠ 0 := by nlinarith
    have h4 : (1 - rho) ^ 2 + rho * (1 - a) * (1 - r) ≠ 0 := by
      have hsq : 0 < (1 - rho) ^ 2 := sq_pos_of_pos (by linarith)
      have hmul : 0 < rho * (1 - a) * (1 - r) := mul_pos (mul_pos hrho0 (by linarith)) (by linarith)
      linarith
    have hDrew : (1 - a * rho) * (1 - r * rho) - (1 - a * r) * rho * (1 - rho) =
        (1 - rho) ^ 2 + rho * (1 - a) * (1 - r) := by ring
    have h2phi : 2 * (1 - a * r) + a * r + a + r + 1 = 3 + a + r - a * r := by ring
    have h4_nf := h4; ring_nf at h4_nf
    rw [hDrew, h2phi]
    try field_simp
    try field_simp
    ring
  have hg_cont : ContinuousAt g (phiMax a r) := by
    dsimp only [g, denomPhi]
    have hden_ne : (1 - r) * (1 - rho ^ 2) * (2 * phiMax a r + a * r + a + r + 1) *
        ((1 - a * rho) * (1 - r * rho) - phiMax a r * rho * (1 - rho)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hr1' hrho') hden2) hDmax
    fun_prop (disch := assumption)
  have heq : (fun Phi => (phiMax a r - Phi) * V_r a r rho (sF ^ 2) (se ^ 2) Phi) =ᶠ[𝓝[<] phiMax a r] g := by
    filter_upwards [self_mem_nhdsWithin] with Phi hPhi
    have hne : phiMax a r - Phi ≠ 0 := sub_ne_zero.mpr (ne_of_gt hPhi)
    dsimp only [g]
    unfold V_r s33_F s33_e DeltaDen3 phiMax at *
    field_simp [hne]
  rw [← hg_val]
  exact (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm

/-- **Theorem 6.3 (universal upper limit from Lyapunov):**
`lim_{Φ → Φ_max⁻} R_r(Φ) = Λ_ai(a, r)`. -/
theorem lyapunov_R_upper_limit {a r rho sF se : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hrho0 : 0 < rho) (hrho1 : rho < 1)
    (hsF : 0 < sF) (hse : 0 < se) :
    Tendsto (fun Phi => R_r a r rho (sF ^ 2) (se ^ 2) Phi)
      (𝓝[<] phiMax a r) (𝓝 (lambdaAI a r)) := by
  let gC : ℝ → ℝ := fun Phi =>
    sF ^ 2 * ((2 * Phi ^ 2 * a * rho ^ 3 - Phi ^ 2 * a * rho ^ 2 - Phi ^ 2 * a * rho + 2 * Phi ^ 2 * a -
        Phi ^ 2 * rho ^ 2 - Phi ^ 2 * rho + 3 * Phi * a ^ 2 * r * rho ^ 3 - Phi * a ^ 2 * r * rho +
        Phi * a ^ 2 * r + Phi * a ^ 2 * rho ^ 3 - Phi * a ^ 2 * rho ^ 2 + Phi * a ^ 2 +
        Phi * a * r * rho ^ 3 - 3 * Phi * a * r * rho ^ 2 - Phi * a * r * rho + Phi * a * r -
        Phi * a * rho ^ 3 - 2 * Phi * a * rho ^ 2 + Phi * a * rho - Phi * r * rho ^ 2 +
        Phi * rho ^ 2 + Phi * rho - Phi + a ^ 3 * r ^ 2 * rho ^ 3 + a ^ 3 * r * rho ^ 3 +
        a ^ 2 * r ^ 2 * rho ^ 3 - a ^ 2 * r ^ 2 * rho ^ 2 - a ^ 2 * r * rho ^ 2 - a ^ 2 * rho ^ 3 -
        a * r ^ 2 * rho ^ 2 - a * r * rho ^ 3 - a * rho ^ 3 + a * rho ^ 2 + r * rho ^ 2 + rho ^ 2) /
      ((1 - rho ^ 2) * (2 * Phi + a * r + a + r + 1) * denomPhi a r rho Phi)) +
    se ^ 2 * ((2 * Phi ^ 2 + Phi * a * r + 3 * Phi * a + Phi * r - 3 * Phi + a ^ 2 * r + a ^ 2 -
        a * r - a) / (2 * Phi + a * r + a + r + 1))
  have hden2 : 2 * phiMax a r + a * r + a + r + 1 ≠ 0 := by unfold phiMax; nlinarith
  have hDmax : denomPhi a r rho (phiMax a r) ≠ 0 := by
    unfold denomPhi phiMax
    have h1 : 0 < (1 - rho) ^ 2 + rho * (1 - a) * (1 - r) := by
      have : 0 < (1 - rho) ^ 2 := sq_pos_of_pos (by linarith)
      have : 0 < rho * (1 - a) * (1 - r) := mul_pos (mul_pos hrho0 (by linarith)) (by linarith)
      linarith
    have hid : (1 - a * rho) * (1 - r * rho) - (1 - a * r) * rho * (1 - rho) =
        (1 - rho) ^ 2 + rho * (1 - a) * (1 - r) := by ring
    linarith
  have hr1' : 1 - r ≠ 0 := by linarith
  have hrho' : 1 - rho ^ 2 ≠ 0 := by nlinarith
  have hgC_val : gC (phiMax a r) = lambdaAI a r * residueCPlus a r rho sF se := by
    dsimp only [gC]
    unfold lambdaAI residueCPlus phiMax denomPhi at *
    have h3 : 3 + a + r - a * r ≠ 0 := by nlinarith
    have h4 : (1 - rho) ^ 2 + rho * (1 - a) * (1 - r) ≠ 0 := by
      have hsq : 0 < (1 - rho) ^ 2 := sq_pos_of_pos (by linarith)
      have hmul : 0 < rho * (1 - a) * (1 - r) := mul_pos (mul_pos hrho0 (by linarith)) (by linarith)
      linarith
    have hDrew : (1 - a * rho) * (1 - r * rho) - (1 - a * r) * rho * (1 - rho) =
        (1 - rho) ^ 2 + rho * (1 - a) * (1 - r) := by ring
    have h2phi : 2 * (1 - a * r) + a * r + a + r + 1 = 3 + a + r - a * r := by ring
    have h4_nf := h4; ring_nf at h4_nf
    rw [hDrew, h2phi]
    try field_simp
    try field_simp
    ring
  have hgC_cont : ContinuousAt gC (phiMax a r) := by
    dsimp only [gC, denomPhi]
    have hden_ne : (1 - rho ^ 2) * (2 * phiMax a r + a * r + a + r + 1) *
        ((1 - a * rho) * (1 - r * rho) - phiMax a r * rho * (1 - rho)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hrho' hden2) hDmax
    fun_prop (disch := assumption)
  have hC_lim : Tendsto (fun Phi => (phiMax a r - Phi) * C_r a r rho (sF ^ 2) (se ^ 2) Phi)
      (𝓝[<] phiMax a r) (𝓝 (lambdaAI a r * residueCPlus a r rho sF se)) := by
    have heq : (fun Phi => (phiMax a r - Phi) * C_r a r rho (sF ^ 2) (se ^ 2) Phi) =ᶠ[𝓝[<] phiMax a r] gC := by
      filter_upwards [self_mem_nhdsWithin] with Phi hPhi
      have hne : phiMax a r - Phi ≠ 0 := sub_ne_zero.mpr (ne_of_gt hPhi)
      dsimp only [gC]
      unfold C_r C_F C_e phiMax at *
      field_simp [hne]
    rw [← hgC_val]
    exact (hgC_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
  have hV_lim := lyapunov_V_pole_residue (sF := sF) (se := se) ha0 ha1 hr0 hr1 hrho0 hrho1
  have hCp_ne : residueCPlus a r rho sF se ≠ 0 :=
    ne_of_gt (thm_adapt_phase_residue_pos a r rho sF se ha0 ha1 hr0 hr1 hrho0 hrho1 hsF hse)
  have hdiv : Tendsto
      (fun Phi => ((phiMax a r - Phi) * C_r a r rho (sF ^ 2) (se ^ 2) Phi) /
        ((phiMax a r - Phi) * V_r a r rho (sF ^ 2) (se ^ 2) Phi))
      (𝓝[<] phiMax a r) (𝓝 (lambdaAI a r)) := by
    have := hC_lim.div hV_lim hCp_ne
    rwa [mul_div_cancel_right₀ _ hCp_ne] at this
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Phi hPhi
  have hne : phiMax a r - Phi ≠ 0 := sub_ne_zero.mpr (ne_of_gt hPhi)
  unfold R_r
  exact mul_div_mul_left _ _ hne

/-- **Theorem 6.3 (universal lower limit from Lyapunov):**
`lim_{Φ → Φ_min⁺} R_r(Φ) = 1 + r`. -/
theorem lyapunov_R_lower_limit {a r rho sF se : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hrho0 : 0 < rho) (hrho1 : rho < 1)
    (hsF : 0 < sF) (hse : 0 < se) :
    Tendsto (fun Phi => R_r a r rho (sF ^ 2) (se ^ 2) Phi)
      (𝓝[>] phiMin a r) (𝓝 (1 + r)) := by
  let gV : ℝ → ℝ := fun Phi =>
    sF ^ 2 * ((Phi ^ 2 * a * rho ^ 2 + Phi ^ 2 * a * rho - Phi ^ 2 * rho ^ 2 - Phi ^ 2 * rho +
        2 * Phi * a ^ 2 * r * rho ^ 2 + Phi * a ^ 2 * r * rho + Phi * a ^ 2 * rho -
        2 * Phi * a * r * rho - Phi * a * rho ^ 2 - Phi * a - Phi * r * rho - Phi * rho ^ 2 +
        Phi * rho + Phi + a ^ 3 * r ^ 2 * rho ^ 2 + a ^ 3 * r * rho + a ^ 2 * r ^ 2 * rho ^ 2 -
        a ^ 2 * r ^ 2 * rho - a ^ 2 * r * rho ^ 2 + a ^ 2 * r * rho - a ^ 2 * r - a ^ 2 * rho -
        a * r ^ 2 * rho - a * r * rho ^ 2 + a * r * rho - a * r - a * rho + a + r * rho + 1) /
      ((1 - r) * (1 - rho ^ 2) * (1 - a * r - Phi) * denomPhi a r rho Phi)) +
    se ^ 2 * (2 / (1 - a * r - Phi))
  let gC : ℝ → ℝ := fun Phi =>
    sF ^ 2 * ((2 * Phi ^ 2 * a * rho ^ 3 - Phi ^ 2 * a * rho ^ 2 - Phi ^ 2 * a * rho + 2 * Phi ^ 2 * a -
        Phi ^ 2 * rho ^ 2 - Phi ^ 2 * rho + 3 * Phi * a ^ 2 * r * rho ^ 3 - Phi * a ^ 2 * r * rho +
        Phi * a ^ 2 * r + Phi * a ^ 2 * rho ^ 3 - Phi * a ^ 2 * rho ^ 2 + Phi * a ^ 2 +
        Phi * a * r * rho ^ 3 - 3 * Phi * a * r * rho ^ 2 - Phi * a * r * rho + Phi * a * r -
        Phi * a * rho ^ 3 - 2 * Phi * a * rho ^ 2 + Phi * a * rho - Phi * r * rho ^ 2 +
        Phi * rho ^ 2 + Phi * rho - Phi + a ^ 3 * r ^ 2 * rho ^ 3 + a ^ 3 * r * rho ^ 3 +
        a ^ 2 * r ^ 2 * rho ^ 3 - a ^ 2 * r ^ 2 * rho ^ 2 - a ^ 2 * r * rho ^ 2 - a ^ 2 * rho ^ 3 -
        a * r ^ 2 * rho ^ 2 - a * r * rho ^ 3 - a * rho ^ 3 + a * rho ^ 2 + r * rho ^ 2 + rho ^ 2) /
      ((1 - rho ^ 2) * (1 - a * r - Phi) * denomPhi a r rho Phi)) +
    se ^ 2 * ((2 * Phi ^ 2 + Phi * a * r + 3 * Phi * a + Phi * r - 3 * Phi + a ^ 2 * r + a ^ 2 -
        a * r - a) / (1 - a * r - Phi))
  have hPhi_lt : phiMin a r < phiMax a r := by unfold phiMin phiMax; nlinarith
  have h1min : 1 - a * r - phiMin a r ≠ 0 := by
    unfold phiMin phiMax at hPhi_lt; unfold phiMin; linarith
  have hDmin : denomPhi a r rho (phiMin a r) ≠ 0 :=
    ne_of_gt (lt_trans (thm_adapt_phase_denom_pos a r rho (phiMin a r) ha0 ha1 hr0 hr1 hrho0 hrho1 hPhi_lt).1
      (thm_adapt_phase_denom_pos a r rho (phiMin a r) ha0 ha1 hr0 hr1 hrho0 hrho1 hPhi_lt).2)
  have hr1' : 1 - r ≠ 0 := by linarith
  have hrho' : 1 - rho ^ 2 ≠ 0 := by nlinarith
  have hgV_pos : 0 < gV (phiMin a r) := by
    have h3 : 3 + a + r - a * r ≠ 0 := by nlinarith
    have hrho1 : 1 + rho ≠ 0 := by linarith
    have hgV_eq : gV (phiMin a r) =
        (sF ^ 2 * (1 + a) ^ 2 + 4 * se ^ 2 * (1 + rho) ^ 2) /
          ((1 + rho) ^ 2 * (3 + a + r - a * r)) := by
      dsimp only [gV]
      set dPhi := denomPhi a r rho (phiMin a r)
      set d1 := 1 - a * r - phiMin a r
      set d3 := 3 + a + r - a * r
      field_simp
      dsimp only [dPhi, d1, d3]
      unfold denomPhi phiMin
      ring
    rw [hgV_eq]
    have hnum_pos : 0 < sF ^ 2 * (1 + a) ^ 2 + 4 * se ^ 2 * (1 + rho) ^ 2 := by positivity
    have hden_pos : 0 < (1 + rho) ^ 2 * (3 + a + r - a * r) := by
      have : 0 < 3 + a + r - a * r := by nlinarith
      positivity
    exact div_pos hnum_pos hden_pos
  have hgC_eq : gC (phiMin a r) = (1 + r) * gV (phiMin a r) := by
    dsimp only [gC, gV]
    unfold phiMin denomPhi at *
    field_simp [hr1', hrho', h1min, hDmin]
    ring
  have hgV_cont : ContinuousAt gV (phiMin a r) := by
    dsimp only [gV, denomPhi]
    have hden_ne : (1 - r) * (1 - rho ^ 2) * (1 - a * r - phiMin a r) *
        ((1 - a * rho) * (1 - r * rho) - phiMin a r * rho * (1 - rho)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hr1' hrho') h1min) hDmin
    fun_prop (disch := assumption)
  have hgC_cont : ContinuousAt gC (phiMin a r) := by
    dsimp only [gC, denomPhi]
    have hden_ne : (1 - rho ^ 2) * (1 - a * r - phiMin a r) *
        ((1 - a * rho) * (1 - r * rho) - phiMin a r * rho * (1 - rho)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hrho' h1min) hDmin
    fun_prop (disch := assumption)
  have hV_lim : Tendsto (fun Phi => (2 * Phi + a * r + a + r + 1) * V_r a r rho (sF ^ 2) (se ^ 2) Phi)
      (𝓝[>] phiMin a r) (𝓝 (gV (phiMin a r))) := by
    have heq : (fun Phi => (2 * Phi + a * r + a + r + 1) * V_r a r rho (sF ^ 2) (se ^ 2) Phi) =ᶠ[𝓝[>] phiMin a r] gV := by
      filter_upwards [self_mem_nhdsWithin] with Phi hPhi
      have hne : 2 * Phi + a * r + a + r + 1 ≠ 0 := by
        have hgt : phiMin a r < Phi := hPhi
        unfold phiMin at hgt; linarith
      dsimp only [gV]
      unfold V_r s33_F s33_e DeltaDen3 phiMax at *
      field_simp [hne]
    exact (hgV_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
  have hC_lim : Tendsto (fun Phi => (2 * Phi + a * r + a + r + 1) * C_r a r rho (sF ^ 2) (se ^ 2) Phi)
      (𝓝[>] phiMin a r) (𝓝 ((1 + r) * gV (phiMin a r))) := by
    have heq : (fun Phi => (2 * Phi + a * r + a + r + 1) * C_r a r rho (sF ^ 2) (se ^ 2) Phi) =ᶠ[𝓝[>] phiMin a r] gC := by
      filter_upwards [self_mem_nhdsWithin] with Phi hPhi
      have hne : 2 * Phi + a * r + a + r + 1 ≠ 0 := by
        have hgt : phiMin a r < Phi := hPhi
        unfold phiMin at hgt; linarith
      dsimp only [gC]
      unfold C_r C_F C_e at *
      field_simp [hne]
    rw [← hgC_eq]
    exact (hgC_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
  have hgV_ne : gV (phiMin a r) ≠ 0 := ne_of_gt hgV_pos
  have hdiv : Tendsto
      (fun Phi => ((2 * Phi + a * r + a + r + 1) * C_r a r rho (sF ^ 2) (se ^ 2) Phi) /
        ((2 * Phi + a * r + a + r + 1) * V_r a r rho (sF ^ 2) (se ^ 2) Phi))
      (𝓝[>] phiMin a r) (𝓝 (1 + r)) := by
    have := hC_lim.div hV_lim hgV_ne
    rwa [mul_div_cancel_right₀ _ hgV_ne] at this
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Phi hPhi
  have hne : 2 * Phi + a * r + a + r + 1 ≠ 0 := by
    have hgt : phiMin a r < Phi := hPhi
    unfold phiMin at hgt; linarith
  unfold R_r
  exact mul_div_mul_left _ _ hne

/-- **Theorem 6.3 (Direct Regime I Equilibrium for True Lyapunov `R_r`):**
When `a ≤ a_crit(r)` and `V_r(Φ) ≠ 0` on `(Φ_min, Φ_max)`, the true Lyapunov drift
`R_r(Φ) - φ_eff Φ` vanishes at an interior equilibrium `Φ* ∈ (Φ_min, Φ_max)`. -/
theorem lyapunov_regime1_interior_eq {a r rho sF se phi_eff : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hrho0 : 0 < rho) (hrho1 : rho < 1) (hsF : 0 < sF) (hse : 0 < se)
    (hphi : 0 < phi_eff) (hreg1 : a ≤ aCrit r)
    (hVne : ∀ Phi ∈ Set.Ioo (phiMin a r) (phiMax a r), V_r a r rho (sF ^ 2) (se ^ 2) Phi ≠ 0) :
    ∃ PhiStar ∈ Set.Ioo (phiMin a r) (phiMax a r),
      R_r a r rho (sF ^ 2) (se ^ 2) PhiStar = phi_eff * PhiStar := by
  have hLam : lambdaAI a r ≤ 0 := (thm_adapt_phase_sign_iff a r ha0 hr0 hr1).1.mpr hreg1
  have hPhiMin_neg : phiMin a r < 0 := by unfold phiMin; nlinarith
  have hPhiMax_pos : 0 < phiMax a r := by unfold phiMax; nlinarith
  have hlim_lo : Tendsto (fun Phi => R_r a r rho (sF ^ 2) (se ^ 2) Phi - phi_eff * Phi)
      (𝓝[>] phiMin a r) (𝓝 (1 + r - phi_eff * phiMin a r)) :=
    (lyapunov_R_lower_limit ha0 ha1 hr0 hr1 hrho0 hrho1 hsF hse).sub
      ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim_hi : Tendsto (fun Phi => R_r a r rho (sF ^ 2) (se ^ 2) Phi - phi_eff * Phi)
      (𝓝[<] phiMax a r) (𝓝 (lambdaAI a r - phi_eff * phiMax a r)) :=
    (lyapunov_R_upper_limit ha0 ha1 hr0 hr1 hrho0 hrho1 hsF hse).sub
      ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlo_pos : 0 < 1 + r - phi_eff * phiMin a r := by nlinarith
  have hhi_neg : lambdaAI a r - phi_eff * phiMax a r < 0 := by nlinarith
  have hev_lo : ∀ᶠ Phi in 𝓝[>] phiMin a r, 0 < R_r a r rho (sF ^ 2) (se ^ 2) Phi - phi_eff * Phi :=
    hlim_lo.eventually (lt_mem_nhds hlo_pos)
  have hev_hi : ∀ᶠ Phi in 𝓝[<] phiMax a r, R_r a r rho (sF ^ 2) (se ^ 2) Phi - phi_eff * Phi < 0 :=
    hlim_hi.eventually (gt_mem_nhds hhi_neg)
  have hmid_lo : ∀ᶠ Phi in 𝓝[>] phiMin a r, Phi < 0 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hPhiMin_neg)
  have hmid_hi : ∀ᶠ Phi in 𝓝[<] phiMax a r, 0 < Phi :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hPhiMax_pos)
  have hself_lo : ∀ᶠ Phi in 𝓝[>] phiMin a r, phiMin a r < Phi := self_mem_nhdsWithin
  have hself_hi : ∀ᶠ Phi in 𝓝[<] phiMax a r, Phi < phiMax a r := self_mem_nhdsWithin
  obtain ⟨p1, hp1_gt, hp1_pos, hp1_lt0⟩ := (hself_lo.and (hev_lo.and hmid_lo)).exists
  obtain ⟨p2, hp2_lt, hp2_neg, hp2_gt0⟩ := (hself_hi.and (hev_hi.and hmid_hi)).exists
  have hp12 : p1 ≤ p2 := le_of_lt (lt_trans hp1_lt0 hp2_gt0)
  have hsub : Set.Icc p1 p2 ⊆ Set.Ioo (phiMin a r) (phiMax a r) := fun x hx =>
    ⟨lt_of_lt_of_le hp1_gt hx.1, lt_of_le_of_lt hx.2 hp2_lt⟩
  have hcont : ContinuousOn (fun Phi => R_r a r rho (sF ^ 2) (se ^ 2) Phi - phi_eff * Phi)
      (Set.Ioo (phiMin a r) (phiMax a r)) := by
    intro Phi hPhi
    have h1 : 1 - a * r - Phi ≠ 0 := by unfold phiMax at hPhi; linarith [hPhi.2]
    have h2 : 2 * Phi + a * r + a + r + 1 ≠ 0 := by unfold phiMin at hPhi; linarith [hPhi.1]
    have hD : denomPhi a r rho Phi ≠ 0 :=
      ne_of_gt (lt_trans (thm_adapt_phase_denom_pos a r rho Phi ha0 ha1 hr0 hr1 hrho0 hrho1 hPhi.2).1
        (thm_adapt_phase_denom_pos a r rho Phi ha0 ha1 hr0 hr1 hrho0 hrho1 hPhi.2).2)
    have hr1' : 1 - r ≠ 0 := by linarith
    have hrho' : 1 - rho ^ 2 ≠ 0 := by nlinarith
    have hV : V_r a r rho (sF ^ 2) (se ^ 2) Phi ≠ 0 := hVne Phi hPhi
    have hC_cont : ContinuousAt (C_r a r rho (sF ^ 2) (se ^ 2)) Phi := by
      unfold C_r C_F C_e denomPhi at *
      have hdenF : (1 - rho ^ 2) * (1 - a * r - Phi) * (2 * Phi + a * r + a + r + 1) *
          ((1 - a * rho) * (1 - r * rho) - Phi * rho * (1 - rho)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hrho' h1) h2) hD
      have hdenE : (1 - a * r - Phi) * (2 * Phi + a * r + a + r + 1) ≠ 0 := mul_ne_zero h1 h2
      fun_prop (disch := assumption)
    have hV_cont : ContinuousAt (V_r a r rho (sF ^ 2) (se ^ 2)) Phi := by
      unfold V_r s33_F s33_e DeltaDen3 phiMax denomPhi at *
      have hdenF : (1 - r) * (1 - rho ^ 2) * (1 - a * r - Phi) * (2 * Phi + a * r + a + r + 1) *
          ((1 - a * rho) * (1 - r * rho) - Phi * rho * (1 - rho)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr1' hrho') h1) h2) hD
      have hdenE : (1 - a * r - Phi) * (2 * Phi + a * r + a + r + 1) ≠ 0 := mul_ne_zero h1 h2
      fun_prop (disch := assumption)
    exact ((hC_cont.div hV_cont hV).sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (R_r a r rho (sF ^ 2) (se ^ 2) p2 - phi_eff * p2)
      (R_r a r rho (sF ^ 2) (se ^ 2) p1 - phi_eff * p1) := ⟨le_of_lt hp2_neg, le_of_lt hp1_pos⟩
  obtain ⟨PhiStar, hmem, hzero⟩ := intermediate_value_Icc' hp12 (hcont.mono hsub) h0_mem
  exact ⟨PhiStar, hsub hmem, sub_eq_zero.mp hzero⟩

/-! ## 4. Lemma 6.1: Jury Conditions Imply Complex Schur Stability (`‖z‖ < 1`) -/

/-- **Lemma 6.1 (Jury-to-Schur over `ℂ`):**
If a real quadratic `q(z) = z² + b z + c` satisfies `1 + b + c > 0`, `1 - b + c > 0`, and `c < 1`,
then every complex root `z : ℂ` of `z² + b z + c = 0` satisfies `‖z‖ < 1`. -/
theorem jury_implies_schur_complex {b c : ℝ} (h1 : 0 < 1 + b + c)
    (hm1 : 0 < 1 - b + c) (hc : c < 1) {z : ℂ}
    (hroot : z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) : ‖z‖ < 1 := by
  have hdisc : b ^ 2 - 4 * c < 0 ∨ 0 ≤ b ^ 2 - 4 * c := lt_or_ge _ _
  rcases hdisc with hneg | hnn
  · -- Complex conjugate roots: `z.re = -b / 2` and `‖z‖² = c < 1`.
    have him : z.im ≠ 0 := by
      intro him0
      have hz := congr_arg Complex.re hroot
      simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, sq, him0, mul_zero] at hz
      nlinarith [sq_nonneg (2 * z.re + b)]
    have him_sq : (z ^ 2 + (b : ℂ) * z + (c : ℂ)).im = (2 * z.re + b) * z.im := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, sq]
      ring
    have hre_val : 2 * z.re + b = 0 := by
      have hz := congr_arg Complex.im hroot
      rw [him_sq, Complex.zero_im] at hz
      exact (mul_eq_zero.mp hz).resolve_right him
    have hre_eq : z.re = -b / 2 := by linarith
    have hzre : (z ^ 2 + (b : ℂ) * z + (c : ℂ)).re = z.re ^ 2 - z.im ^ 2 + b * z.re + c := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, sq]
    have hnsq : z.re ^ 2 + z.im ^ 2 = c := by
      have hz := congr_arg Complex.re hroot
      rw [hzre, Complex.zero_re, hre_eq] at hz
      rw [hre_eq]
      linarith
    have hns : Complex.normSq z = c := by
      rw [Complex.normSq_apply, ← sq, ← sq, hnsq]
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hlt1 : Real.sqrt (z.re ^ 2 + z.im ^ 2) < 1 := by
      rw [hnsq, Real.sqrt_lt' one_pos]; linarith
    simpa [Complex.normSq_apply] using hlt1
  · -- Real roots (or `z` satisfies real quadratic): show `|z| < 1` if `z.im = 0`, or wait: can `z.im ≠ 0` when `b² - 4c ≥ 0`?
    by_cases him : z.im = 0
    · have hre : z.re ^ 2 + b * z.re + c = 0 := by
        have hz := congr_arg Complex.re hroot
        simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, sub_zero, sq, him, mul_zero] at hz
        linarith
      have habs : |z.re| < 1 := by
        rw [abs_lt]
        constructor
        · by_contra hle
          push Not at hle
          have h1c : (z.re + 1) * (z.re - 1) ≥ 0 := by nlinarith
          have : (1 - b + c) ≤ 0 := by nlinarith
          linarith
        · by_contra hge
          push Not at hge
          have : (1 + b + c) ≤ 0 := by nlinarith
          linarith
      have hnorm : ‖z‖ = |z.re| := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, him]
        simp [Real.sqrt_sq_eq_abs]
      linarith
    · have him_sq : (z ^ 2 + (b : ℂ) * z + (c : ℂ)).im = (2 * z.re + b) * z.im := by
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, sq]
        ring
      have hre_val : 2 * z.re + b = 0 := by
        have hz := congr_arg Complex.im hroot
        rw [him_sq, Complex.zero_im] at hz
        exact (mul_eq_zero.mp hz).resolve_right him
      have hzre : (z ^ 2 + (b : ℂ) * z + (c : ℂ)).re = z.re ^ 2 - z.im ^ 2 + b * z.re + c := by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, sq]
      have hz := congr_arg Complex.re hroot
      rw [hzre, Complex.zero_re] at hz
      have : 4 * z.im ^ 2 = -(b ^ 2 - 4 * c) := by nlinarith [hre_val]
      have : 0 < z.im ^ 2 := sq_pos_of_ne_zero him
      linarith

/-! ## 5. Theorem 6.3: Finite-Time ODE Escape & Square-Root Scaling -/

/-- **Theorem 6.3 (ODE finite-time escape):**
If `δ(t) > 0` satisfies `δ'(t) ≤ -γ / δ(t)` on `[0, T]` with `γ > 0`, then
`δ(T)² ≤ δ(0)² - 2 γ T` and `T < δ(0)² / (2 γ)`. -/
theorem adapt_ode_escape_bound {delta : ℝ → ℝ} {gamma T : ℝ}
    (hT : 0 ≤ T) (hgamma : 0 < gamma)
    (hpos : ∀ t ∈ Set.Icc 0 T, 0 < delta t)
    (hderiv : ∀ t ∈ Set.Icc 0 T, ∃ d, HasDerivAt delta d t ∧ d ≤ -gamma / delta t) :
    delta T ^ 2 ≤ delta 0 ^ 2 - 2 * gamma * T ∧ T < delta 0 ^ 2 / (2 * gamma) := by
  let g : ℝ → ℝ := fun t => delta t ^ 2 + 2 * gamma * t
  have hg_deriv : ∀ t ∈ Set.Icc 0 T, ∃ dg, HasDerivAt g dg t ∧ dg ≤ 0 := by
    intro t ht
    obtain ⟨d, hd, hle⟩ := hderiv t ht
    refine ⟨2 * delta t * d + 2 * gamma, ?_, ?_⟩
    · have h1 : HasDerivAt (fun s => delta s ^ 2) (2 * delta t * d) t := by
        have hmul := hd.mul hd
        convert hmul using 1
        · funext s; simp [Pi.mul_apply, sq]
        · ring
      have h2 : HasDerivAt (fun s => 2 * gamma * s) (2 * gamma) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * gamma)
      exact h1.add h2
    · have hdt : 0 < delta t := hpos t ht
      have hmul : delta t * d ≤ -gamma := by
        have := mul_le_mul_of_nonneg_left hle (le_of_lt hdt)
        rwa [mul_div_cancel₀ _ (ne_of_gt hdt)] at this
      linarith
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := fun t ht =>
    let ⟨_, hd, _⟩ := hg_deriv t ht
    hd.continuousAt.continuousWithinAt
  have hg_anti : g T ≤ g 0 := by
    by_contra hlt
    push Not at hlt
    have hTpos : 0 < T := lt_of_le_of_ne hT (by intro h; subst h; linarith)
    have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 T) := fun t ht =>
      let ⟨_, hd, _⟩ := hg_deriv t (Set.Ioo_subset_Icc_self ht)
      hd.differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope g hTpos hg_cont hdiff
    obtain ⟨dg, hdg, hdg_le⟩ := hg_deriv c (Set.Ioo_subset_Icc_self hc)
    have hdg_eq : deriv g c = dg := hdg.deriv
    have hslope_pos : 0 < (g T - g 0) / (T - 0) := div_pos (by linarith) (by linarith)
    linarith
  have hsq_le : delta T ^ 2 ≤ delta 0 ^ 2 - 2 * gamma * T := by
    dsimp only [g] at hg_anti; linarith
  have hT_lt : T < delta 0 ^ 2 / (2 * gamma) := by
    have hT_sq : 0 < delta T ^ 2 := sq_pos_of_pos (hpos T ⟨hT, le_rfl⟩)
    rw [lt_div_iff₀ (by positivity)]
    linarith
  exact ⟨hsq_le, hT_lt⟩

/-- **Theorem 6.3 (two-sided square-root scaling enclosure near `t*`):**
If `δ(t) > 0` on `[t_0, t*]` (`δ(t*) = 0`) satisfies
`-γ(1+ε)/δ(t) ≤ δ'(t) ≤ -γ(1-ε)/δ(t)` on `[t_0, t*]`, then for any `t ∈ [t_0, t*]`,
`2 γ (1 - ε)(t* - t) ≤ δ(t)² ≤ 2 γ (1 + ε)(t* - t)`. -/
theorem adapt_ode_sqrt_enclosure {delta : ℝ → ℝ} {gamma eps t t_star : ℝ}
    (ht : t ≤ t_star)
    (hpos : ∀ s ∈ Set.Ico t t_star, 0 < delta s)
    (hzero : delta t_star = 0)
    (hcont : ContinuousOn delta (Set.Icc t t_star))
    (hderiv : ∀ s ∈ Set.Ioo t t_star,
      ∃ d, HasDerivAt delta d s ∧ -gamma * (1 + eps) / delta s ≤ d ∧ d ≤ -gamma * (1 - eps) / delta s) :
    2 * gamma * (1 - eps) * (t_star - t) ≤ delta t ^ 2 ∧
      delta t ^ 2 ≤ 2 * gamma * (1 + eps) * (t_star - t) := by
  let gLo : ℝ → ℝ := fun s => delta s ^ 2 + 2 * gamma * (1 - eps) * s
  let gHi : ℝ → ℝ := fun s => delta s ^ 2 + 2 * gamma * (1 + eps) * s
  have hgLo_anti : gLo t_star ≤ gLo t := by
    by_contra hlt
    push Not at hlt
    have hlt' : t < t_star := lt_of_le_of_ne ht (by intro h; subst h; linarith)
    have hcontLo : ContinuousOn gLo (Set.Icc t t_star) :=
      (hcont.pow 2).add (continuousOn_const.mul continuousOn_id)
    have hdiffLo : DifferentiableOn ℝ gLo (Set.Ioo t t_star) := fun s hs => by
      obtain ⟨d, hd, _, _⟩ := hderiv s hs
      exact ((hd.pow 2).add ((hasDerivAt_id s).const_mul (2 * gamma * (1 - eps)))).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope gLo hlt' hcontLo hdiffLo
    obtain ⟨d, hd, _, hle⟩ := hderiv c hc
    have hdg : HasDerivAt gLo (2 * delta c * d + 2 * gamma * (1 - eps)) c := by
      have h1 : HasDerivAt (fun s => delta s ^ 2) (2 * delta c * d) c := by
        have hmul := hd.mul hd
        convert hmul using 1
        · funext s; simp [Pi.mul_apply, sq]
        · ring
      have h2 : HasDerivAt (fun s => 2 * gamma * (1 - eps) * s) (2 * gamma * (1 - eps)) c := by
        simpa using (hasDerivAt_id c).const_mul (2 * gamma * (1 - eps))
      exact h1.add h2
    have hdc : 0 < delta c := hpos c (Set.Ioo_subset_Ico_self hc)
    have hmul : delta c * d ≤ -gamma * (1 - eps) := by
      have := mul_le_mul_of_nonneg_left hle (le_of_lt hdc)
      rwa [mul_div_cancel₀ _ (ne_of_gt hdc)] at this
    have hslope : 0 < (gLo t_star - gLo t) / (t_star - t) := div_pos (by linarith) (by linarith)
    rw [← hc_eq, hdg.deriv] at hslope
    linarith
  have hgHi_mono : gHi t ≤ gHi t_star := by
    by_contra hlt
    push Not at hlt
    have hlt' : t < t_star := lt_of_le_of_ne ht (by intro h; subst h; linarith)
    have hcontHi : ContinuousOn gHi (Set.Icc t t_star) :=
      (hcont.pow 2).add (continuousOn_const.mul continuousOn_id)
    have hdiffHi : DifferentiableOn ℝ gHi (Set.Ioo t t_star) := fun s hs => by
      obtain ⟨d, hd, _, _⟩ := hderiv s hs
      exact ((hd.pow 2).add ((hasDerivAt_id s).const_mul (2 * gamma * (1 + eps)))).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope gHi hlt' hcontHi hdiffHi
    obtain ⟨d, hd, hge, _⟩ := hderiv c hc
    have hdg : HasDerivAt gHi (2 * delta c * d + 2 * gamma * (1 + eps)) c := by
      have h1 : HasDerivAt (fun s => delta s ^ 2) (2 * delta c * d) c := by
        have hmul := hd.mul hd
        convert hmul using 1
        · funext s; simp [Pi.mul_apply, sq]
        · ring
      have h2 : HasDerivAt (fun s => 2 * gamma * (1 + eps) * s) (2 * gamma * (1 + eps)) c := by
        simpa using (hasDerivAt_id c).const_mul (2 * gamma * (1 + eps))
      exact h1.add h2
    have hdc : 0 < delta c := hpos c (Set.Ioo_subset_Ico_self hc)
    have hmul : -gamma * (1 + eps) ≤ delta c * d := by
      have := mul_le_mul_of_nonneg_left hge (le_of_lt hdc)
      rwa [mul_div_cancel₀ _ (ne_of_gt hdc)] at this
    have hslope : (gHi t_star - gHi t) / (t_star - t) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    rw [← hc_eq, hdg.deriv] at hslope
    linarith
  dsimp only [gLo, gHi] at hgLo_anti hgHi_mono
  rw [hzero] at hgLo_anti hgHi_mono
  constructor <;> linarith

/-! ## 6. Theorem 6.6: `J → ∞` Rent Dissipation & Cartel Interiority -/

/-- **Theorem 6.6(3) (`J → ∞` 100% rent dissipation limit):**
If `Φ*(J) → Φ_0`, `C_r(Φ*(J)) → 0`, and `V_r(Φ*(J)) → V_0`, then aggregate net profit
`Π_tot(J) → 0` as `J → ∞`. -/
theorem adapt_rent_dissipation_tendsto {PhiStar C_val V_val : ℕ → ℝ} {Phi0 V0 c kappa : ℝ}
    (hPhi : Tendsto PhiStar atTop (𝓝 Phi0))
    (hC : Tendsto C_val atTop (𝓝 0))
    (hV : Tendsto V_val atTop (𝓝 V0)) :
    Tendsto (fun J : ℕ =>
      (PhiStar J / kappa) * C_val J -
        (c / (2 * (J : ℝ))) * (PhiStar J / kappa) ^ 2 * V_val J)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun J : ℕ => (PhiStar J / kappa) * C_val J) atTop (𝓝 ((Phi0 / kappa) * 0)) :=
    (hPhi.div_const kappa).mul hC
  rw [mul_zero] at h1
  have hinv : Tendsto (fun J : ℕ => c / (2 * (J : ℝ))) atTop (𝓝 0) := by
    have hnat : Tendsto (fun J : ℕ => 2 * (J : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hnat
  have h2 : Tendsto (fun J : ℕ => (c / (2 * (J : ℝ))) * (PhiStar J / kappa) ^ 2 * V_val J)
      atTop (𝓝 (0 * (Phi0 / kappa) ^ 2 * V0)) :=
    (hinv.mul ((hPhi.div_const kappa).pow 2)).mul hV
  simp only [zero_mul] at h2
  simpa using h1.sub h2

/-- **Theorem 6.6(3) (strict cartel interiority):**
If `C` is continuous on `[0, Φ_0]`, `C(Φ_0) = 0`, and `C(Φ) > 0` on `(0, Φ_0)` with `Φ_0 > 0`,
then `Φ ↦ Φ C(Φ)` attains its maximum on `[0, Φ_0]` strictly inside `(0, Φ_0)`. -/
theorem adapt_cartel_strict_interior {C : ℝ → ℝ} {Phi0 : ℝ} (hPhi0 : 0 < Phi0)
    (hcont : ContinuousOn C (Set.Icc 0 Phi0)) (hzero : C Phi0 = 0)
    (hpos : ∀ Phi ∈ Set.Ioo 0 Phi0, 0 < C Phi) :
    ∃ PhiCartel ∈ Set.Ioo 0 Phi0,
      IsMaxOn (fun Phi => Phi * C Phi) (Set.Icc 0 Phi0) PhiCartel := by
  have hprod : ContinuousOn (fun Phi => Phi * C Phi) (Set.Icc 0 Phi0) :=
    continuousOn_id.mul hcont
  obtain ⟨PhiCartel, hmem, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, le_of_lt hPhi0⟩ hprod
  have hmid : Phi0 / 2 ∈ Set.Ioo 0 Phi0 := ⟨by linarith, by linarith⟩
  have hmid_pos : 0 < (Phi0 / 2) * C (Phi0 / 2) := mul_pos (by linarith) (hpos _ hmid)
  have hge : (Phi0 / 2) * C (Phi0 / 2) ≤ PhiCartel * C PhiCartel :=
    hmax ⟨le_of_lt hmid.1, le_of_lt hmid.2⟩
  have hne0 : PhiCartel ≠ 0 := by
    intro h; rw [h, zero_mul] at hge; linarith
  have hnePhi0 : PhiCartel ≠ Phi0 := by
    intro h; rw [h, hzero, mul_zero] at hge; linarith
  exact ⟨PhiCartel, ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne0), lt_of_le_of_ne hmem.2 hnePhi0⟩, hmax⟩

/-! ## 7. Theorem 6.8: Exact 4D Matrix Characteristic Polynomial Factorization -/

/-- 4×4 state transition matrix `H_2(Φ_1, Φ_2)` from Theorem 6.8's proof. -/
def HMat4 (rho a r2 Phi1 Phi2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![rho, 0, 0, 0;
     0, a, Phi1, Phi2;
     rho, a - 1, Phi1, Phi2;
     rho, a - 1, Phi1, r2 + Phi2]

/-- **Theorem 6.8 (exact 4D characteristic polynomial factorization):**
`det(λ I - H_2(Φ_1, Φ_2)) = (λ - ρ_F) (λ³ + d_2 λ² + d_1 λ + d_0)` with
`d_2 = -(a + r_2 + Φ_1 + Φ_2)`, `d_1 = a r_2 + Φ_1(1 + r_2) + Φ_2`, `d_0 = -Φ_1 r_2`. -/
theorem adapt_4d_charpoly_factor (rho a r2 Phi1 Phi2 lam : ℝ) :
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - HMat4 rho a r2 Phi1 Phi2).det =
      (lam - rho) *
        (lam ^ 3 - (a + r2 + Phi1 + Phi2) * lam ^ 2 +
          (a * r2 + Phi1 * (1 + r2) + Phi2) * lam - Phi1 * r2) := by
  let M := lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - HMat4 rho a r2 Phi1 Phi2
  change M.det = _
  rw [Matrix.det_succ_row_zero M, Fin.sum_univ_four]
  have h00 : M 0 0 = lam - rho := by simp [M, HMat4]
  have h01 : M 0 1 = 0 := by simp [M, HMat4]
  have h02 : M 0 2 = 0 := by simp [M, HMat4]
  have h03 : M 0 3 = 0 := by simp [M, HMat4]
  rw [h00, h01, h02, h03]
  simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero]
  congr 1
  rw [Matrix.det_fin_three]
  have hs : ∀ i j : Fin 3,
      M.submatrix Fin.succ (Fin.succAbove 0) i j =
        (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ)) i.succ j.succ - (HMat4 rho a r2 Phi1 Phi2) i.succ j.succ := by
    intro i j; rfl
  simp only [hs, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl, HMat4, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num
  ring

end CurrentMM
