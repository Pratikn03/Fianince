# Lean 4 formalization of the results added on 28 November 2026

Written by an AI system (Claude Opus 5.5) for the authors, at the first author's request ("finish remaining work on
Lean"). It describes what the new Lean statements prove and what stays on paper. This is a reading of statements and
proofs plus mechanical checks; it is not independent review, and the authors have not yet checked it.

## Files and mechanical checks

| File | Theorems | Definitions |
|---|---|---|
| `research_extension/current_manuscript_lean_20261008/CurrentProofs/Paper1EquilibriumCut.lean` | 51 | 9 |
| `research_extension/current_manuscript_lean_20261008/CurrentProofs/Paper1ResetBudget.lean` | 2 | 0 |

- Both files compile against the pinned Mathlib (Lean 4.34.1, Mathlib `d13f23b`) with no `sorry`, `admit`,
  `native_decide` or new axioms, and with no warnings.
- `#print axioms` for all 53 theorems reports only `propext`, `Classical.choice` and `Quot.sound`.
- Both are imported in `CurrentProofs.lean`, so `lake build` and `AxiomAudit.lean` (and therefore CI) cover them.
  `verify_formalization.py` was rerun: status `NAMED_PROOFS_BUILD_AND_STRICT_AXIOM_AUDIT_PASS`, 1,369 named
  declarations in 153 modules (was 1,316 in 151). The supplement said "146 modules" before this revision; that count
  was already stale. It is now computed from `named_declarations.json`.
- Populations are finite: group `i` has merged weight `w i` and memory rate `r i`. The paper's results are stated for
  `K` groups, so this is the paper's setting, except where the paper allows general measures in Theorem 7.3(iii).

## What is proved, result by result

**Theorem 7.3(i)–(ii), the uniform cut in equilibrium. All of it, for finite populations.**
- `p1_eqcut_budget`: at a root (`κθ S_M(D) = 1 − D`), the reduced-form budget equals
  `1 − (1 − ā/D) S_M(1)/S_M(D)`. `p1_eqcut_phi0`: `φ₀ = 1 + ā − D`.
- `p1_postBudget_strictAntiOn`: the budget formula is strictly decreasing in `D`.
- `p1_eqcut_principal_cut_lowers_budget`: for `0 ≤ θ' < θ`, every `D'` with no root of (Fcut) at `θ'` in `(D', 1]`
  (in particular the largest root) lies above every root at `θ`, and the budget is lower there. The definitions
  `p1KappaMinus` and `p1Fcut` are the paper's `κ_−(D)` and equation (Fcut) verbatim.
- `p1_eqcut_negslope_cut_raises_budget`, `p1_eqcut_posslope_cut_lowers_budget`: near a root with `∂_D F < 0` (resp.
  `> 0`, as `HasDerivAt` with a signed derivative), every small enough cut leaves a root just below (resp. above) it,
  with a higher (resp. lower) budget.
- *Paper changed to match:* the old statement of (ii) and its proof used the implicit function theorem ("where
  `∂_D F > 0`, the root decreases in `θ`"). The principal-equilibrium claim does not need a derivative condition; the
  statement and the Appendix A proof now use the intermediate value theorem, as Lean does.

**Theorem 7.3(iii). The whole bound, for finite populations, under one analytic hypothesis.**
- `p1_eqcut_iii` proves `|S*(M_A) − S*(M_B)| ≤ (ā/d₀² + W_g/(μ² s₀))(2e/ν) + 4η/s₀` with
  `η = 2W̄ C (hi − lo)^{2K−1}/(2K−2)!` and `e = η/(2Aσ_ξ²)`, for `M_A = gQ_A`, `M_B = gQ_B` with atoms in a window
  of length `2Δη` matching moments `0, …, 2K − 2`.
- Hypotheses: `C` bounds the `(2K−1)`th derivative of `r ↦ g(r)/(z − r)` on the window for `z ∈ [d₀, 1]` (a classical
  consequence of analyticity, not formalized); `∂_D F_A ≥ ν` on `[D_A − δ₁, 1]` (the paper assumes it for both
  populations; Lean needs it for one); `Δη` small enough that `η ≤ s₀/2` and `2e/ν ≤ δ₁`. For larger `Δη` the paper's
  bound holds trivially because both budgets lie in `[0, 1]`; that remark is on paper.
- Pieces: `p1_moment_match_shift`, `p1_moment_match_taylor` (Mathlib's `taylor_mean_remainder_bound`),
  `p1_linear_bounds_of_deriv` (mean value theorem), `p1_largest_root_perturbation`, `p1_kappaMinus_abs_le`,
  `p1_SM_lipschitz`, `p1_postBudgetFn_lipschitz`, `p1_postBudgetFn_perturb`, `p1_eqcut_perturbation`.
- *Paper changed to match:* the displayed Taylor constant was `2W̄C_{2K−1}(Δη)^{2K−1}/(2K−1)!` (expansion at the
  centre); it is now Lean's `2W̄C_{2K−1}(2Δη)^{2K−1}/(2K−2)!` (expansion at the left end), and the Lipschitz and
  perturbation constants are written out.

**Theorem 7.3(iv). The identities and the deterministic error steps.**
- `p1_reconstruction`: equation (SMfromphi), with convergence of `Ψ(z)`. `p1_psi_error`: Step 2,
  `|Ψ̂ − Ψ| ≤ E√L z₀^{−L} + B(r̄/z₀)^L/(z₀ − r̄)` (the paper had `z₀^{−L−1}`; Lean's bound is tighter and the paper now
  uses it). `p1_lag_exponents`: `r̄^L ≤ T^{−1/2}`, `z₀^{−L} ≤ z₀^{−1}T^{(1−γ)/2}`, `(r̄/z₀)^L ≤ z₀^{−1}T^{−γ/2}`.
  `p1_tap_tail`: the omitted coefficients. `p1_eqcut_perturbation`: Step 3 for any estimate of `S_M` within `η` on
  `[d₀, 1]`.
- On paper only: Step 1 (the probability bound on the estimated coefficients, from Theorem 5.2) and the Lipschitz bound
  of the map `(φ₀, D, Ψ) ↦ S_M` (it needs a Lipschitz bound for the square root in `κ_−`).

**Theorem 7.4(iv), the pilot in equilibrium. The correction identity.**
- `p1_pilot_equilibrium_correction`: the removed groups' effective moments equal
  `k̃_m − ((D − ā)/(D' − ā)){k̃'_m + (D' − D) Σ_n k̃'_{m+n}/D^{n+1}}`, and the series converges (`|r_i| < D`).
- On paper: the rate.

**Theorem 7.1(iii), the budget from reset records. All of it.**
- `p1_thm_reset_budget` (in `Paper1ResetBudget.lean`): for the closed loop's reset response
  (`h₀ = κ`, `h_{t+1} = a h_t + κ Σ_{j≤t} k_j h_{t−j}`), a positive population with `0 ≤ r_i ≤ r̄ < 1`, budget
  `S ≤ 1 − m`, `N` reset records with all noise terms independent and sub-Gaussian (variance proxy `v`; Gaussian noise
  is a special case by `p1_gaussian_hasSubgaussianMGF`), depth `L` with `ρ₀^{−L}/(1 − ρ₀^{−1}) ≤ ε/8`, and
  `N ≥ 128 L v log(2/β)/(κ²ε²)`: `P(|Ŝ − S| > ε) ≤ β` for `Ŝ = 1 − κ/Ĥ_L`.
- Pieces: `p1_reset_renewal`, `p1_renewal_geometric` (strong induction: `h_t ρ^t ≤ κ`), `p1_renewal_hasSum` (Cauchy
  product: `Σ h_t = κ/(1 − S)`), `p1_PhiCoef_hasSum`, `p1_Phi_increment`, `p1_Phi_at_rho0`, `p1_depth_for_tail`,
  `p1_renewal_tail`, `p1_budget_from_summed_response`, `p1_reset_sum_tail` (Hoeffding from Mathlib).
- *Paper changed to match:* the proof used Cauchy's estimate, `h_t ≤ (2κ/m)ρ₀^{−t}`. Lean proves the sharper
  `h_t ≤ κρ₀^{−t}` from the renewal equation; the proof now uses it.

**Theorem 7.11(ii), two-sided test. The deterministic steps.**
- `p1_twosided_crowding`: `(δ*)^{n−1} ≤ 2kδ₀/(Lβ₂cN)` for every `n ≥ 2`, using only optimality against `δ = 0`.
  `p1_twosided_value_bound`: `J* ≤ (2kδ₀/(Lβ₂))^{n/(n−1)}(cN)^{−1/(n−1)}` and the value bound;
  `p1_twosided_value_bound_n4`: the `(cN)^{−1/6}` form.
- On paper: Pinsker's inequality (the value bound takes `TV ≤ √(J*/2)` as given).
- *Paper fixed:* the main text stated the two-sided bound and the revision response said "proof added", but no proof
  was in either PDF. The supplement's proof of Theorem 7.11 now contains it.

**Theorem 5.2, one passive pricing-error record. The deterministic steps.**
- `p1_symbol_bounds` (`m ≤ |A(z)| ≤ 2` on the closed disc, so no zero there), `p1_passive_budget_step`
  (Cauchy–Schwarz), `p1_tap_tail` (`ρ_L`), `p1_passive_budget_rate` and `p1_passive_taps_rate` (the record lengths in
  (i) and (ii), given the coefficient-error bound).
- On paper: the covariance eigenvalue bounds from the spectral density, the three moment bounds and their Chebyshev
  and Markov statements, and Prony's stability in (ii).

## Classification (as in LEAN_AUDIT_20261127.md)

- **Substantive:** `p1_eqcut_principal_cut_lowers_budget` and the two local-root theorems (intermediate value theorem
  and derivative-sign arguments), `p1_eqcut_iii` and `p1_moment_match_taylor` (Taylor's theorem with moment
  cancellation), `p1_largest_root_perturbation`, `p1_renewal_geometric` and `p1_renewal_hasSum`,
  `p1_thm_reset_budget` (a complete finite-sample probability bound), `p1_reconstruction`,
  `p1_pilot_equilibrium_correction` (series identities), `p1_symbol_bounds`.
- **Correct but elementary:** `p1_eqcut_budget`, `p1_eqcut_phi0`, the budget-step and record-length lemmas, the
  two-sided crowding bound, the exponent algebra.
- **Weaker than the prose:** none known. Where Lean needs less than the paper assumes (one slope condition instead of
  two in 7.3(iii); no derivative condition for the principal root in 7.3(ii)), the Lean statement is the stronger one.

## What a machine check does not establish

It confirms each formal statement from its hypotheses. It does not confirm that the definitions match the model in
the prose (they were written to, and the claims register says where they differ), that the hypotheses hold in the
paper's economies, or that the results are new.
