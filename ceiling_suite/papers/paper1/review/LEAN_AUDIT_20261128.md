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

---

## Closure extension (28 November 2026): closing all deterministic/finite-dimensional paper gaps

Two additional Lean 4 modules in `research_extension/current_manuscript_lean_20261008/CurrentProofs/` compile against
the same pinned Mathlib (`Lean 4.34.1`, Mathlib `d13f23b`) with zero `sorry`, `admit`, or non-standard axioms and are
imported in `CurrentProofs.lean`:

| File | Theorems | Scope |
|---|---|---|
| `CurrentProofs/Paper1EquilibriumAndMinimalityClosure.lean` | 19 | Theorems 3.1 (`n:suff`), 3.2 (`n:ident`), 4.1 (`n:thm_inventory`), 4.4 (`thm:fragility`), 4.5 (`n:thm_eqreduced`) |
| `CurrentProofs/Paper1QuadratureAndStatisticalClosure.lean` | 35 | Theorems 5.1 (`n:cost`), 5.3 (`n:questions`), Prop. 7.2 (`n:target`), Prop. `S-thm:instruments`, Thm. `n:disc`, Lemma `lem:micro` |

Updated full verification (`verify_formalization.py`): status `NAMED_PROOFS_BUILD_AND_STRICT_AXIOM_AUDIT_PASS`,
**1,423 named mathematical declarations across 155 modules**, observed axioms `{Classical.choice, Quot.sound, propext}`.

### Closed steps per result
- **Theorem 3.1 (`n:suff`) & Proposition `prop:anylinear`:** `p1_causal_path_is_eqMarketPath`, `p1_eq_nash_and_solution_equivalence`,
  `p1_weighted_sum_eq_of_mergedWeight_eq`, `p1_eq_unbounded_horizon_merged` (unbounded-horizon merged moments and measurable
  path-to-Nash equilibrium invariance; continuous-filtration uniqueness only remains outside countable horizon).
- **Theorem 3.2 (`n:ident`):** `p1_tfBottomRev_tfTopRev_isCoprime`, `p1_tfRev_natDegrees`, `p1_cayley_hamilton_impulse_rational`,
  `p1_kalman_mcmillan_minimal_dimension`, `p1_kalman_state_first_minimal_dimension` (`(1 + K)` McMillan minimality from polynomial coprimeness and Cayley--Hamilton).
- **Theorem 4.1 (`n:thm_inventory`):** `p1_inventory_stieltjes_invariance`, `p1_hasDerivAt_kappaMinus`, `p1_hasDerivAt_kappaMinusDeriv`,
  `p1_inventory_small_feedback_uniform` (Stieltjes/merged invariance in `(iii)` and uniform `C^1` expansion across bounded small measures in `(iv)`).
- **Theorem 4.4 (`thm:fragility`):** `p1_fragility_kappaMinus_deriv_signs`, `p1_fragility_FDD_pos_all_K` (proves `F_{DD} > 0` for all `K >= 1`),
  and `p1_fragility_sqrt_fold_asymptotics` (exact square-root fold rates `|D - D_crit| \asymp \sqrt{\lambda_crit - \lambda}`).
- **Theorem 4.5 (`n:thm_eqreduced`):** `p1_eqreduced_transmission_zeros`, `p1_eqreduced_measure_bijection`, and
  `p1_eqreduced_minimax_lower_bound_uniform` (`(ii)`--`(iii)` and uniform `(iv)` minimax reduction; inherits ergodic Whittle limit from Theorem 5.1).
- **Theorem 5.1 (`n:cost`):** `p1_gauss_radau_general_K_exists` (Rodrigues/Rolle Legendre Gauss and left Gauss--Radau rules for every `K >= 2`),
  `p1_kcohort_response_l2_lower_bound` (matching `(Δη)^{2K-1}` lower order), `p1_thm_kcohort_gauss_radau_every_K`,
  `p1_thm_passive_cost_gauss_radau_every_K`, and `p1_whittle_kl_integrand_sandwich` (`(u-1)^2/3 ≤ u - 1 - log u ≤ (u-1)^2` on `[1/2, 3/2]`).
  Ergodic passage `M, T -> \infty` to the stationary Whittle spectral integral remains on paper.
- **Theorem 5.3 (`n:questions`) & Supp. Prop. `prop:parametric`:** `p1_question_modulus_strong_duality_finite` (Hahn--Banach separation),
  `p1_question_affine_gaussian_coverage` (Gaussian unbiased mean & concentration), and `p1_parametric_converse_l2` (quantitative `\ell^2` converse).
  Topological Sion minimax over infinite weak*-compact Radon measure spaces remains on paper.
- **Proposition 7.2 (`n:target`):** `p1_quasi_orthog_quadrature_exact`, `p1_rational_level_set_finite`, `p1_thm_kcohort_gauss_radau_every_K`,
  and `p1_thm_passive_cost_gauss_radau_every_K`. Stationary ergodic Whittle limit for passive sampling remains on paper.
- **Supp. Prop. `thm:instruments` & Main Theorem 7.4 (`n:pilot`):** `p1_instrument_scheduled_revision_decomp`,
  `p1_weighted_incidence_truncation_tail`, `p1_log_horizon_tail_bound`, `p1_instrument_reset_and_passive_truncation_bound`,
  and `p1_instrument_exit_and_cap_kink_lower_bound`. Stationary Wick covariance convergence, two-sample `(N_0, N_1)` union bound in 7.4(ii)--(iii),
  CLT, and Parseval isometry remain on paper.
- **Theorem `n:disc`:** `p1_taggedJointProfile_sum_sq`, `p1_geom_pow_diff_sum_le`, `p1_thm_tagged_rate_two_point_lower_bound` (joint `(Δη)^{-2}` lower bound).
  Stationary-record mixing CLT (`Proposition prop:tagged`) remains on paper.
- **Lemma `lem:micro`:** `p1_micro_sign_condition_from_primitives` (derives `n_H < 0 < n_B` from primitives), `p1_kalman_minimizer_exists_unique` (`r_0 \in (0,1)`),
  and `p1_kalman_profit_loss_taylor_cubic_bound` (explicit cubic remainder `O(|r - r_0|^3)`). Nothing remains on paper.

---

## Supplement Propositions `prop:choice` and `prop:targetK` (28 November 2026, later the same day)

Written by Claude Opus 5.5 at the first author's request ("Lean leftovers"). Same caveats as above.

`CurrentProofs/Paper1ChoiceTargetK.lean`: 31 theorems, 3 definitions, no `sorry`, no warnings, imported in
`CurrentProofs.lean`.

**`prop:choice`, all three parts, for every `n ≥ 2`** (the paper has `n = 4K − 2`). The attribution times are written
`c_p/x^n` and `c_t/x²` with `c_p = T̄ x_p^n`, `c_t = T̄ x_t²`, which is the paper's definition of `Δη_p`, `Δη_t`.
- (i) `p1_choice_prefers_iff`: `𝓛_disc < 𝓛_price ↔ F/M + c < ℓG`.
- (ii) `p1_gap_eq_zero`, `p1_gap_eq_mid`, `p1_gap_eq_high`, `p1_gap_mono_mid`, `p1_gap_strictAnti_high` (decreasing
  wherever positive beyond `x_p`, by `u_w^n − u_y^n ≥ u_y^{n−2}(u_w² − u_y²)`, `p1_pow_sub_ge`), `p1_gap_neg_iff`
  (negative exactly when `c_p < c_t x^{n−2}`), `p1_gap_max`, `p1_gap_max_pos`, `p1_gap_superlevel_interval`,
  `p1_gap_superlevel_gt_xt`.
- (iii) `p1_choice_nonempty_iff`, `p1_choice_Mstar_iff`, `p1_choice_never`, `p1_choice_widens`.
- Nothing stays on paper. The paper's proof uses the derivative of `G`; Lean uses the algebraic step instead.

**`prop:targetK`(ii)–(iii), the deterministic steps**, for any two rules with unit mass, nodes in `[−1, 1]` and equal
moments of degree `< n`:
- `p1_inv_sub_expansion` (exact remainder of `1/(d − e)`), `p1_activity_split`, `p1_activity_remainder_le`,
  `p1_targetK_budget_gap`: `|S¹ − S²| ≤ 2κW(Δη)^n/(d^n(d − Δη))`, `d = 1 − r_c`.
- `p1_group_activity_close`, `p1_sup_close`, `p1_sup_const_mul`, `p1_targetK_largest_group`.
- `p1_targetK_separation`: `R¹ − R² ≥ κW[(v₂ − v₁)/d − 2Δη/(d(d − Δη)) − 2(Δη)^n/(d^n(d − Δη))]`;
  `p1_targetK_margin_eventually_pos` (positive for all small spacings when `v₁ < v₂`); `p1_targetK_ceiling`.
- `p1_targetK_record_length`: from `N ≥ (2zσ/h)²` and `h ≤ C_U(Δη)^n` to `N ≥ (2z/C_U)²σ²(Δη)^{−2n}`.
- On paper: part (i) (the response bounds of Theorem `thm:kcohort`) and the Gaussian testing bound
  `N ≥ (2Φ⁻¹(0.75)σ/‖h¹ − h²‖)²`, which the record-length lemma takes as its input. Lemma `lem:everyK`(i)–(ii) is
  covered for quasi-orthogonal rules by `p1_quasi_orthog_quadrature_exact` (added in the closure extension above).

**Not formalized, and why.** `lem:cm` (the mixture representation) needs the spectral theorem for the symmetrized
transition and the completely-monotone characterization; neither step is short in Mathlib. `prop:dealers` and
`thm:quantity` are not in the JEDC version.

## Check of the closure extension above (Claude Opus 5.5, 28 November 2026)

The closure extension was committed from another session. I read the elaborated statement of every declaration it
cites against the claims register row it is cited for. Most hold as stated, for example general-`K` Gauss–Radau
existence, McMillan minimality, quasi-orthogonal exactness and finite-support duality. Two corrections were made in
the register:

- `p1_fragility_sqrt_fold_asymptotics` takes as hypotheses the two-sided quadratic bounds
  `m₂/2 (D − D_crit)² ≤ (λ_crit − λ) g_max` and `(λ_crit − λ) g_min ≤ M₂/2 (D − D_crit)²`, plus a bound on `F_D`, and
  derives the square-root rates from them. The step from `F_DD > 0` to those bounds (the Taylor expansion at the fold)
  is not in Lean. The register said "Lean hypotheses: —; on paper: —"; it now lists the bounds as hypotheses and the
  Taylor step as on paper.
- `p1_micro_sign_condition_from_primitives` assumes `b_H/φ_H < λ_ext < b_B/φ_B`. That is the condition in the paper's
  Lemma `lem:micro`(i) itself, so the row stands.
- The register and Table S2 cited `p1_every_k_halt`, which exists in no Lean file. The declaration is
  `p1_largest_weight_not_constant`. Corrected.

Every Lean name cited in the main text and the supplement is now checked to exist by `lean_statements.py`, which also
records its elaborated statement and axioms (`lean_statements.json`, `lean_statements_all.md`). The supplement prints
the statements of every declaration in the claims register.


**Author check.** On 28 November 2026 the first author confirmed that all three authors have read and checked the
changes of that day, including the Lean statements and the claims register described above.
