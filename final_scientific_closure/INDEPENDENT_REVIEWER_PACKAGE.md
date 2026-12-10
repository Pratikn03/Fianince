# Independent Mathematical & Computational Reviewer Verification Package

**External Verification Status:** `BLOCKED_EXTERNAL` *(Requires unaffiliated qualified human researcher feedback)*  
**Manuscript:** *Prices Reveal How Much, Not Who: Trading Algorithms and the Limits of Price-Based Supervision*  
**Revision Branch:** `paper1-jedc-revision-v2` (Worktree `/Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree`)

---

## 1. Purpose of This Package

All mathematical theorems, proofs, Lean 4 formalizations, and simulation scripts in this repository were developed or extensively audited with generative AI assistance (Claude, ChatGPT, Gemini). **Machine verification in Lean 4 guarantees internal logical validity of each formal Lean theorem type from `[propext, Classical.choice, Quot.sound]` only; it does NOT verify:**
- Semantic equivalence between LaTeX prose and Lean formal definitions,
- Truth of paper-only conventional arguments or classical citations,
- External empirical validity or causal identification.

Independent human review by unaffiliated specialists in **mathematical finance / stochastic control**, **minimax nonparametric statistics / super-resolution**, **complex analysis / harmonic measure**, and **formal verification (Lean 4 / Mathlib)** is therefore required before public release claims of full human verification can be made.

---

## 2. Contents Map for Reviewers

| Component | Exact Location in Repository / Archive | Focus for Reviewer |
|:--|:--|:--|
| **Main Manuscript (33 pp. / 32 numbered)** | [`ceiling_suite/papers/paper1_jedc_short/Paper1_JEDC_main.pdf`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/ceiling_suite/papers/paper1_jedc_short/Paper1_JEDC_main.pdf) | Problem statement, Section 4–7 theorems, Section 8 empirical calibration, Section 9 Lean scope |
| **Online Supplement (Full Proofs)** | [`ceiling_suite/papers/paper1_jedc_short/Paper1_JEDC_online_supplement.pdf`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/ceiling_suite/papers/paper1_jedc_short/Paper1_JEDC_online_supplement.pdf) | Full proofs including Section `S-sec:exactrate` (Theorem 7.4 proof) |
| **Technical Appendix** | [`ceiling_suite/papers/paper1_jedc_short/Paper1_Technical_Appendix.pdf`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/ceiling_suite/papers/paper1_jedc_short/Paper1_Technical_Appendix.pdf) | Table `T4` (`tab:claims_full`), Table `T5` (`tab:thm74audit`), `T6` (`tab:newlean`) |
| **Theorem 7.4 Mathematical Audit** | [`final_scientific_closure/FINAL_MATHEMATICAL_AUDIT.md`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/final_scientific_closure/FINAL_MATHEMATICAL_AUDIT.md) | 16-step two-moment lower-bound check, Borel vs. finite TV impossibility, upper-bound compact margin |
| **Lean 4 Correspondence Audit** | [`final_scientific_closure/FINAL_LEAN_VERIFICATION_REPORT.md`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/final_scientific_closure/FINAL_LEAN_VERIFICATION_REPORT.md) | Classification `A–E` of every correspondence gap across `21` rows & `PublicationRevision80.lean` |
| **Novelty & Economic Audit** | [`final_scientific_closure/FINAL_NOVELTY_AND_ECONOMIC_AUDIT.md`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/final_scientific_closure/FINAL_NOVELTY_AND_ECONOMIC_AUDIT.md) | Exact novelty boundaries vs. super-resolution (Moitra/Wu–Yang/Batenkov), analytic continuation (Demannet–Townsend/Grabovsky), and microstructure |
| **Lean Statements Companion** | [`pdf_delivered/Paper1_Lean_Statements.pdf`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/pdf_delivered/Paper1_Lean_Statements.pdf) & `lean_statements_all.md` | Exact elaborated Lean 4 types and `#print axioms` receipts |

---

## 3. Focused Theorem 7.4 Statement, Assumptions, and Two-Moment Repair Summary

- **Pre-Intervention Setting:** Linear + CARA inventory-dealer economy on `D ∈ [f, 1]`, dealer primitives `(\bar a, A, \sigma_F^2, \sigma_\xi^2)` with `\Lambda_0 = (1-\bar a)^2 - 4A^2\sigma_F^2\sigma_\xi^2 > 0`, lower branch `\kappa_-(D)`, reference population `M_0` on `(0, \bar r]` with primitive mass `\in [W_{\min}, \bar W]`, positive equilibrium margins `\mu, \nu, \delta_1, \kappa_p, \mathfrak{m} > 0`, and non-degenerate equilibrium cut target `Q'(D_\theta) \neq 0`.
- **Two-Moment Lower Bound Construction (Task 1.2):** For separated reference atoms `r_- < r_+` (`r_+ \le \bar r`), any compactly supported balanced perturbation `\nu` (`\int d\nu = \int r\,d\nu = 0`) on `(0, \bar r]` induces a compensated weight perturbation `\nu_{\mathrm{shift}}` matching primitive total mass identically (`\int d\nu_{\mathrm{shift}} = 0`), with triangle-inequality mass variation bound `|\nu_{\mathrm{shift}}| \le B` and compensation coefficient bound `|c_-| + |c_+| \le 5\delta/(r_+ - r_-)` (refining earlier `4\delta` constant). Because effective masses preserve `k_0 = 0`, the pre-cut root `D` and effective budget bound `1 - \mathfrak{m}` remain preserved (halving stability margins).
- **Population Scope Correction (Task 1.1):** A finite atomic measure cannot approximate a nonzero nonatomic Borel component arbitrarily closely in total variation (`TV >= ||\mu_{\mathrm{nonatom}}||`). Therefore:
  - Theorem 7.4(ii) applies verbatim to **finitely supported reference populations** `M_0` not concentrated at `\bar r` (matching `PublicationRevision80.main_theorem_7_4_ii_harmonic_band`).
  - For **general Borel reference populations** `M_0` possessing a nontrivial nonatomic component on `(0, \bar r]`, total-variation proximity holds **only against Borel-measure alternatives** (formed by muting a tiny atomic two-point sub-measure while retaining the nonatomic mass) or in bounded-Lipschitz/moment metrics—never against finite atomic alternatives in TV.

---

## 4. Exact Questions Requiring Independent Human Verification

1. **Mathematical Question 1 (Theorem 7.4(ii) Lower Bound & Common Admissibility):**
   - Check the two-moment cancellation, sign/support restriction on `(0, \bar r]`, common measure `M_0`, triangle-inequality bound `|\nu_{\mathrm{shift}}| \le B`, MVT simple-root preservation on `[D, 1]`, and Bretagnolle–Huber constant `1/12` in Supplement `S-sec:exactrate`. Are any uniformity constants implicitly dependent on the minimum atom spacing `(r_+ - r_-)` or proximity of `D_\theta` to `f` or `1`?
2. **Mathematical Question 2 (Theorem 7.4(iii) Upper Bound & Stage 2 Construction):**
   - Verify uniform covariance decay from Yule–Walker estimation (`L`, `L'`), Lemma B duality / Carleman slit-disk analytic continuation exponent `h(D_\theta)/2`, compact margin `1 - D_\theta >= \eta_{\max} > 0` across `(D_\theta, M)`, and root-selection fallback handling. Does the non-constructive existence proof in `PublicationRevision50.lean` (grid lookup table) leave any gap relative to the explicit polynomial grid in Supplement `S-sec:exactrate`?
3. **Formal Verification Question 3 (Prose-to-Lean Fidelity):**
   - Read `PublicationRevision80.main_theorem_7_4_ii_harmonic_band` and `InCutClassBand` side by side against Main Theorem 7.4(ii). Confirm that no implicit hypothesis (`hf`, `hfμ`, `hQ`, `σ > 0`, `slitHarmonicMeasure`) weakens the intended economics theorem.
4. **Empirical & Econometric Question 4 (Scope of TWSE Calibration):**
   - Review the TWSE daily findings (`P1M`, `P1T`, `T11.1 PASS` synthetic random-walk caveat, `T11.3 FAIL` proxy sign flip, bimodal AR(2) errors) and verify that the manuscript strictly frames Taiwan as descriptive calibration and never claims causal feedback identification.
5. **Novelty & Attribution Question 5:**
   - Review `FINAL_NOVELTY_AND_ECONOMIC_AUDIT.md` and confirm accurate credit to prior work in finite-mixture identification (`Chen 1995`, `Heinrich & Kahn 2018`, `Wu & Yang 2020`), super-resolution (`Moitra 2015`, `Batenkov et al. 2021`), analytic continuation (`Demanet & Townsend 2019`, `Trefethen 2020`), system identification (`Simchowitz et al. 2018`), and market microstructure (`Kyle 1985`, `Budish et al. 2015`, `Leclère & Rosenbaum 2026`).

---

## 5. Known Limitations (Disclosed Upfront)

- Raw-return estimators (`T <= 2e6`) remain pre-asymptotic with 45–84% fallback frequency (`Stage 2` reduces conditional error once roots are localized, while `Stage 1` often achieves lower finite-sample median error on `x_t` records).
- TWSE dealers carry negative feedback weight (`w_D = -0.0225`), placing the calibrated economy outside Theorem 7.4(ii)'s positive-weight class.
- Sealed prospective data (`H1_unlock.json: opens = 0`, `P1H_unlock.json: opens = 0`) and failed unregistered Korean short-sale design (`p1ks`) remain untouched/unopened.
- Independent human review has **not** occurred (`BLOCKED_EXTERNAL`).

See [`REPRODUCTION.md`](file:///Users/pratik_n/Downloads/Machine_Markets_Paper1_JEDC_Worktree/final_scientific_closure/REPRODUCTION.md) for step-by-step reproduction commands.
