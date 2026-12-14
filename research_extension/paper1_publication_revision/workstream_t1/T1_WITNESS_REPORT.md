# Paper 1 — Workstream T1 Witness Report (Theorems 7.3(iii) and 7.5(iv))

**Status:** Complete & Machine-Verified (SymPy exact rational + 65-digit `mpmath.iv` interval certificates + Lean 4.34.1 zero-sorry / zero-warning formal proofs with standard axioms `[propext, Classical.choice, Quot.sound]`).

## Artifacts Produced / Verified

- **Python Symbolic & Interval Verifier:** [`research_extension/paper1_publication_revision/workstream_t1/verify_t1_witnesses.py`](file:///Users/pratik_n/Downloads/Machine_Markets_Master_Release/research_extension/paper1_publication_revision/workstream_t1/verify_t1_witnesses.py)
- **Certified JSON Output:** [`research_extension/paper1_publication_revision/workstream_t1/t1_witness_certificates.json`](file:///Users/pratik_n/Downloads/Machine_Markets_Master_Release/research_extension/paper1_publication_revision/workstream_t1/t1_witness_certificates.json)
- **Lean 4 Formal Witness Proofs:** [`research_extension/paper1_publication_revision/PublicationRevision97_T1Witnesses.lean`](file:///Users/pratik_n/Downloads/Machine_Markets_Master_Release/research_extension/paper1_publication_revision/PublicationRevision97_T1Witnesses.lean)
- **Lean 4 Axioms Audit:** [`research_extension/paper1_publication_revision/PublicationRevision97_T1WitnessesAxioms.lean`](file:///Users/pratik_n/Downloads/Machine_Markets_Master_Release/research_extension/paper1_publication_revision/PublicationRevision97_T1WitnessesAxioms.lean)

---

## 1. Workstream T1.1: Explicit Analytic Non-Vacuity Witness for Theorem 7.3(iii) (`CurrentMM.p1_eqcut_iii`)

### 1.1 Closed-Form Primitives, Populations, and Equilibrium Objects

- **Shared Dealer Primitives:**
  $$\bar{a} = \frac{1}{4}, \quad A = \frac{1}{5}, \quad \sigma_F = \frac{1}{2} \;\left(\sigma_F^2 = \frac{1}{4}\right), \quad \sigma_\xi = 1 \;\left(\sigma_\xi^2 = 1\right)$$
  $$t = 2 A \sigma_F \sigma_\xi = \frac{1}{5}, \quad D_{\min} = \bar{a} + t = \frac{9}{20}, \quad \Lambda_0 = (1 - \bar{a})^2 - t^2 = \frac{209}{400} > 0.$$
  Low-impact root:
  $$\kappa_-(D) = \frac{D\bigl((D - \tfrac{1}{4}) - \sqrt{(D - \tfrac{1}{4})^2 - \tfrac{1}{25}}\bigr)}{\tfrac{2}{5}} = \frac{5}{2} D \cdot \frac{\tfrac{1}{25}}{(D - \tfrac{1}{4}) + \sqrt{(D - \tfrac{1}{4})^2 - \tfrac{1}{25}}}.$$
- **Window, Weight Density, and Moment-Matched Atomic Measures ($K = 2$, $n = 2K - 2 = 2$):**
  - Window: $I = [\mathrm{lo}, \mathrm{hi}] = [r_c - \Delta\eta,\, r_c + \Delta\eta] = [\frac{9}{50}, \frac{11}{50}] \subset [0, \bar{r}]$ with $r_c = \frac{1}{5}$, $\Delta\eta = \frac{1}{50}$, $\bar{r} = \frac{2}{5}$.
  - Analytic strictly positive weight density: $g(u) = 1 + \frac{u}{2}$, with $g_{\min}(I) = \frac{109}{100}$ and $g_{\max}(I) = \frac{111}{100}$.
  - Population $Q_A$: $a = (\frac{1}{2}, \frac{1}{2})$, $x = (\frac{19}{100}, \frac{21}{100})$, merged weights $w_A = (\frac{219}{400}, \frac{221}{400})$.
  - Population $Q_B$: $b = (\frac{1}{5}, \frac{4}{5})$, $y = (\frac{9}{50}, \frac{41}{200})$, merged weights $w_B = (\frac{109}{500}, \frac{441}{500})$.
  - Total masses: $\sum a_i = \sum b_j = 1 = \bar{W}$, $\sum w_{A,i} = \sum w_{B,j} = \frac{11}{10} = W_g$.
  - Moments:
    - $m = 0$: $M_0(Q_A) = M_0(Q_B) = 1$
    - $m = 1$: $M_1(Q_A) = M_1(Q_B) = \frac{1}{5}$
    - $m = 2$: $M_2(Q_A) = M_2(Q_B) = \frac{401}{10000}$
    - $m = 3$: $M_3(Q_A) = \frac{403}{50000} \neq \frac{16117}{2000000} = M_3(Q_B)$ (difference $\frac{3}{2000000}$).
- **Stieltjes Transforms & Post-Cut Equilibrium Equation:**
  $$S_{M_A}(z) = \frac{219/400}{z - 19/100} + \frac{221/400}{z - 21/100}, \qquad S_{M_B}(z) = \frac{109/500}{z - 9/50} + \frac{441/500}{z - 41/200},$$
  $$F_X(D; \theta) = D - 1 + \theta\,\kappa_-(D)\,S_{M_X}(D), \qquad S^*_\theta(M_X) = 1 - \left(1 - \frac{\bar{a}}{D_X}\right)\frac{S_{M_X}(1)}{S_{M_X}(D_X)}.$$
- **Exact Cut Level & Pythagorean Post-Cut Root for $M_A$:**
  - $D_A = \frac{27}{28}$, giving $(D_A - \frac{1}{4})^2 - \frac{1}{25} = (\frac{5}{7})^2 - (\frac{1}{5})^2 = (\frac{24}{35})^2$ and $\kappa_-(D_A) = \frac{27}{392}$.
  - $\theta = \frac{1 - D_A}{\kappa_-(D_A) S_{M_A}(D_A)} = \frac{381568}{1059363} \approx 0.360186262876842 \in (0, 1]$, so $F_A(D_A; \theta) = 0$ identically.
  - Exact post-cut budget at $D_A$: $S^*_\theta(M_A) = \frac{4624051673}{15817348953} \approx 0.2923404981922068$.

### 1.2 Hypothesis-by-Hypothesis Verification Checklist (Theorem 7.3(iii) / `CurrentMM.p1_eqcut_iii`)

| Hypothesis / Requirement | Witness Value / Bound | Lean Verification | Interval Certificate |
| :--- | :--- | :--- | :--- |
| $\mathrm{lo} \le \mathrm{hi}$ & atoms in $[\mathrm{lo}, \mathrm{hi}]$ | $\frac{9}{50} < \frac{11}{50}$; $x_i, y_j \in [\frac{9}{50}, \frac{11}{50}]$ | `t1_1_theorem_7_3_iii_witness` | `verify_t1_1` |
| Nonnegative atomic weights, $\sum \le \bar{W}$ | $\sum a_i = \sum b_j = 1 \le \bar{W} = 1$ | `t1_1_theorem_7_3_iii_witness` | `verify_t1_1` |
| Moment matching $m \le 2K - 2 = 2$ | Exact equality for $m = 0,1,2$; $\ne$ at $m=3$ | `t1_moments_match` | Exact SymPy `Rational` |
| $g(u) \ge 0$ & $\sum a_i g(x_i) \le W_g$ | $g(u) = 1 + u/2 > 0$, sum $= \frac{11}{10} \le W_g = \frac{11}{10}$ | `t1_1_theorem_7_3_iii_witness` | `verify_t1_1` |
| $u \mapsto g(u)/(z - u)$ is $C^3$ & $\|(·)^{(3)}\| \le C$ on $[\mathrm{lo}, \mathrm{hi}]$ for $z \in [d_0, 1]$ | $f_z^{(3)}(u) = \frac{6(1 + z/2)}{(z - u)^4} \le C = \frac{390625}{2304} \approx 169.5421$ | `t1_fz_regularity` | 10-subinterval `z`-cover: $\sup \le 154.2833 < C$ |
| Separation $\mu > 0$, $\mathrm{hi} + \mu \le d_0$, $0 \le \bar{a} < d_0$ | $\mu = \frac{1}{4}$, $d_0 = \frac{7}{10}$, $\frac{11}{50} + \frac{1}{4} = \frac{47}{100} \le \frac{7}{10}$ | `t1_1_theorem_7_3_iii_witness` | `verify_t1_1` |
| $S_{M_A}(1) \ge s_0 > 0$ | $s_0 = \frac{109}{100} \le \frac{5867}{4266} = S_{M_A}(1)$ | `t1_1_theorem_7_3_iii_witness` | `verify_t1_1` |
| Smallness $\eta_{\text{Lean}} \le s_0 / 2$ | $\eta_{\text{Lean}} = \frac{25}{2304} \approx 0.01085 \le \frac{109}{200}$ ($50.23\times$ slack) | `t1_1_theorem_7_3_iii_witness` | `verify_t1_1` |
| Slope margin $\partial_D F_A(\cdot;\theta) \ge \nu$ on $[D_A - \delta_1, 1] \subseteq [d_0, 1]$ | $\delta_1 = \frac{37}{140}$, $D_A - \delta_1 = d_0 = \frac{7}{10}$; $\nu = \frac{3}{4}$; proved on all $[7/10, 1]$ | `t1_deriv_ge_nu` | 200-box min $\ge 0.8005678 > \frac{3}{4}$ |
| Smallness $2 e_{\text{Lean}} / \nu \le \delta_1$ | $\frac{2 e_{\text{Lean}}}{\nu} = \frac{125}{1728} \approx 0.07234 \le \frac{37}{140} \approx 0.26429$ ($3.65\times$ slack) | `t1_1_theorem_7_3_iii_witness` | `verify_t1_1` |
| Roots $D_A, D_B$, isolation on $[D_{\min}, 1]$, pre-cut roots | $F_A(D_A;\theta) = 0$; $\exists D_B \in (D_A, 1)$ unique on $[D_{\min}, 1]$; $\exists D_{\text{pre},A}, D_{\text{pre},B} \in (d_0, 1)$ | `t1_FA_root`, `t1_DB_exists`, `t1_F_neg_below`, `t1_pre_roots_exist` | Bisection width $< 2.2 \times 10^{-59}$ |
| Closed-loop Schur stability (`p1_eq_stability_K`) | Both post-cut & pre-cut criteria $< 1$ (e.g. $0.04466$ post, $0.14358$ pre) | `t1_stability_of_root`, `t1_1_theorem_7_3_iii_witness` (both pre-cut `DpreA`, `DpreB` & post-cut `t1_DA`, `DB` conjuncts) | $\rho(M_{\text{trans}}) \le 0.43526 < 1$ |
| Strict nondegeneracy $S^*_\theta(M_A) \ne S^*_\theta(M_B)$ | $S^*_\theta(M_B) < S^*_\theta(M_B; D_A) < S^*_\theta(M_A; D_A)$ | `t1_1_theorem_7_3_iii_witness` | Gap $= 5.66964 \times 10^{-7} \pm 10^{-59} > 0$ |
| Theorem 7.3(iii) bound holds | Lean bound $= \frac{3829375}{3076416} \approx 1.24475$; Paper bound $= \frac{3829375}{9229248} \approx 0.41492$ | `p1_eqcut_iii` invoked verbatim | `actual_gap_le_paper_bound = true` |

### 1.3 Certified 65-Digit Interval Enclosures (T1.1)

- $D_{\text{pre}, A} \in [0.8851852100146210384794877 \pm 1.1\times 10^{-59}]$
- $D_{\text{pre}, B} \in [0.8851861005913807000960161 \pm 1.1\times 10^{-59}]$
- $D_{\text{post}, A} = \frac{27}{28} = 0.9642857142857142857142857\ldots$
- $D_{\text{post}, B} \in [0.964285883318490569349949 \pm 8.2\times 10^{-60}]$ ($D_{\text{post}, B} - D_{\text{post}, A} \approx 1.6903 \times 10^{-7} > 0$)
- $\min_{[7/10, 1]} \partial_D F_A(\cdot; \theta) \ge 0.80056785938624101081 > \frac{3}{4}$; $\min_{[7/10, 1]} \partial_D F_B(\cdot; \theta) \ge 0.80057590774588818248 > \frac{3}{4}$
- $S^*_\theta(M_A) = \frac{4624051673}{15817348953} \approx 0.2923404981922067607557826$
- $S^*_\theta(M_B) \in [0.2923399312279177128051094 \pm 9.7\times 10^{-60}]$
- $S^*_\theta(M_A) - S^*_\theta(M_B) \in [5.669642890479506731995372\times 10^{-7} \pm 9.7\times 10^{-60}] > 0$

*Note on `verify_t1_witnesses.py` line 285:* The single coarse 2D box `[d0, 1] × [lo, hi]` for $6(1 + z/2)/(z - u)^4$ attains exact rational $C_{\text{deriv}} = 390625/2304$, causing a 2-ULP outward-rounding overshoot of $1.82 \times 10^{-63}$ in `mpmath.iv`. Subdividing $[d_0, 1] = [7/10, 1]$ into 10 subintervals certifies $\sup_{[d_0, 1] \times [\mathrm{lo}, \mathrm{hi}]} f_z^{(3)} \le 154.2833 < 169.5421 = C_{\text{deriv}}$ without weakening $C_{\text{deriv}}$.

---

## 2. Workstream T1.2: Explicit Analytic Before/After Pilot Witness for Theorem 7.5(iv) (`CurrentMM.p1_pilot_equilibrium_correction`)

### 2.1 Closed-Form Primitives, Retained/Removed Groups, and Equilibrium Roots

- **Shared Dealer Primitives:** $(\bar{a}, A, \sigma_F^2, \sigma_\xi^2) = (\frac{1}{4}, \frac{1}{5}, \frac{1}{4}, 1)$, $D_{\min} = \frac{9}{20}$, $\Lambda_0 = \frac{209}{400} > 0$, $\theta = 1$.
- **Fixed Population ($K = 2$, $p(i) \iff i = 1$):**
  - Retained group ($i = 0$): $r_0 = \frac{1}{10} \ne \bar{a}$, $w_0 = \frac{121}{270} \approx 0.448148$.
  - Removed group ($i = 1$): $r_1 = \frac{2}{5}$, $w_1 = \frac{4753}{8073} \approx 0.588753$.
  - Total weights: $W_{\text{ret}} = \frac{121}{270}$, $W_{\text{full}} = \frac{9301}{8970} \approx 1.036901$, both in $[W_{\min}, \bar{W}] = [\frac{2}{5}, \frac{11}{10}]$.
- **Theorem 7.3(iv) Regularity Margins:**
  $$\bar{r} = \frac{2}{5}, \quad \mu = \frac{3}{10}, \quad d_0 = \max(D_{\min}, \bar{r}) + \mu = \frac{3}{4}, \quad \bar{r} + \mu = \frac{7}{10} < 1, \quad \delta_1 = \frac{1}{10}, \quad \nu = \frac{1}{3}, \quad m = \frac{1}{2}.$$
- **Exact Rational Pre-Pilot and Post-Pilot Roots (Pythagorean Triples):**
  - Pre-pilot (full population): $D = \frac{13}{15}$, $(D - \frac{1}{4})^2 - \frac{1}{25} = (\frac{7}{12})^2$, $\kappa_-(D) = \frac{13}{180}$, $F_{\text{full}}(D; 1) = 0$.
  - Post-pilot (retained population $\{0\}$): $D' = \frac{27}{28} > D$, $(D' - \frac{1}{4})^2 - \frac{1}{25} = (\frac{24}{35})^2$, $\kappa_-(D') = \frac{27}{392}$, $F_{\text{ret}}(D'; 1) = 0$.
- **Effective Budgets and First AR Coefficients:**
  - Pre-pilot: $S^*(D) = \frac{1499267}{3487536} \approx 0.42989291 \le 1 - m = \frac{1}{2}$, $\varphi_0 = 1 + \bar{a} - D = \frac{23}{60}$.
  - Post-pilot: $S^*(D') = \frac{491}{1701} \approx 0.28865373 \le 1 - m = \frac{1}{2}$, $\varphi'_0 = 1 + \bar{a} - D' = \frac{2}{7}$.
- **Exact Moment-Correction Identity for ALL $m \in \mathbb{N}$:**
  Let $\tilde{k}_m = \sum_{i \in \{0,1\}} w_i r_i^m \frac{D - \bar{a}}{D - r_i}$ and $\tilde{k}'_m = w_0 r_0^m \frac{D' - \bar{a}}{D' - r_0}$. Then:
  - True removed effective moment: $\tilde{k}_{R, m} = w_1 r_1^m \frac{D - \bar{a}}{D - r_1} = \frac{25123}{32292} \left(\frac{2}{5}\right)^m$.
  - Shifted geometric series: $\sum_{n=0}^{\infty} \frac{\tilde{k}'_{m+n}}{D^{n+1}} = \frac{100}{207} \left(\frac{1}{10}\right)^m$ (converges since $|r_0| = \frac{1}{10} < \frac{13}{15} = D$).
  - Strictly positive equilibrium correction term: $(D' - D) \sum_{n=0}^{\infty} \frac{\tilde{k}'_{m+n}}{D^{n+1}} = \frac{205}{4347} \left(\frac{1}{10}\right)^m > 0$.
  - Exact identity (`p1_pilot_equilibrium_correction`):
    $$\tilde{k}_{R,m} = \tilde{k}_m - \frac{D - \bar{a}}{D' - \bar{a}}\left(\tilde{k}'_m + (D' - D)\sum_{n=0}^{\infty} \frac{\tilde{k}'_{m+n}}{D^{n+1}}\right).$$
  - Strict nondegeneracy of the naive difference:
    $$(\tilde{k}_m - \tilde{k}'_m) - \tilde{k}_{R,m} = -\frac{41}{4140} \left(\frac{1}{10}\right)^m < 0 \quad \forall m \in \mathbb{N}.$$

### 2.2 Hypothesis-by-Hypothesis Verification Checklist (Theorem 7.5(iv) + Theorem 7.3(iv))

| Hypothesis / Requirement | Witness Value / Bound | Lean Verification | Interval Certificate |
| :--- | :--- | :--- | :--- |
| Retained population fixed; $r_0 \ne \bar{a}$ | $r_0 = \frac{1}{10} \ne \frac{1}{4} = \bar{a}$ | `t1_2_theorem_7_5_iv_witness` | `verify_t1_2` |
| Weight bounds $[W_{\min}, \bar{W}]$ pre & post | $W_{\text{ret}} = \frac{121}{270}$, $W_{\text{full}} = \frac{9301}{8970} \in [\frac{2}{5}, \frac{11}{10}]$ | `t1_2_theorem_7_5_iv_witness` | `verify_t1_2` |
| Margin $d_0 = \max(D_{\min}, \bar{r}) + \mu$, $\bar{r} + \mu < 1$ | $d_0 = \frac{3}{4}$, $\bar{r} + \mu = \frac{7}{10} < 1$, $\delta_1 = \frac{1}{10}$ | `t1_2_theorem_7_5_iv_witness` | `verify_t1_2` |
| Valid pre & post roots $d_0 \le D - \delta_1$, $D < D' < 1$ | $D = \frac{13}{15}$, $D - \delta_1 = \frac{23}{30} \ge \frac{3}{4}$; $D' = \frac{27}{28}$ | `t2_pre_post_roots` | Exact rational |
| Slope $\ge \nu = \frac{1}{3}$ on $[d_0, 1]$ (both pre & post) | Proved on all $[\frac{3}{4}, 1]$; unique on $(D, 1]$, $(D', 1]$ | `t2_regularity_and_isolation` | $\min \partial_D F_{\text{pre}} \ge 0.38155$, $\min \partial_D F_{\text{post}} \ge 0.87076$ |
| Budget stability margin $S^* \le 1 - m = \frac{1}{2}$ | $S^*_{\text{pre}} = \frac{1499267}{3487536}$, $S^*_{\text{post}} = \frac{491}{1701} \le \frac{1}{2}$ | `t1_2_theorem_7_5_iv_witness` | Exact rational |
| Reduced-form budget identity (`p1_eqcut_budget`) | Holds at both $D$ and $D'$ | `t1_2_theorem_7_5_iv_witness` | Exact SymPy |
| Closed-loop Schur stability (`p1_eq_stability_K`) | Criteria $0.19877 < 1$ (pre), $0.03968 < 1$ (post) | `t1_2_theorem_7_5_iv_witness` | $\rho_{\text{pre}} = 0.55608$, $\rho_{\text{post}} = 0.29901$ |
| `p1_pilot_equilibrium_correction` $\forall m \in \mathbb{N}$ | Exact `HasSum` + correction identity $\forall m : \mathbb{N}$ | `t2_pilot_correction_all_m` | $m = 0\dots 8$ residual $< 10^{-64}$ |
| Nonzero correction & naive bias $\forall m \in \mathbb{N}$ | Correction $\frac{205}{4347}(1/10)^m > 0$; naive bias $-\frac{41}{4140}(1/10)^m \ne 0$ | `t2_pilot_correction_all_m` | Exact SymPy + `iv` |

---

## 3. Verification Commands & Observed Results

1. **Python Symbolic & 65-Digit Interval Verification:**
   ```bash
   /Users/pratik_n/Downloads/Machine_Markets_Master_Release/.venv/bin/python \
     research_extension/paper1_publication_revision/workstream_t1/verify_t1_witnesses.py
   ```
   **Result:** Exited with code `0`; printed `ALL CERTIFICATES PASSED!` and generated `t1_witness_certificates.json`.

2. **Lean 4 Compilation (Zero Warnings, Zero `sorry`/`admit`/`axiom`/`native_decide`):**
   ```bash
   cd research_extension/current_manuscript_lean_20261008
   PATH="/Users/pratik_n/.elan/bin:$PATH" lake env lean -DwarningAsError=true \
     --root=../paper1_publication_revision ../paper1_publication_revision/PublicationRevision97_T1Witnesses.lean
   ```
   **Result:** Exited with code `0` with no output.

3. **Lean 4 Axioms Audit:**
   ```bash
   cd research_extension/current_manuscript_lean_20261008
   TMP_OLEAN=$(mktemp -d)
   PATH="/Users/pratik_n/.elan/bin:$PATH" lake env lean -DwarningAsError=true \
     --root=../paper1_publication_revision -o "$TMP_OLEAN/PublicationRevision97_T1Witnesses.olean" \
     ../paper1_publication_revision/PublicationRevision97_T1Witnesses.lean
   LEAN_PATH="$TMP_OLEAN:$(PATH="/Users/pratik_n/.elan/bin:$PATH" lake env printenv LEAN_PATH)" \
     PATH="/Users/pratik_n/.elan/bin:$PATH" lake env lean -DwarningAsError=true \
     --root=../paper1_publication_revision ../paper1_publication_revision/PublicationRevision97_T1WitnessesAxioms.lean
   rm -rf "$TMP_OLEAN"
   ```
   **Result:** Exited with code `0`; all 26 declarations in `Paper1Revision97` depend solely on `[propext, Classical.choice, Quot.sound]`:
   - `kappaMinus_eq_div`, `kappaMinus_hasDerivAt`, `p1SM_hasDerivAt`, `p1Fcut_hasDerivAt`, `kappaMinus_antitone_on`, `deriv_lb_shared`, `strictMonoOn_of_hasDerivAt_pos`
   - `t1_moments_match`, `t1_resolvent_iteratedDerivWithin`, `t1_fz_regularity`, `t1_kappa_at_DA`, `t1_FA_root`, `t1_deriv_ge_nu`, `t1_F_neg_below`, `t1_DB_exists`, `t1_pre_roots_exist`, `t1_stability_of_root`, `t1_1_theorem_7_3_iii_witness`
   - `t2_retained_filter`, `t2_removed_filter`, `t2_kappa_pre`, `t2_kappa_post`, `t2_pre_post_roots`, `t2_regularity_and_isolation`, `t2_pilot_correction_all_m`, `t1_2_theorem_7_5_iv_witness`
