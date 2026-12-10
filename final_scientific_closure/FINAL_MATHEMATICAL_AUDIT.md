# FINAL MATHEMATICAL AUDIT (PHASE 1)

**Manuscript Audited:** `Prices Reveal How Much, Not Who: Trading Algorithms and the Limits of Price-Based Supervision` (`paper1-jedc-revision-v2` worktree)  
**Scope:** Tasks 1.1–1.4 covering Theorem 7.4 (`n:exactrate`) population scope, full 16-step independent re-derivation of the two-moment lower-bound repair, complete audit of the Theorem 7.4(iii) upper bound, and adversarial review of every principal theorem (`4.1`–`7.8`).  
**Phase 1 Verdict:** `VERIFIED_PASS` (every essential proof obligation verified from first principles; all precision and scope refinements identified below were applied in Phase 6 into `Paper1_JEDC_main.tex` and `Paper1_JEDC_online_supplement.tex`).

---

## Task 1.1 — Theorem 7.4(ii) Population Scope Resolution

### Inconsistency Identified at Baseline Entry
In `Paper1_JEDC_main.tex:419` (prior to Phase 6 repair), Theorem 7.4(ii) (`\label{n:exactrate}`) retained `Theorem~\ref{n:eqcut}(iv)`'s reference setting without restricting $M_0$ to finite support, yet asserted:
> *"Then for all large $T$ there are two **finite populations**, each within total variation $C(\log T)^{-4}$ of $M_0$, with the following property."*

This statement is mathematically inconsistent when $M_0$ is a general Borel measure with a nonzero nonatomic (continuous) component $M_0^c$ of mass $c_{\mathrm{cont}} = M_0^c((0, \bar r]) > 0$: for any finitely supported atomic measure $M'$, $\|M' - M_0\|_{\mathrm{TV}} \ge \|M_0^c\|_{\mathrm{TV}} = c_{\mathrm{cont}} > 0$, so finite populations cannot approximate $M_0$ within $C(\log T)^{-4}$ in total variation once $C(\log T)^{-4} < c_{\mathrm{cont}}$. Additionally, the zero-atom shift and interior mean $\mu_0 = m_1/m_0 \in (0, \bar r)$ require $M_0$ to be supported in $(0, \bar r]$ rather than $[0, \bar r]$ (excluding Dirac mass at $0$, which blends into persistence $a$ under Theorem `S-thm:merged(i)` and is excluded by `PublicationRevision80.InCutClassBand`).

### Formal Resolution & Distinction Across Population Regimes

| Regime / Object | Finite-Support Reference ($M_0$ atomic, finite) | General Borel Reference ($M_0$ with continuous mass $c_{\mathrm{cont}} > 0$) | Fixed-$K$ Theorem `n:cost` Contrast |
| --- | --- | --- | --- |
| **Reference Support** | Finite $S_0 \subset (0, \bar r]$, $\ge 1$ point $< \bar r$, total weight $\in [W_{\min}, \bar W]$ | Borel measure on $(0, \bar r]$, not concentrated at $\bar r$, weight $\in [W_{\min}, \bar W]$ | $K$ fixed atoms inside $r_c + \Delta\eta[-1,1]$ |
| **Constructed Pair $M_\pm$** | $\frac{D-r}{D-\bar a}((1-\lambda)\tilde M_0 + \zeta + \nu_\pm)$ is **finitely supported** on `Uset` $\subset (0, \bar r]$ | Same algebraic formula carries continuous mass $(1-\lambda)M_0^c$, hence is a **general Borel measure** on $(0, \bar r]$ | Two fixed-$K$ quadrature laws (Gauss vs. Gauss–Radau) |
| **Total Variation to $M_0$** | Exact finite-$l^1$ atomic TV $\le \frac{2C_*+1}{\mu}(\log T)^{-4}$ | Exact Borel TV $\le \frac{2C_*+1}{\mu}(\log T)^{-4}$ (continuous mass difference is only $\lambda M_0^c = O((\log T)^{-4})$) | Fixed-order distance scales as $\Delta\eta^{0}$ or $(\Delta\eta)^{2K-1}$ |
| **Dimension as $T \to \infty$** | **Growing group count $K_\pm(T)$** with $1/\delta \asymp T^{1/2}$ (unrestricted finite $K$) | Infinite-dimensional Borel neighborhood in $\mathcal{C}_{\mathrm{common}}$ | **Fixed $K \ge 2$** throughout ($\Delta\eta \to 0$) |
| **Formalized in Lean 4?** | **Yes** (`Paper1Revision80.main_theorem_7_4_ii_harmonic_band` over `Finset ι`) | **No** (explicitly paper-only in `S-sec:exactrate` and Section 9 / Table `tab:thm74audit` Row 2) | **Yes** (`PublicationRevision35`–`42`) |
| **Upper Bound Compatibility** | Both $M_\pm \in \mathcal{C}_{\mathrm{common}}$ ($\mu/2$, $\nu/2$, $\delta_1/2$, $\mathfrak{m}/2$, $[W_{\min}, \bar W]$, $\bar r$; Lean & paper `(iii)` apply) | Both $M_\pm \in \mathcal{C}_{\mathrm{common}}$ (paper Borel Theorem `7.4(iii)` applies uniformly) | Prony recovery requires $\vartheta$-separation & $w_i \ge w_{\min}$ |

**Required Text Corrections (applied in Phase 6):**
1. Explicitly specified $\mathrm{supp}(M_0) \subset (0, \bar r]$ in `Theorem~\ref{n:exactrate}(ii)` (`Paper1_JEDC_main.tex`).
2. Replaced *"there are two finite populations"* in `Theorem~\ref{n:exactrate}(ii)` with the exact split between finitely supported $M_0$ (finite populations on $(0, \bar r]$ in $[W_{\min}, \bar W]$) and general Borel $M_0$ with a nonzero nonatomic component (requiring Borel-measure alternatives in total variation, Supplement Section `S-sec:exactrate`).

---

## Task 1.2 — Independent First-Principles Re-Derivation of the Two-Moment Repair

Let $M_0$ satisfy $\mathrm{supp}(M_0) \subset (0, \bar r]$, $M_0((0, \bar r)) > 0$, $M_0((0, \bar r]) \in [W_{\min}, \bar W]$ ($W_{\min} > 0$), pre-cut principal root $D \ge \max(D_{\min}, \bar r) + \mu$ ($D < 1$ necessarily since $F(1; 1) = \kappa_-(1) S_{M_0}(1) > 0$), $F_{M_0}(y; 1) \ge \kappa_p (y - D)$ on $[D, 1]$, effective budget $S^*(M_0) \le 1 - \mathfrak{m}$, $\partial_D F_{M_0}(\cdot\,; \theta) \ge \nu > 0$ on $[D_\theta - \delta_1, 1]$ with $D_\theta - \delta_1 \ge \max(D_{\min}, \bar r) + \mu$, $0 < \theta < 1$, and $Q'(D_\theta) \neq 0$. Put $z_0 = D_\theta(M_0)$, $h = h(z_0) \in (0, 1)$, $B = (\log T)^{-4}$, and $\delta = c_0 T^{-1/2}$.

Set $\tilde M_0 = \Upsilon_D M_0$ where $\Upsilon_D(r) = \frac{D - \bar a}{D - r}$. Because $r \in (0, \bar r]$ and $D \ge \max(\bar a + 2A\sigma_F\sigma_\xi, \bar r) + \mu$, we have $D - \bar a \ge \mu$, $D - r \in [\mu, D]$, and hence
$$0 < \mu \le 1 - \frac{\bar a}{D} \le \Upsilon_D(r) \le \frac{1 - \bar a}{\mu} \qquad \forall r \in (0, \bar r].$$
Consequently $m_0 := k_0(\tilde M_0) \ge \mu W_{\min} > 0$, and $M_0((0, \bar r)) > 0 \implies \int (\bar r - r) d\tilde M_0 > 0 \implies \mu_0 := k_1(\tilde M_0)/m_0 \in (0, \bar r)$. Fix separated atoms independently of $T$:
$$r_- := \frac{\mu_0}{2}, \qquad r_+ := \frac{\mu_0 + \bar r}{2} \qquad \bigl(0 < r_- < \mu_0 < r_+ < \bar r\bigr).$$

### Step-by-Step Verification of All 16 Obligations

1. **Zero-Atom Shift & Moment Control:** Lemma A + Sion minimax duality (`eq:exactdual`) furnish a finitely supported signed measure $\nu_{\mathrm{raw}}$ on $[0, \bar r]$ with $|\nu_{\mathrm{raw}}| \le B$, $\|k(\nu_{\mathrm{raw}})\|_2 \le \delta$, and $G_{\nu_{\mathrm{raw}}}(z_0) \ge c_A B^{1-h}\{\delta / \log^{1/2}(B/\delta)\}^h$. Writing $\alpha_0 := \nu_{\mathrm{raw}}(\{0\})$ ($|\alpha_0| \le B$) and shifting any zero mass to $\epsilon := \min(r_-/2, \delta/(4B)) \in (0, 1/2)$ via $\nu_{\mathrm{shift}} := \nu_{\mathrm{raw}} + \alpha_0(\delta_\epsilon - \delta_0)$:
   - By the triangle inequality, $|\nu_{\mathrm{shift}}| \le |\nu_{\mathrm{raw}} - \alpha_0\delta_0| + |\alpha_0| = |\nu_{\mathrm{raw}}| \le B$ *(correction to Supplement prose: triangle inequality gives $\le B$ unconditionally, avoiding the overstatement "preserves total variation" if $\nu_{\mathrm{raw}}(\{\epsilon\})$ happened to carry opposite sign)*.
   - Since $k_0(\delta_\epsilon - \delta_0) = 0$ and $\sum_{t\ge 1} \epsilon^{2t} = \epsilon^2/(1-\epsilon^2)$, $\|k(\nu_{\mathrm{shift}}) - k(\nu_{\mathrm{raw}})\|_2 \le |\alpha_0|\epsilon (1-\epsilon^2)^{-1/2} \le \frac{\delta}{4\sqrt{1-\bar r^2/4}} < \delta/2$, so $|k_0(\nu_{\mathrm{shift}})| \le \delta$, $|k_1(\nu_{\mathrm{shift}})| \le \frac{5}{4}\delta$, and $\|k(\nu_{\mathrm{shift}})\|_2 \le \frac{3}{2}\delta$.
   - $|G_{\nu_{\mathrm{shift}}}(z_0) - G_{\nu_{\mathrm{raw}}}(z_0)| \le |\alpha_0|\frac{\epsilon}{z_0(z_0-\epsilon)} \le C(M_0)\delta$.

2. **Zeroth & First Moment Cancellation ($k_0(\nu)=k_1(\nu)=0$):** With $k_0 := k_0(\nu_{\mathrm{shift}})$ and $k_1 := k_1(\nu_{\mathrm{shift}})$, solve
   $$c_- + c_+ = k_0, \qquad r_- c_- + r_+ c_+ = k_1 \implies c_- = \frac{r_+ k_0 - k_1}{r_+ - r_-}, \quad c_+ = \frac{k_1 - r_- k_0}{r_+ - r_-}.$$
   Since $(r_+ + r_-)|k_0| + 2|k_1| \le 2\bar r \delta + \frac{5}{2}\delta < 5\delta$, we obtain **$|c_-| + |c_+| \le \frac{5\delta}{r_+ - r_-}$** *(audit catch: Supplement previously wrote $4\delta/(r_+ - r_-)$, which can be tight if $\bar r > 0.75$ and $|k_1| \approx 1.25\delta$; updating to $5\delta/(r_+ - r_-)$ makes it hold strictly for all $\bar r \in (0, 1)$)*. Setting $\nu := \nu_{\mathrm{shift}} - c_-\delta_{r_-} - c_+\delta_{r_+}$ gives $k_0(\nu) = k_1(\nu) = 0$, $\mathrm{supp}(\nu) \subset (0, \bar r]$ finite, $|\nu| \le B + \frac{5\delta}{r_+-r_-} \le 2B$ (for large $T$), $\|k(\nu)\|_2 \le C_k\delta$, and $G_\nu(z_0) \ge \frac{c_A}{2} B^{1-h}\{\delta/\log^{1/2}(B/\delta)\}^h$ (since $h < 1 \implies \delta = o(B^{1-h}\delta^h \log^{-h/2}(B/\delta))$). Replacing $\nu$ by $-\nu$ if needed ensures $G_\nu(z_0) > 0$.

3. **Jordan Decomposition & Balancing Measure $\zeta > 0$:** Write $\nu = \nu_+ - \nu_-$ into disjoint positive finite measures. Because $k_0(\nu) = k_1(\nu) = 0$ and $G_\nu(z_0) \neq 0$, both $\nu_+$ and $\nu_-$ share identical mass $s := \nu_\pm((0,\bar r]) \in (0, B]$ and first moment $t := \int r\,d\nu_\pm \in (0, \bar r s]$. Define
   $$C_* := \frac{2\bar r}{\min(\mu_0 - r_-, r_+ - \mu_0)} > 2, \qquad \lambda := \frac{C_* B}{m_0} \in (0, 1/2] \text{ for } T \ge T_0(M_0).$$
   Solve $\zeta_- + \zeta_+ = \lambda m_0 - s$ and $r_- \zeta_- + r_+ \zeta_+ = \lambda m_1 - t$:
   $$(r_+ - r_-)\zeta_- = \lambda m_0(r_+ - \mu_0) - (r_+ s - t) \ge 2\bar r B - \bar r B = \bar r B > 0,$$
   $$(r_+ - r_-)\zeta_+ = \lambda m_0(\mu_0 - r_-) - (t - r_- s) \ge 2\bar r B - \bar r B = \bar r B > 0.$$
   Hence $\zeta = \zeta_-\delta_{r_-} + \zeta_+\delta_{r_+}$ is strictly positive on $\{r_-, r_+\} \subset (0, \bar r)$ for all large $T$ even at extreme distributions of $\nu_\pm$.

4. **Positivity & Strictly Positive Support (4–5):** $\tilde M_\pm := (1-\lambda)\tilde M_0 + \zeta + \nu_\pm$ has $(1-\lambda) \ge 1/2 > 0$, $\zeta > 0$, $\nu_\pm \ge 0$, all supported strictly inside $(0, \bar r]$. Multiplication by $(D - r)/(D - \bar a) > 0$ on $(0, \bar r]$ yields positive measures $M_\pm := \frac{D-r}{D-\bar a}\tilde M_\pm$ supported in $(0, \bar r]$ with $\tilde M_+ - \tilde M_- = \nu$.

5. **Exact Effective Mass & Primitive Mass (6–7):**
   $$k_0(\tilde M_\pm) = (1-\lambda)m_0 + (\lambda m_0 - s) + s = m_0, \qquad k_1(\tilde M_\pm) = (1-\lambda)m_1 + (\lambda m_1 - t) + t = m_1.$$
   Because $dM_\pm = \frac{D-r}{D-\bar a}d\tilde M_\pm$, integration gives identically:
   $$M_\pm((0, \bar r]) = \frac{D k_0(\tilde M_\pm) - k_1(\tilde M_\pm)}{D - \bar a} = \frac{D m_0 - m_1}{D - \bar a} = M_0((0, \bar r]) \in [W_{\min}, \bar W].$$

6. **Total Variation Proximity (8):** $|\tilde M_\pm - \tilde M_0| = |-\lambda \tilde M_0 + \zeta + \nu_\pm| \le \lambda m_0 + |\zeta| + s \le (2C_* + 1)B$. Multiplying by $\frac{D-r}{D-\bar a} \le \frac{1}{\mu}$ yields $\|M_\pm - M_0\|_{\mathrm{TV}} \le \frac{2C_*+1}{\mu} (\log T)^{-4}$.

7. **Pre-Cut Principal Root $D$ & MVT Simple-Root Preservation (9):**
   - Exact value at $D$: $S_{M_\pm}(D) = \frac{k_0(\tilde M_\pm)}{D-\bar a} = \frac{m_0}{D-\bar a} = S_{M_0}(D)$, so $F_{M_\pm}(D; 1) = F_{M_0}(D; 1) = 0$.
   - Uniform $C^1$ closeness on $[D, 1]$: $\kappa_-(y)$ is smooth with bounded value and derivative on $[D_{\min}+\mu, 1]$, while $|S'_{M_\pm}(y) - S'_{M_0}(y)| \le \mu^{-2}\|M_\pm - M_0\|_{\mathrm{TV}} \le C B$, giving $\sup_{[D,1]}|F'_{M_\pm}(\cdot; 1) - F'_{M_0}(\cdot; 1)| \le C_1 B$.
   - By the Mean Value Theorem from $F_{M_\pm}(D; 1) - F_{M_0}(D; 1) = 0$, for every $y \in [D, 1]$ and $C_1 B \le \kappa_p/2$:
     $$F_{M_\pm}(y; 1) = F_{M_0}(y; 1) + \int_D^y \bigl(F'_{M_\pm}(u; 1) - F'_{M_0}(u; 1)\bigr)\,du \ge \bigl(\kappa_p - C_1 B\bigr)(y - D) \ge \frac{\kappa_p}{2}(y - D) > 0 \quad (y > D).$$
   Thus $D$ remains the unique largest (simple principal) root of $F_{M_\pm}(\cdot; 1)$ on $[D, 1]$ with halved margin $\kappa_p/2$ everywhere without a punctured gap near $D$.

8. **Equilibrium Margins & Common Class $\mathcal{C}_{\mathrm{common}}$ (10–11):** By Lipschitz dependence on $\|M_\pm - M_0\|_{\mathrm{TV}} = O(B)$ on $[\max(D_{\min}, \bar r) + \mu, 1]$ and $D_\theta(M_\pm) = z_0 + O(B)$, for $T \ge T_0(M_0)$ both $M_\pm$ satisfy $S^*(M_\pm) \le 1 - \mathfrak{m}/2$, $D_\theta(M_\pm) - \delta_1/2 \ge \max(D_{\min}, \bar r) + \mu/2$, $\partial_D F_{M_\pm}(\cdot; \theta) \ge \nu/2$ on $[D_\theta(M_\pm) - \delta_1/2, 1]$, and exact primitive weight $\in [W_{\min}, \bar W]$. Both belong to the common admissible class $\mathcal{C}_{\mathrm{common}} = \mathcal{C}(\mu/2, \nu/2, \delta_1/2, \mathfrak{m}/2, [W_{\min}, \bar W], \bar r)$ (and preserve `InCutClassBand` on `Finset ℝ` when $M_0$ is finite).

9. **Uniform Spectra & Gaussian KL Divergence (12–13):** At common pre-cut root $D$, both pricing-error AR($\infty$) processes share $a^* = \bar a/D$, $\kappa^* = \kappa_-(D)/D$, innovation variance $\sigma_e^2 = (\kappa^*)^2\sigma_\xi^2$, and differ by $\Delta\phi_j = \kappa^* k_j(\nu)$ ($\Delta\phi_0 = \Delta\phi_1 = 0$, $\|\Delta\phi\|_2 \le C\delta$). Since $\sum \phi_{\pm, j} = S^*(M_\pm) \le 1 - \mathfrak{m}/2$, $|1 - \Phi_\pm(e^{-i\omega})| \in [\mathfrak{m}/2, 2]$ so $f_\pm(\omega) \in [c_f, C_f]$ uniformly and $\|f_+ - f_-\|_{L^2} \le C\|\Delta\phi\|_2$. By Toeplitz diagonal Parseval, $\|\Sigma_+ - \Sigma_-\|_F^2 \le 2\pi(T+1)\|f_+ - f_-\|_{L^2}^2 \le C(T+1)\delta^2$, while eigenvalues of $\Sigma_-^{-1/2}\Sigma_+\Sigma_-^{-1/2}$ lie in $[c_f/C_f, C_f/c_f]$, giving $\mathrm{KL}(P_+ \| P_-) \le C'(T+1)\delta^2 \le 1$ once $c_0 \le (2C')^{-1/2}$. Adding independent $\Delta F_t$ and projecting $(F_t, x_t) \mapsto p_t$ can only decrease KL by data processing.

10. **Post-Intervention Target Separation (14):** On $J = [z_0 - \delta_1/2, 1]$, $F_+ - F_- = \theta\kappa_-(z)\frac{D - z}{D - \bar a} G_\nu(z)$. Since $\theta \in (0, 1)$, $F(D; \theta) = -(1-\theta)\kappa_-(D)S_M(D) < 0 < F(1; \theta) \implies D_\theta > D$, so $D - D(s)$ stays bounded strictly below zero on the linear homotopy $F_s = F_- + s(F_+ - F_-)$, $|D(s) - z_0| \le 2C_F B / \nu_0$, and $F_s' \ge \nu_0 > 0$. Taking discs of radius $L^{-1} = \log^{-1}(B/\delta)$ centered inside $[z_0 - 2C_F B/\nu_0, z_0 + 2C_F B/\nu_0]$ keeps all discs inside a fixed compact $K_0 \subset \Omega = \mathbb{D}\setminus[0,\bar r]$; because $B = o(L^{-1})$, $|h(\zeta) - h(z_0)| \le C_{\mathrm{Lip}}L^{-1} \implies (B/\delta)^{|h(\zeta)-h(z_0)|} = O(1)$, so complex Lemma B + Cauchy give $|G'_\nu| \le C L^3 B^{1-h(z_0)} \delta^{h(z_0)}$. Hence $|G_\nu(D(s)) - G_\nu(z_0)| \le C B L^{3 + h/2} \cdot B^{1-h}\delta^h L^{-h/2} = O((\log T)^{-(1-h/2)}) G_\nu(z_0) \le G_\nu(z_0)/2$, giving $|D_+ - D_-| \ge c G_\nu(z_0)$. Finally, $S_{M_+}(1) - S_{M_-}(1) = \frac{D-1}{D-\bar a}G_\nu(1) = O(\delta\sqrt{\log(B/\delta)}) = o(G_\nu(z_0))$ (via Cauchy–Schwarz below $n = \lceil \log(B/\delta)/\log(1/\bar r)\rceil$ and $B\bar r^n/(1-\bar r)$ tail), and $S_{M_0}(1) \ge W_{\min} > 0$, $|Q'(z_0)| > 0$ yield $\Delta = |S^*_\theta(M_+) - S^*_\theta(M_-)| \ge c G_\nu(z_0)$.

11. **Bretagnolle–Huber & Harmonic-Measure Exponents (15–16):** Tsybakov Lemma 2.6 gives $\max_\pm P_\pm(|\hat S - S^*_\theta(M_\pm)| \ge \Delta/2) \ge \frac{1}{4}\exp(-\mathrm{KL}) \ge \frac{1}{4e} \approx 0.09197 \ge \frac{1}{12}$. Since $B = (\log T)^{-4}$, $\delta = c_0 T^{-1/2}$, and $h \in (0, 1)$,
    $$\Delta/2 \ge c' T^{-h/2} (\log T)^{-(4 - \frac{7}{2}h)} \ge c' T^{-h/2} (\log T)^{-5}.$$

### Boundary-Case Check ($\mu_0 \to 0^+$ and $\mu_0 \to \bar r^-$)
If a sequence of reference populations $M_0^{(n)}$ approaches $\delta_0$ ($\mu_0 \to 0^+$) or $\delta_{\bar r}$ ($\mu_0 \to \bar r^-$), then $r_+ - r_- \to 0$ or $C_* = \frac{2\bar r}{\min(\mu_0 - r_-, r_+ - \mu_0)} \to \infty$, blowing up $C_{\mathrm{TV}}$, $T_0$, and $1/c'$. Because Theorem 7.4(ii) is a pointwise minimax theorem whose constants *"may also depend on $M_0$"* (`Paper1_JEDC_main.tex:422`) and restricts strictly to $\mathrm{supp}(M_0) \subset (0, \bar r]$ not concentrated at $\bar r$, the lower bound is fully valid and consistent at every admissible $M_0$.

---

## Task 1.3 — Independent Re-Derivation of Theorem 7.4(iii) Upper Bound

Audited all 11 components in `S-sec:exactrate` (`line 1825-1829`) and `S-sec:eqcut` (`line 1734`):
1. **Return-covariance reconstruction & decay (`i`):** From $\Delta p_t = \Delta F_t + \Delta x_t$ and independent $\Delta F_t$, $d_i = 2c_i - c_{i-1} - c_{i+1}$ for $i \ge 1$. Under uniform tap bounds $0 \le \phi_j \le C_0 \bar r^j$ and $\sum \phi_j \le 1 - \mathfrak{m}/2$, choosing $R_0 \in (1, 1/\bar r)$ close to $1$ depends only on $(C_0, \bar r, \mathfrak{m})$ and ensures $|\Phi(w)| \le 1 - \mathfrak{m}/4$ on $|w| \le R_0$, giving $|c_u| \le C \rho^u$ ($\rho = R_0^{-1} < 1$). Telescoping confirms $c_u + \sum_{i=u+1}^{L'} (i-u)d_i = (L'-u+1)c_{L'} - (L'-u)c_{L'+1} = O(L'\rho^{L'})$.
2. **Hanson–Wright & Yule–Walker (`i`):** Return spectral density is uniformly bounded above by $\sigma_F^2/(2\pi) + 4\sup f_x$; Conjugated Toeplitz quadratic forms give $\max_{1 \le i \le L'} |\hat d_i - d_i| \le C\{\log(L'/\beta)/T\}^{1/2}$ ($L' = \lceil C'\log T\rceil$), propagating via triangular double sum (weight $\le L'^2$) to $E_c = O((\log T)^2\{\log(\log T/\beta)/T\}^{1/2})$. Lower bound $\lambda_{\min}(\Gamma_L) \ge 2\pi\inf f_x \ge \sigma_e^2/4 > 0$ makes $\hat\Gamma_L \succ 0$ on the sampling event for large $T$ and yields $\|\hat\phi - \phi_{0:L-1}\|_2 \le \delta_T = C(\log T)^3\{\log(\log T/\beta)/T\}^{1/2}$ (with pricing-error regression achieving $O(\sqrt{\log T}\,T^{-1/2})$ via Step 1 or $\sqrt{\log(\log T/\beta)}T^{-1/2}$ via Gaussian Hanson–Wright).
3. **Upper Compact Margin Fix for Uniformity of Lemma B Constant (`iii`):** On $\mathcal{C}_{\mathrm{common}}$ with fixed $\theta \in (0, 1)$, $\kappa_-(D) \ge \frac{A\sigma_F^2 D}{D-\bar a} \ge A\sigma_F^2 > 0$ and $S_M(D_\theta) \ge W_{\min} > 0$, hence
   $$1 - D_\theta = \theta \kappa_-(D_\theta) S_M(D_\theta) \ge \theta A \sigma_F^2 W_{\min} =: \eta_{\max} > 0.$$
   Therefore for large $T$, Stage 1 pilot localization $|\hat D^{(1)} - D_\theta| \le \tau_T/2 = O((\log T)^4 T^{-\gamma/2})$ places $W_T \subset [\max(D_{\min},\bar r)+\mu/2, 1-\eta_{\max}/2] =: K_{\mathcal{C}} \subset (\bar r, 1)$, guaranteeing a genuinely uniform compact Lemma B constant $C(K_{\mathcal{C}})$ and uniform bound $h(D_\theta) \le h(1-\eta_{\max}/2) =: h_{\max} < 1$ across all $M \in \mathcal{C}_{\mathrm{common}}$. *(Explicitly added to `S-sec:exactrate` in Phase 6.)*
4. **Grid Simultaneous Bound & Exact Log Power Check:** Because $\|\hat k - k_{0:L-1}\|_2 \le C\delta_T$ is independent of the grid node $z \in W_T$, Cauchy–Schwarz bounds $\sup_{z \in \mathrm{grid}} |\hat G(z) - G_{\tilde M}(z)| \le C \delta_T^{h(z)}\log^2 T$ simultaneously on the single probability $1-\beta$ event (no grid union bound needed), linear interpolation adds $O(T^{-2})$ ($\sup_{W_T}|G''_{\tilde M}| \le B/\mu^3$), and continuity of $h$ on $K_{\mathcal{C}}$ gives $\tau_T |\log \delta_T| = O(T^{-\gamma/2}\log^5 T) \to 0$. Because $h_{\max} < 1$, the exact logarithmic power of $\delta_T^{h(D_\theta)}\log^2 T$ satisfies
   $$3 h(D_\theta) + 2 \le 5 - 3(1 - h_{\max}) < 5, \qquad \implies (\log T)^{3h(D_\theta)+2}(\log\log T)^{h(D_\theta)/2} = o\bigl((\log T)^5\bigr),$$
   strictly matching Main Theorem 7.4(iii)'s $(\log T)^5 T^{-h(D_\theta)/2}$ uniformly on $\mathcal{C}_{\mathrm{common}}$.
5. **Root Selection & Fallback:** Sign change of $\hat F$ at $D_\theta \pm 2C\epsilon_T/\nu_0 \in W_T$ (valid since $h > \gamma \implies \epsilon_T = o(\tau_T)$) guarantees existence by IVT, and $\partial_D F \ge \nu/2$ on $[D_\theta - \delta_1/2, 1]$ forces **every** root of $\hat F$ in $W_T$ (even without monotonicity of $\hat F$) within $2C\epsilon_T/\nu$ of $D_\theta$; fallbacks are included inside the failure event of probability $\le \beta$ once $T \ge T_0$. Compatibility between `(ii)` and `(iii)` holds across $\mathcal{C}_{\mathrm{common}}$ for both growing-$K(T)$ finite and general Borel classes.

---

## Task 1.4 — Adversarial Review of Principal Theorems (`4.1`–`7.8`)

| Theorem / Prop. | Adversarial Check Summary | Degenerate / Boundary Findings | Action |
| --- | --- | --- | --- |
| **Thm 4.1 (`n:suff`)** | Sound path-by-path induction | Assumes public signal $s_t$ depends only on $(p, F)$; private-information feedback would break kernel sufficiency (by design). | None needed |
| **Thm 4.2 (`n:ident`)** | Minimal Kalman–Ho realization sound | Exact $(a, \kappa)$ known, $x_{-1}=0$, zero initial state, noiseless probes; $r_i=0$ merges with $a$ (`S-thm:merged(i)`). | None needed |
| **Thm 5.1 (`n:thm_inventory`)** | CARA OLG fixed point exact | $\Lambda_0 = 0$ degenerate fold breaks `(iv)` linearization ($\Lambda_0 > 0$ assumed); principal branch selection is external assumption, not dynamic stability (stated explicitly). | None needed |
| **Thm 5.3 (`n:thm_eqreduced`)** | Reduced-form bijection sound | Transmission zeros `(ii)` require $\bar a > 0$, distinct $r_i \in (0,1)$, $w_i > 0$, $D > \max(\bar a, \max r_i)$; `(iv)` enforces $\sigma_F > \kappa^*\sigma_\xi$. | None needed |
| **Thm 6.1 (`n:cost`)** | Gauss/Radau hard-pair rate sound | Fixed $K \ge 2$; upper bound `(iii)` assumes $\vartheta$-separated $s_i$ and weights $\ge w_{\min} > 0$; passive `(i)` requires Gaussian or bounded-KL innovations (`S-lem:nongauss`). | None needed |
| **Thm 6.2 (`n:passiveupper`)** | Berk AR($L$) tail & Chebyshev sound | Main states elementary $2\beta$, $\beta^{-1}$ Chebyshev bound; Supplement notes sub-exponential $\log(1/\beta)$ improvement. | None needed |
| **Thm 7.1 (`n:separation`)** | Clean fixed-impact synthesis | Tag decoupling `(iv)` relies on common impact $\kappa$ (`T-prop:hetimpact` breaks ties across heterogeneous $\kappa_i$). | None needed |
| **Prop 7.2 (`n:target`)** | Clean fixed-impact ceiling separation | Contrarian net-feedback sign condition stated cleanly in setting. | None needed |
| **Thm 7.3 (`n:eqcut`)** | Sound across `(i)`–`(iv)` | At $\theta = 0$, $D_0 = 1, S^*_0 = \bar a$ is degenerate (`Thm 7.4` separates $\theta = 0$ explicitly); `7.3(iv)` holds cleanly even for $r_i = 0$ because only $z \ge \bar r + \mu$ enters Stage 1. | None needed |
| **Thm 7.4 (`n:exactrate`)** | Sound after Task 1.1–1.3 fixes | Fixed atomic-vs-Borel TV scope in `(ii)`, added $\mathrm{supp}(M_0) \subset (0, \bar r]$, refined $4\delta \to 5\delta$ and triangle-ineq TV wording in `S-sec:exactrate`, explicit $1-\eta_{\max}$ upper margin in `(iii)`. | **Applied in Phase 6** |
| **Thm 7.5 (`n:pilot`)** | Clean ex post difference formula | Requires retained group rules invariant during pilot and $D, D' \ge \max(D_{\min}, \bar r) + \mu$; if $D'=D$ correction vanishes cleanly. | None needed |
| **Prop 7.6 (`n:relabelmain`)** | **Minor quantifier ambiguity in `(i)`** | Explicitly clarifies that `z* in (0, 1)` holds at the supervisor's optimal policy `(theta_H*, theta_B*)` of part `(ii)`, matching the Supplement. | **Applied in Phase 6** |
| **Thm 7.7 (`n:crowding`)** | Sound for every real $n > 2$ | Boundary $n=2$ breaks $(\delta^*)^{n-2}$ decay (explains why $n > 2$ is sharp and `PublicationRevision80` lifts $n \ge 3$ to real $n > 2$). | None needed |
| **Thm 7.8 (`n:instruments`)** | Partial-equilibrium reduced form | Explicitly conditional on fixed pre-policy $(V,D,a,\kappa)$ and common $(\beta_{\mathrm{d}}, b)$, juxtaposed with `T-prop:lucas` and `T-prop:hetimpact`. | None needed |
