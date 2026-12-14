# Workstream T2: Global Pooling Frontier Theorem (T2.1 & T2.2)

## 1. Model, Equilibrium Primitives, and Global Minimax Risk

We work in the exact notation of Paper 1 (*"When Can Prices Guide Trading Restrictions?"*, Sections 2–7 and Online Supplement S17–S18).

### 1.1 Dealer Primitives and Population Measure
Fix dealer primitives $(\bar a, A, \sigma_F^2, \sigma_\xi^2)$ with $\bar a \in [0, 1)$, $A, \sigma_F, \sigma_\xi > 0$, positive no-feedback discriminant
$$
\Lambda_0 := (1 - \bar a)^2 - 4A^2\sigma_F^2\sigma_\xi^2 > 0, \qquad D_{\min} := \bar a + 2A\sigma_F\sigma_\xi < 1.
$$
For $D \in [D_{\min}, 1]$, the low-impact dealer root is
$$
\kappa_-(D) := \frac{D\bigl((D - \bar a) - \sqrt{(D - \bar a)^2 - 4A^2\sigma_F^2\sigma_\xi^2}\bigr)}{2A\sigma_\xi^2}
= \frac{2A\sigma_F^2 D}{(D - \bar a) + \sqrt{(D - \bar a)^2 - 4A^2\sigma_F^2\sigma_\xi^2}}.
$$
A trader population is a finite positive Borel measure $M$ on $[0, \bar r]$ ($\bar r \in (0, 1)$), specializing in the $K$-group model to $M = \sum_{i=1}^K w_i \delta_{r_i}$ with weights $w_i \ge 0$ and memory rates $r_i \in [0, \bar r]$. Its kernel taps and Stieltjes transform are
$$
k_m(M) := \int_0^{\bar r} r^m\, dM(r) \quad (m \ge 0), \qquad S_M(z) := \int_0^{\bar r} \frac{1}{z - r}\, dM(r) \quad (z \notin [0, \bar r]).
$$

### 1.2 Post-Cut Equilibrium, Effective Budget, and Harmonic Measure
Given a uniform cut $\theta \in (0, 1]$ (with $\theta = 1$ pre-cut, and noting $\theta = 0 \implies S^*_0 \equiv \bar a$), the dealer equilibrium root equation is
$$
F_M(D; \theta) := D - 1 + \theta\,\kappa_-(D)\,S_M(D) = 0, \qquad D \in (\max(D_{\min}, \bar r), 1] \text{ (principal branch)}.
$$
Denote by $D_\theta(M)$ the largest (principal) Schur-stable root of $F_M(\cdot\,; \theta) = 0$ and $D_1(M)$ the pre-cut root. By Paper 1 Theorem 5.2(i) and Theorem 7.3(i), at any equilibrium root $D_1 = D_1(M)$ the stationary pricing-error process $x_t$ obeys the reduced-form $\mathrm{AR}(\infty)$
$$
x_t = \sum_{j=0}^\infty \phi_j x_{t-1-j} + e_t, \qquad e_t \stackrel{\mathrm{i.i.d.}}{\sim} N(0, \sigma_e^2), \quad \sigma_e = \frac{\kappa_-(D_1)}{D_1}\sigma_\xi,
$$
with $\phi_0 = 1 + \bar a - D_1$, $a^* = \bar a/D_1$, $\kappa^* = \kappa_-(D_1)/D_1$, $\phi_0 = a^* + \kappa^*\tilde k_0$, $\phi_j = \kappa^*\tilde k_j$ ($j \ge 1$), $\tilde M = \Upsilon_{D_1} M$ where $\Upsilon_D(r) = (D - \bar a)/(D - r)$, and post-cut effective budget
$$
S^*_\theta(M) := 1 - \Bigl(1 - \frac{\bar a}{D_\theta(M)}\Bigr)\frac{S_M(1)}{S_M(D_\theta(M))} = 1 - \theta S_M(1) Q(D_\theta(M)), \qquad Q(D) := \frac{(1 - \bar a/D)\kappa_-(D)}{1 - D}.
$$
Let $h(z) = h_{\bar r}(z)$ be the harmonic measure of the unit circle $\{|w|=1\}$ in the slit disk $\Omega = \{|w| < 1\} \setminus [0, \bar r]$, given on $(\bar r, 1)$ by Paper 1 Supplement Section S18's elliptic-integral formula
$$
h(z) = \frac{\int_x^{A_0} [(t^2-4)(A_0^2-t^2)]^{-1/2}\,dt}{\int_2^{A_0} [(t^2-4)(A_0^2-t^2)]^{-1/2}\,dt}, \quad a_0 = \frac{\bar r}{1 + \sqrt{1 - \bar r^2}}, \quad A_0 = a_0 + a_0^{-1} = \frac{2}{\bar r}, \quad w = \frac{z - a_0}{1 - a_0 z}, \quad x = w + w^{-1},
$$
and let $\gamma(z) := \frac{\log(z/\bar r)}{\log(1/\bar r)}$ denote the truncation exponent ($\gamma(z) < h(z)$ on $(\bar r, 1)$).

### 1.3 Global Minimax Risk and Regularity Class
For any population class $\mathcal{M}$ and cut $\theta \in (0, 1)$, the **global minimax $L^1$ risk** from a stationary Gaussian pricing-error record $X_{1:T} = (x_1, \dots, x_T)$ is
$$
R_T(\mathcal{M}; \theta) := \inf_{\widehat G} \sup_{M \in \mathcal{M}} \mathbb{E}_M\bigl[\,|\widehat G(X_{1:T}) - S^*_\theta(M)|\,\bigr],
$$
where the infimum runs over all measurable estimators $\widehat G : \mathbb{R}^T \to \mathbb{R}$ (and $R_T^{\mathrm{ret}}(\mathcal{M}; \theta)$ denotes the same quantity from raw prices $p_{0:T}$).

Define the **regularity class** $\mathcal{M}_{\mathrm{reg}} = \mathcal{M}_{\mathrm{reg}}(\bar r, W_{\min}, \bar W, \mathfrak{m}, \mu, \delta_1, \nu, \kappa_p; \theta)$ of finite positive Borel measures $M$ on $[0, \bar r]$ satisfying:
1. Total mass $M([0, \bar r]) \in [W_{\min}, \bar W]$ ($0 < W_{\min} \le \bar W$);
2. Pre-cut principal root $D_1 = D_1(M) \in [\max(D_{\min}, \bar r) + \mu, 1]$ with $F_M(y; 1) \ge \kappa_p(y - D_1)$ on $[D_1, 1]$ and effective budget $S^*_1(M) \le 1 - \mathfrak{m}$ ($\mu, \kappa_p, \mathfrak{m} > 0$);
3. Post-cut principal root $D_\theta = D_\theta(M)$ satisfies $D_\theta - \delta_1 \ge \max(D_{\min}, \bar r) + \mu$ and $\partial_D F_M(z; \theta) \ge \nu > 0$ for all $z \in (D_\theta - \delta_1, 1)$ ($\delta_1, \nu > 0$).

Set the **global worst-case post-cut root**
$$
D_* := \inf_{M \in \mathcal{M}_{\mathrm{reg}}} D_\theta(M) \in \bigl[\max(D_{\min}, \bar r) + \mu + \delta_1,\ \bar D_\theta\bigr], \qquad \bar D_\theta := 1 - \theta \kappa_-(1) W_{\min} < 1.
$$

---

## 2. Main Theorem: The Global Pooling Frontier Across All 6 Regimes

**Theorem (Global Pooling Frontier Theorem).** *Fix dealer primitives with $\Lambda_0 > 0$ and cut $\theta \in (0, 1)$. Across the six structural regimes of $\mathcal{M}$, the global minimax risk $R_T(\mathcal{M}; \theta)$ obeys the following sharp frontier:*

1. **Regime 1 — Fixed finite $K \ge 1$, positive weights $w_i \ge w_{\min} > 0$ (with OR without memory separation):**
   Let $\mathcal{M}_K \subset \mathcal{M}_{\mathrm{reg}}$ be the class of $K$-atomic measures on $[0, \bar r]$, with or without a pairwise separation constraint $\Delta\eta \ge \eta_0 > 0$. Then
   $$
   c_K\, T^{-1/2} \;\le\; R_T(\mathcal{M}_K; \theta) \;\le\; C_K\, (\log T)^{O(1)}\, T^{-1/2},
   $$
   where $C_K$ depends on $K$ and the regularity constants, **never on the memory spacing $\Delta\eta$**. Thus, whereas composition recovery costs $\Theta((\Delta\eta)^{-(4K-2)})$ observations, estimating the post-cut budget $S^*_\theta$ achieves the parametric rate $T^{-1/2}$ up to logarithms uniformly over all spacings $\Delta\eta \to 0$.

2. **Regime 2 — Fixed $K$ with vanishing weights ($w_{\min} \to 0$):**
   - *(a) Away from poles and folds:* Within $\mathcal{M}_K \cap \mathcal{M}_{\mathrm{reg}}$ (holding $\mu, \nu, \delta_1, \mathfrak{m}, W_{\min}, \bar W$ fixed), $R_T(\mathcal{M}_K; \theta) = \tilde O(T^{-1/2})$ remains **completely independent of $w_{\min} \to 0$** (and even if $W_{\min} \to 0$, $S^*_\theta = \bar a + O(W)$ stays stable). Removing/perturbing a faint group $(w_j, r_j)$ away from poles/folds changes $D_\theta$ and $S^*_\theta$ by $O(w_j/(\nu\mu))$.
   - *(b) Near poles or folds:* If $D_\theta - r_j \to 0$ (e.g. $r_j = D_\theta - c\sqrt{w_j}$ or $D_\theta - w_j$), the Stieltjes contribution $w_j/(D_\theta - r_j)$ scales as $\Omega(1)$ or collapses the principal branch completely while kernel taps shift by $O(w_j)$. Near a fold ($\nu \to 0$), sensitivity amplifies to $O(w_j/\nu)$.
   - *(c) Composition and targeted halts:* Unlike $S^*_\theta$, individual rate recovery blows up as $T \gtrsim w_{\min}^{-2}(\Delta\eta)^{-(4K-2)}$, and groups with $1 - r_j = O(w_j)$ retain $\Omega(1)$ budget contribution $q_j = w_j/(1 - r_j)$ under targeted halts.

3. **Regime 3 — Nonatomic & unrestricted base populations with regularity ($\mathcal{M}_{\mathrm{reg}}$ and $\mathcal{M}_{\mathrm{reg}}^{\mathrm{nonat}}$):**
   Assume $\mathcal{M}_{\mathrm{reg}}$ satisfies the mild Slater condition $D_* = \inf_{M \in \mathrm{int}(\mathcal{M}_{\mathrm{reg}})} D_\theta(M)$ (and likewise for $\mathcal{M}_{\mathrm{reg}}^{\mathrm{nonat}}$, the subclass of purely nonatomic smooth-density measures). Then the **global** minimax rate is
   $$
   c\,(\log T)^{-5}\, T^{-h(D_*)/2} \;\le\; R_T(\mathcal{M}_{\mathrm{reg}}; \theta) \;\le\; C\,(\log T)^5\, T^{-h(D_*)/2}
   $$
   (and the same holds on $\mathcal{M}_{\mathrm{reg}}^{\mathrm{nonat}}$ and for raw prices $p_{0:T}$ up to logarithmic factors).

4. **Regime 4 — Growing group count $K = K_T \to \infty$ (phase transition against $\log T$):**
   Let $\mathcal{M}_{K_T} \subset \mathcal{M}_{\mathrm{reg}}$ allow up to $K_T$ atoms. With $A_0 = (1 + \bar r)/\mu$:
   - *Sub-logarithmic ($K_T = o(\log T)$):* $R_T(\mathcal{M}_{K_T}; \theta) = T^{-1/2 + o(1)}$ (the parametric exponent $-1/2$ persists).
   - *Intermediate logarithmic ($K_T = c \log T$, $0 < c < c_{\mathrm{crit}}$):* Rescaled global Gauss-vs-Gauss-Radau pairs on $[0, \bar r]$ force an exponent degradation $-\frac{1}{2} + 2c \log(\alpha_2/\alpha_1) > -\frac{1}{2}$ (where $\alpha_1 < \alpha_2 < 1$ are the Gauss–Radau moment and Stieltjes decay bases on $[0, \bar r]$).
   - *Super-critical ($K_T \ge c_{\mathrm{crit}} \log T$):* The $K_T$-atomic interpolation envelope crosses $T^{-h(D_*)/2}$ at $c_{\mathrm{upper}} = \frac{1 - h(D_*)}{4\log A_0}$, and Carathéodory discretization of the $O(\log T)$-moment dual LP places Lemma A's extremal pair in $\mathcal{M}_{K_T}$, saturating the minimax rate at $\asymp T^{-h(D_*)/2}$ (up to logs).

5. **Regime 5 — Near-critical memory ($\mu = D_\theta - \bar r \downarrow 0$ or $\bar r \uparrow 1$):**
   For fixed $\bar r \in (0, 1)$, as $\mu \downarrow 0$:
   $$
   \gamma(\bar r + \mu) = \frac{\mu}{\bar r \log(1/\bar r)} + O(\mu^2) \asymp \mu \to 0, \qquad
   h(\bar r + \mu) = C_{\mathrm{ell}}(\bar r)\,\sqrt{\mu} + O(\mu^{3/2}) \asymp \sqrt{\mu} \to 0.
   $$
   As $\bar r \uparrow 1$ along $D_\theta = \bar r + \alpha(1-\bar r)$, $h(D_\theta) \to \frac{2}{\pi}\arccos(1-\alpha)$ and $\gamma(D_\theta) \to \alpha$; whenever $\mu = o(1-\bar r)$ (or $\bar r \uparrow D_\theta$), $h \asymp \sqrt{\mu/(1-\bar r)} \to 0$. At $\mu = 0$, $S_M(D_\theta)$ blows up ($S_M(D_\theta) \ge w_0/\mu \to \infty$) and **no uniform polynomial rate** $T^{-\alpha}$ ($\alpha > 0$) holds: $\liminf_{T\to\infty} T^\alpha R_T(\mathcal{M}_{\mu=0}; \theta) = \infty$.

6. **Regime 6 — Near-critical equilibrium roots / fold & branch transitions ($\nu \to 0$):**
   - *(a) Fold-discontinuity impossibility ($\Omega(1)$ jump with $\mathrm{KL} \to 0$):* Across a fold bifurcation $\partial_D F(D_c; \theta) = 0$ separating an upper branch above $r_2$ from a Schur-stable inter-memory branch $(r_1, r_2)$ (witnessed explicitly by our exact rational Pythagorean fold economy), there exist positive-weight Schur-stable pairs $M_{\pm\varepsilon}$ whose pre-cut $\mathrm{KL}$ divergence satisfies $\mathrm{KL}(P_{M_{+\varepsilon}}^{(T)} \| P_{M_{-\varepsilon}}^{(T)}) = O(T\varepsilon^2) \to 0$ (for $\varepsilon = o(T^{-1/2})$), while $|D_\theta(M_{-\varepsilon}) - D_\theta(M_{+\varepsilon})| \ge \frac{17}{50} > 0$ and $|S^*_\theta(M_{+\varepsilon}) - S^*_\theta(M_{-\varepsilon})| \ge \frac{1}{5} > 0$. Consequently,
     $$
     \liminf_{T \to \infty} R_T(\mathcal{M}_{\mathrm{fold}}; \theta) \;\ge\; c_0 \;>\; 0 \qquad (\text{uniformly inconsistent}).
     $$
   - *(b) Principal-branch convexity guard & pre-cut / branch-ambiguity collapse:* On the principal domain $D > \max(D_{\min}, \bar r)$, strict convexity $F_{DD} > 0$ implies that whenever $D_1(M) > \max(D_{\min}, \bar r)$ exists, $\partial_D F_M(D_\theta; \theta) \ge (1 - \theta)\kappa_-(1) W_{\min} > 0$ automatically for fixed $\theta \in (0, 1)$. Thus $\nu \to 0$ on $(\max(D_{\min}, \bar r), 1]$ occurs only as $\theta \uparrow 1$ (pre-cut fold: $\nu^{-1}$ sensitivity blow-up, Hölder-$1/2$ collapse $\Delta D \asymp \sqrt{\varepsilon}$, and non-existence beyond $\lambda_{\mathrm{crit}}$), as $W_{\min} \to 0$, or under branch-selection ambiguity between $\partial_D F > 0$ and $\partial_D F < 0$.

---

## 3. Complete Proofs Across All 6 Regimes

### 3.1 Proof of Regime 1 (Fixed $K$, With and Without Separation)
**Upper bound ($\tilde O(T^{-1/2})$ independent of $\Delta\eta$):**
1. *Tap and pre-cut root estimation:* From $X_{1:T}$, run OLS on $L = \lceil \frac{\log T}{\log(1/\bar r)} \rceil$ lags (choosing $L$ so $\bar r^L \le T^{-1}$ and $L \ge 2K + 1$). By the sub-exponential Gaussian quadratic-form bound (Paper 1 Supplement Section S-app:proofs, p. 703, setting $u = 3\log T$ so failure probability $\beta_T = O(L^2 T^{-3}) \le T^{-2}$), on an event $\mathcal{E}_T$ of probability $\ge 1 - T^{-2}$,
   $$
   \|\hat\phi_{0:L-1} - \phi_{0:L-1}\|_2 \le C_1 \frac{\log T}{\sqrt{T}}, \qquad |\hat D_1 - D_1| \le |\hat\phi_0 - \phi_0| \le C_1 \frac{\log T}{\sqrt{T}}.
   $$
   Using $(D_1 - r)\Upsilon_{D_1}(r) = D_1 - \bar a$, integrating against $r^m\,dM(r)$ gives the **exact** identity
   $$
   (D_1 - \bar a)\, k_m(M) = D_1\, \tilde k_m - \tilde k_{m+1}, \qquad m = 0, 1, \dots, 2K-1,
   $$
   where $\tilde k_0 = (\phi_0 - a^*)/\kappa^*$ and $\tilde k_j = \phi_j/\kappa^*$ ($j \ge 1$). Since $D_1 - \bar a \ge \mu > 0$ and $\kappa^* = \kappa_-(D_1)/D_1$ is bounded below and Lipschitz on $[\max(D_{\min}, \bar r) + \mu, 1]$, the plug-in moments $\hat k_0, \dots, \hat k_{2K-1}$ satisfy $\max_{m < 2K} |\hat k_m - k_m(M)| \le \delta_T := C_2 (\log T) T^{-1/2}$ on $\mathcal{E}_T$.
2. *Minimum-distance $K$-atomic sieve:* Define $\widehat M$ as any minimizer (or $T^{-1}$-near-minimizer) over $K$-atomic positive measures on $[0, \bar r]$ of mass $\le \bar W$:
   $$
   \widehat M \in \arg\min_{M' \in \mathcal{M}_K([0,\bar r], \bar W)} \max_{0 \le m < 2K} |k_m(M') - \hat k_m|.
   $$
   Because $M$ itself is feasible, $\max_{m < 2K} |k_m(\widehat M) - k_m(M)| \le 2\max_{m < 2K} |\hat k_m - k_m(M)| \le 2\delta_T$ by the triangle inequality.
3. *Spacing-free Newton telescoping bound:* Let $t_0, \dots, t_{m-1} \in [0, \bar r]$ ($m \le 2K$) enumerate the combined support points of $\widehat M$ and $M$. By the exact telescoping identity (`stieltjes_newton_telescope`),
   $$
   \frac{1}{z - r} = \sum_{s=0}^{m-1} \frac{\prod_{j < s}(r - t_j)}{\prod_{j \le s}(z - t_j)} + \frac{\prod_{j < m}(r - t_j)}{(z - r)\prod_{j < m}(z - t_j)},
   $$
   the remainder vanishes at every $r \in \{t_0, \dots, t_{m-1}\}$ even if nodes coalesce! Expanding $\prod_{j < s}(r - t_j) = \sum_{k=0}^s a_{s,k} r^k$ gives $\sum_{k=0}^s |a_{s,k}| \le (1 + \bar r)^s$ (`prod_linear_l1_coeff_bound`), and $z - t_j \ge \mu$ for $z \in [\bar r + \mu, 1]$, yielding (`fixed_K_stieltjes_moment_bound`):
   $$
   \sup_{z \in [\bar r + \mu, 1]} |S_{\widehat M}(z) - S_M(z)| \le C_{\mathrm{int}}(K, \bar r, \mu)\, (2\delta_T), \qquad C_{\mathrm{int}}(K, \bar r, \mu) := \sum_{s=0}^{2K-1} \frac{(1 + \bar r)^s}{\mu^{s+1}}.
   $$
   Notice $C_{\mathrm{int}}(K, \bar r, \mu)$ is **completely free of spacing $\Delta\eta$ and $w_{\min}$**.
4. *Root, budget, and $L^1$ risk assembly:* Applying `global_two_stage_root_localization` and `global_stage2_budget_lipschitz` with clipping $\widehat G_T \in [\bar a, 1]$ and `global_risk_l1_expectation_assembly` (with $\beta_T \le T^{-2}$) yields $\sup_{M \in \mathcal{M}_K} \mathbb{E}_M|\widehat G_T - S^*_\theta(M)| \le C_K (\log T) T^{-1/2}$.

**Lower bound ($\Omega(T^{-1/2})$):**
- With separation ($\Delta\eta \ge \eta_0$): fix $K - 1$ atoms separated by $\eta_0$ and shift one atom's weight by $c T^{-1/2}$, giving $\mathrm{KL}_T = O(1)$ and $\Delta S^*_\theta = \Omega(T^{-1/2})$.
- Without separation ($\Delta\eta \to 0$): for the $K$-point Gauss vs Gauss-Radau pair on $r_c + \Delta\eta[-1, 1]$ (Paper 1 Theorem 5.2 / Theorem 7.3(iii)), $\mathrm{KL}_T \le C T (\Delta\eta)^{4K-2}$ while $\Delta S^*_\theta \ge c (\Delta\eta)^{2K-1}$. Setting $\Delta\eta = c_0 T^{-1/(4K-2)}$ gives $\mathrm{KL}_T \le 1/2$ and exact cancellation (`fixed_K_cancellation_scaling`) $\Delta S^*_\theta \asymp T^{-1/2}$. Le Cam's two-point bound (`two_point_l1_minimax_lower_bound`) yields $R_T(\mathcal{M}_K; \theta) \ge c_K T^{-1/2}$. $\square$

### 3.2 Proof of Regime 2 (Fixed $K$, $w_{\min} \to 0$)
- *(a) Away from poles and folds:* Since $C_{\mathrm{int}}(K, \bar r, \mu)$ and `global_stage2_budget_lipschitz` do not depend on $w_{\min}$, the Regime 1 proof goes through verbatim as $w_{\min} \to 0$ whenever $(W_{\min}, \mu, \nu, \delta_1, \mathfrak{m})$ are held fixed. For any faint group $(w_j, r_j)$ with $r_j \le D_\theta - \mu$, `vanishing_weight_away_vs_pole` gives $|w_j/(D_\theta - r_j)| \le w_j/\mu$, shifting $F$ by $O(w_j)$ and $D_\theta, S^*_\theta$ by $O(w_j/(\nu\mu))$. Even if $W_{\min} \to 0$, $1 - D_\theta = \theta \kappa_-(D_\theta) S_M(D_\theta) = O(W)$ and $S_M(1)/S_M(D_\theta) = 1 - O(W)$, so $S^*_\theta = \bar a + O(W)$ remains $O(W)$-close to $\bar a$ and estimating it by $\hat S^*_\theta$ has error $\tilde O(T^{-1/2})$.
- *(b) Near poles/folds:* If $r_j = D_\theta - w_j$, `vanishing_weight_away_vs_pole` gives $w_j/(D_\theta - r_j) = 1$, pushing $F(D_\theta; \theta)$ up by $\theta\kappa_-(D_\theta) = \Omega(1)$ and collapsing the upper branch (verified in `t2_frontier_results.json`: `min_F_above_r_collapse > 0`), while $k_m$ changes by only $w_j r_j^m \le w_j$. If $r_j = D_\theta - c\sqrt{w_j}$, the root shifts by $\Theta(\sqrt{w_j})$ (`dS_over_sqrt_wj` $= O(1)$).
- *(c) Composition and targeted halts:* Perturbing $r_j$ by $\delta_r$ moves $k_m$ by $O(w_j \delta_r)$, giving $\mathrm{KL}_T = O(T w_j^2 \delta_r^2)$, so rate estimation costs $T \gtrsim w_{\min}^{-2}(\Delta\eta)^{-(4K-2)}$. Under a targeted halt, a faint group with $1 - r_j = c w_j$ has $q_j = w_j/(1 - r_j) = 1/c = \Omega(1)$ budget contribution. $\square$

### 3.3 Proof of Regime 3 (Global Nonatomic Minimax Rate $\asymp T^{-h(D_*)/2}$)
**Global upper bound:**
1. *Uniform Stage-1 pilot:* By Paper 1 Theorem 7.3(iv) (`main_7_3_iv_measure`, valid for arbitrary finite positive Borel measures on $[0, \bar r]$) with the sub-exponential Gaussian quadratic-form tail (`u = 3 log T`, failure probability $\beta_T \le T^{-2}$, cost $(\log T)^{O(1)}$), on an event $\mathcal{E}_T$ of probability $\ge 1 - T^{-2}$ every $M \in \mathcal{M}_{\mathrm{reg}}$ satisfies $|\hat D^{(1)} - D_\theta(M)| \le \tau_T/2$ with $\tau_T = C_1 (\log T)^4 T^{-\gamma(\bar r+\mu)/2}$ and $\|\hat k_{0:L-1} - k_{0:L-1}(M)\|_2 \le \delta_T = C_2 (\log T) T^{-1/2}$ (or $(\log T)^\vartheta T^{-1/2}$ from raw returns).
2. *Uniform Stage-2 Lemma-B approximation:* All roots $D_\theta(M)$ ($M \in \mathcal{M}_{\mathrm{reg}}$) lie in the fixed compact set $[D_*, \bar D_\theta] \subset K_\theta := [\max(D_{\min}, \bar r) + \mu,\ (1 + \bar D_\theta)/2] \subset (\bar r, 1)$. On $\mathcal{E}_T$, the Stage-1 search window $W_T = [\hat D^{(1)} - \tau_T, \hat D^{(1)} + \tau_T]$ lies in $K_\theta$ for all $T \ge T_0$, where $T_0$ depends only on the class bounds. Applying Paper 1 Lemma B on the fixed compact set $K_\theta$ (single constant $C_B$) gives
   $$
   \sup_{z \in W_T} |\hat S_M(z) - S_M(z)| \le C_3 (\log T)^5 T^{-h(z)/2} \le C_4 (\log T)^5 T^{-h(D_\theta(M))/2} \le C_4 (\log T)^5 T^{-h(D_*)/2},
   $$
   using $|z - D_\theta(M)| \le 2\tau_T$ and Lipschitz continuity of $h$ on $K_\theta$ (so $T^{-h(z)/2} \le e^{O(\tau_T \log T)} T^{-h(D_\theta)/2}$).
3. *Deterministic assembly & $L^1$ expectation:* Applying `global_two_stage_root_localization`, `global_stage2_budget_lipschitz`, clipping $\widehat G_T \in [\bar a, 1]$, and `global_risk_l1_expectation_assembly` with $\beta_T \le T^{-2} \ll T^{-h(D_*)/2}$ gives $\sup_{M \in \mathcal{M}_{\mathrm{reg}}} \mathbb{E}_M|\widehat G_T - S^*_\theta(M)| \le C (\log T)^5 T^{-h(D_*)/2}$.

**Global lower bound (including purely nonatomic base populations):**
1. Fix $\varepsilon_0 > 0$ small and choose $M_0 \in \mathrm{int}(\mathcal{M}_{\mathrm{reg}})$ (or $M_0 \in \mathrm{int}(\mathcal{M}_{\mathrm{reg}}^{\mathrm{nonat}})$ with smooth positive density on $[0, \bar r]$) such that $h(D_\theta(M_0)) \le h(D_*) + 2/\log T$ (possible by Slater continuity of $D_\theta$ and $h$, or for any fixed $\eta > 0$ with $D_\theta(M_0) \le D_* + \eta$ and then letting $\eta \downarrow 0$; with Slater slack $\alpha_T = (\log T)^{-2}$, $M_0$ has margin slack $\ge c (\log T)^{-2} \gg B_T = (\log T)^{-4}$).
2. Let $z_0 = D_\theta(M_0)$, $B_T = (\log T)^{-4}$, $\delta_T = c_0 T^{-1/2}$. By Lemma A and finite-moment duality, take the discrete signed measure $\chi_{\mathrm{raw}}$ on $(0, \bar r]$ with $|\chi_{\mathrm{raw}}| \le B_T$, $\|k(\chi_{\mathrm{raw}})\|_2 \le \delta_T$, and $G_{\chi_{\mathrm{raw}}}(z_0) \ge c_A B_T^{1 - h(z_0)} (\delta_T / \sqrt{\log(B_T/\delta_T)})^{h(z_0)}$.
3. *Smoothing for nonatomic populations:* Convolve $\chi_{\mathrm{raw}}$ with a $C^\infty$ mollifier $\varphi_{\sigma_T}$ of width $\sigma_T = T^{-2}$ (shifted strictly inside $(0, \bar r]$), and subtract $c_- \phi_{r_-} + c_+ \phi_{r_+}$ supported near two fixed interior points $0 < r_- < \varrho_0 < r_+ < \bar r$ so that $k_0(\chi^{\mathrm{sm}}) = k_1(\chi^{\mathrm{sm}}) = 0$ identically. Because $\sigma_T = T^{-2}$, mollification perturbs $\|k\|_2$ by $O(B_T T^{-2}) \ll \delta_T$ and $G_\chi(z_0)$ by $O(B_T T^{-2}/\mu^2) \ll T^{-1/2}$.
4. Set $\tilde M_\pm := (1 - \lambda)\tilde M_0 + \zeta^{\mathrm{sm}} + \chi_\pm^{\mathrm{sm}}$ and $M_\pm := \frac{D_1 - r}{D_1 - \bar a} \tilde M_\pm$. Both $M_\pm$ are purely nonatomic ($C^\infty$-density), preserve $D_1(M_0)$ and $M_0([0, \bar r])$ identically, lie within TV distance $O(B_T) = O((\log T)^{-4})$ of $M_0$ (hence lie in $\mathcal{M}_{\mathrm{reg}}^{\mathrm{nonat}}$ with **exact unhalved** margins for large $T$), have $\mathrm{KL}_T \le C T \delta_T^2 \le 1/2$ (so $\mathrm{TV}_T \le \frac{1}{2}$ by Pinsker), and satisfy $|S^*_\theta(M_+) - S^*_\theta(M_-)| \ge c (\log T)^{-5} T^{-h(D_*)/2}$. Applying `two_point_l1_minimax_lower_bound` completes the proof. $\square$

### 3.4 Proof of Regime 4 (Growing $K = K_T \to \infty$ Phase Transition)
- *Sub-logarithmic ($K_T = o(\log T)$):* By `growing_K_sublog_rate`, $C_{\mathrm{int}}(K_T, \bar r, \mu) \le (1 + \bar r - \mu)^{-1} A_0^{2K_T}$ where $A_0 = (1 + \bar r)/\mu$. Hence $C_{\mathrm{int}}(K_T, \bar r, \mu) T^{-1/2} \le (1 + \bar r - \mu)^{-1} T^{-(1/2 - 2(K_T/\log T)\log A_0)} = T^{-1/2 + o(1)}$, while the fixed-$K$ lower bound remains $\Omega(T^{-1/2})$.
- *Intermediate ($K_T = c \log T$, $0 < c < c_{\mathrm{crit}}$):* Let $\mu_G^{(K_T)}, \mu_R^{(K_T)}$ be the $K_T$-point Gauss-Legendre and Gauss-Radau measures on $[0, \bar r]$. Their difference $\chi_{\mathrm{GR}}^{(K_T)}$ matches moments $0, \dots, 2K_T - 2$, giving $\|k(\chi_{\mathrm{GR}}^{(K_T)})\|_2 \asymp \alpha_1^{2K_T}$ and $|G_{\chi_{\mathrm{GR}}^{(K_T)}}(z)| \asymp \alpha_2^{2K_T}$ with $0 < \alpha_1 < \alpha_2 < 1$ (verified in `t2_frontier_results.json` at $\bar r = 0.7, z = 0.85$: $\alpha_1 \approx 0.2865$, $\alpha_2 \approx 0.4085$). Choosing amplitude $B_T = T^{-1/2} \alpha_1^{-2K_T} = T^{-(1/2 - 2c\log(1/\alpha_1))} \ll 1$ (valid for $c < \frac{1}{4\log(1/\alpha_1)}$) yields $\|k(B_T\chi_{\mathrm{GR}}^{(K_T)})\|_2 \asymp T^{-1/2}$ ($\mathrm{KL}_T = O(1)$) and $\Delta S^*_\theta \asymp B_T \alpha_2^{2K_T} = T^{-(1/2 - 2c\log(\alpha_2/\alpha_1))}$, strictly degrading the exponent above $-1/2$ linearly in $c$.
- *Super-critical ($K_T \ge c_{\mathrm{crit}} \log T$):* At $c_{\mathrm{upper}} = \frac{1 - h(D_*)}{4\log A_0}$, `growing_K_crossover_threshold` shows $A_0^{2K_T} T^{-1/2} \ge T^{-h(D_*)/2}$, so the global Lemma-B upper bound $(\log T)^5 T^{-h(D_*)/2}$ dominates. On the lower-bound side, in the finite-moment dual LP $\max \{G_\chi(z_0) : |\chi| \le B_T, \sum_{m < M_T} k_m(\chi)^2 \le \delta_T^2/2\}$ with $M_T = \lceil \frac{\log(2B_T/\delta_T)}{\log(1/\bar r)} \rceil = O(\log T)$ (so tail $\sum_{m \ge M_T} k_m^2 \le \delta_T^2/2$), Carathéodory's theorem guarantees an extreme-point solution $\chi_{\mathrm{raw}}$ with at most $M_T + 2$ atoms, placing $M_\pm$ inside $\mathcal{M}_{K_T}$ once $K_T \ge c_{\mathrm{crit}}\log T$ and saturating the lower bound at $T^{-h(D_*)/2}(\log T)^{-5}$. $\square$

### 3.5 Proof of Regime 5 (Near-Critical Memory Collapse)
- *Linear collapse of $\gamma(\bar r + \mu)$:* Direct inequalities $\frac{\mu}{\bar r + \mu} \le \log(1 + \mu/\bar r) \le \frac{\mu}{\bar r}$ give `truncGamma_collapse_bounds`: $\frac{\mu}{(\bar r + \mu)\log(1/\bar r)} \le \gamma(\bar r + \mu) \le \frac{\mu}{\bar r \log(1/\bar r)}$.
- *Square-root collapse of $h(\bar r + \mu)$:* Using Paper 1's elliptic formula (`elliptic_param_identities`, `ellipticX_gap_linear_bounds`), $w(\bar r) = a_0$, $x(\bar r) = A_0 = 2/\bar r$, and $A_0 - x(\bar r + \mu) = c_1(\bar r)\mu + O(\mu^2)$ with $c_1(\bar r) = \frac{(1-a_0^2)^2}{a_0^2(1-a_0\bar r)^2} > 0$. On $(x, A_0)$, $(t^2-4)(A_0+t)$ is uniformly bounded above and below by positive constants for $\mu \in (0, (1-\bar r)/2]$, so $\int_x^{A_0} [(t^2-4)(A_0^2-t^2)]^{-1/2}\,dt \asymp \int_x^{A_0} (A_0 - t)^{-1/2}\,dt = 2\sqrt{A_0 - x} \asymp \sqrt{\mu}$ (`near_critical_elliptic_sqrt_collapse`), giving exact asymptotic $h(\bar r + \mu) \sim C_{\mathrm{ell}}(\bar r)\sqrt{\mu}$.
- *$\bar r \uparrow 1$ limit:* With $\varepsilon = 1 - \bar r \downarrow 0$ and $z = \bar r + \alpha\varepsilon$, $A_0 - 2 = 2\varepsilon + O(\varepsilon^2)$, $w = 1 - (1-\alpha)\sqrt{2\varepsilon} + O(\varepsilon)$, $x = 2 + 2(1-\alpha)^2\varepsilon + O(\varepsilon^{3/2})$, and $\int_2^{A_0} [(t^2-4)(A_0^2-t^2)]^{-1/2}\,dt \to \frac{\pi}{4}$, yielding $h \to \frac{2}{\pi}\arccos(1-\alpha)$ (hence $\sqrt{\mu/(1-\bar r)}$ collapse when $\mu = o(1-\bar r)$).
- *$\mu = 0$ breakdown:* By `stieltjes_pole_blowup` and `vanishing_root_gap_no_polynomial_rate`, for any $\alpha > 0$ choosing a member with $h(D_\theta) < 2\alpha$ forces $R_T \ge c (\log T)^{-5} T^{-h/2} \gg T^{-\alpha}$, and allowing $D_\theta - r_j = O(w_j) \to 0$ yields $R_T \ge c_0 > 0$. $\square$

### 3.6 Proof of Regime 6 (Fold Discontinuity & Branch Transitions)
- *Exact rational Pythagorean fold witness:* Fix $\bar a = 1/20$, $A = 2/5$, $\sigma_F = 1$, $\sigma_\xi = 1/2$ ($D_{\min} = 9/20$, $\Lambda_0 = 297/400 > 0$), $\theta = 1/2$, $r_1 = 11/20$, $r_2 = 4/5$, $D_c = 9/10$, $w_1 = 49/10125$, $w_2 = 436/10125$. Because $D_c - \bar a = 17/20$ and $2A\sigma_F\sigma_\xi = 8/20$ form an $(8, 15, 17)$ Pythagorean triple, $\kappa_-(D_c) = 9/20$ and $\kappa_-'(D_c) = -1/10$ are exact rationals, giving (`fold_witness_eq_zero`, `fold_witness_deriv_zero`):
  $$
  F_{M_0}(D_c; \theta) = 0, \qquad \partial_D F_{M_0}(D_c; \theta) = 0, \qquad \partial_D^2 F_{M_0}(D_c; \theta) = \frac{282736}{14175} > 0.
  $$
  By `kappaLow_decreasing_and_deriv_increasing`, $\partial_D F_{M_0}(\cdot\,;\theta)$ is strictly increasing on $(r_2, 1]$, so $F_{M_0}(D; \theta) \ge 0$ everywhere on $(r_2, 1]$ (`fold_witness_nonneg_above_r2`).
- *$\Omega(1)$ jump with $\mathrm{KL}_T = O(T\varepsilon^2) \to 0$:* Perturb $w_1 \mapsto w_1 \pm \varepsilon$ for any $\varepsilon \in (0, 49/20250)$ (`fold_perturbation_omega1_jump`). Both $M_{\pm\varepsilon}$ have pre-cut Schur-stable roots $D_1 \in (r_1, r_2)$ ($\approx 0.5549$, spectral radius $\approx 0.9059 < 1$) varying smoothly by $O(\varepsilon)$, with pre-cut kernel difference $2\varepsilon r_1^m$ (`KL_T / (T\varepsilon^2) ≈ 63.46`). Yet post-cut, $M_{-\varepsilon}$ retains a largest root $D_\theta^- \in (9/10, 1)$, whereas $M_{+\varepsilon}$ has $F_{M_{+\varepsilon}}(D; \theta) > 0$ on ALL of $(4/5, 1]$ and jumps down to $D_\theta^+ \in (11/20, 14/25)$, yielding $D_\theta^- - D_\theta^+ > \frac{17}{50}$ and $S^*_\theta(M_{+\varepsilon}) - S^*_\theta(M_{-\varepsilon}) > \frac{1}{5}$. Taking $\varepsilon = T^{-1}$ gives $\mathrm{KL}_T = O(T^{-1}) \to 0$, so `two_point_l1_minimax_lower_bound` forces $\liminf_{T\to\infty} R_T(\mathcal{M}_{\mathrm{fold}}; \theta) \ge \frac{1}{20} > 0$.
- *Principal-branch convexity guard:* On $(\max(D_{\min}, \bar r), 1]$, $F''(\cdot\,;\theta) > 0$ unconditionally, so if $D_1(M) > \max(D_{\min}, \bar r)$ exists, $F_M(D_1; \theta) = (\theta - 1)\kappa_-(D_1)S_M(D_1) < 0$ implies $\partial_D F_M(D_\theta; \theta) \ge (1 - \theta)\kappa_-(1)W_{\min} > 0$ for fixed $\theta \in (0, 1)$. Near-fold sensitivity blow-up ($\nu \to 0$) on the principal branch above $\bar r$ therefore occurs only as $\theta \uparrow 1$ (pre-cut fold: $\Delta D \asymp \sqrt{\varepsilon}$), $W_{\min} \to 0$, or under branch ambiguity ($\partial_D F < 0$ vs $> 0$). $\square$

---

## 4. Machine-Checked vs. Paper-Proof Scope Boundary

| Component | Machine-Checked in Lean 4 (`PublicationRevision98_T2GlobalFrontier.lean`) | Paper Proof / Python Verification (`verify_t2_frontier.py`) |
|:--|:--|:--|
| **Regime 1 (Fixed $K$)** | `stieltjes_newton_telescope`, `prod_linear_l1_coeff_bound`, `fixed_K_stieltjes_moment_bound` (spacing-free $C_{\mathrm{int}}(K, b, \mu)$ bound even for coalescing nodes), `fixed_K_cancellation_scaling` | Gaussian AR($\infty$) OLS tap concentration ($\beta_T = T^{-2}$), minimum-distance sieve feasibility |
| **Regime 2 ($w_{\min} \to 0$)** | `vanishing_weight_away_vs_pole` ($O(w_j/\mu)$ away vs $1$ at pole), `fixed_K_stieltjes_moment_bound` (independent of $w_{\min}$) | Targeted halt $q_j = w_j/(1-r_j)$ scaling, rate Fisher information $w_j^2$, numerical collapse verification |
| **Regime 3 (Global Nonatomic)** | `kappaLow_eq_rat`, `kappaLow_pos_and_le`, `global_two_stage_root_localization`, `global_stage2_budget_lipschitz`, `global_risk_l1_expectation_assembly` | Uniform Stage-1 Borel measure rate (`PublicationRevision93.main_7_3_iv_measure`), Lemma A/B conformal bounds, $T^{-2}$ smooth mollification for nonatomic $M_\pm^{\mathrm{nonat}}$ |
| **Regime 4 (Growing $K_T$)** | `growing_K_sublog_rate`, `growing_K_crossover_threshold` | Gauss-vs-Radau decay bases $(\alpha_1, \alpha_2)$ on $[0, \bar r]$, Carathéodory $M_T$-atom discretization of Lemma A LP |
| **Regime 5 ($\mu \downarrow 0, \bar r \uparrow 1$)** | `truncGamma_collapse_bounds`, `elliptic_param_identities`, `ellipticX_gap_linear_bounds`, `integral_inv_sqrt_sub`, `integral_inv_sqrt_sub_eq_sqrt`, `near_critical_elliptic_sqrt_collapse` ($c_1\sqrt{\mu} \le h_{\mathrm{ell}} \le c_2\sqrt{\mu}$), `stieltjes_pole_blowup`, `vanishing_root_gap_no_polynomial_rate` | Exact asymptotic constant $C_{\mathrm{ell}}(\bar r)$ convergence (`1e-5` ratio $= 1.000000$), $\bar r \uparrow 1$ limit $\frac{2}{\pi}\arccos(1-\alpha)$ |
| **Regime 6 (Fold $\nu \to 0$)** | `fold_kappa_exact_values`, `fold_witness_eq_zero`, `hasDerivAt_kappaLow`, `hasDerivAt_stieltjesSum`, `hasDerivAt_foldF`, `foldFDeriv_at_Dc`, `fold_witness_deriv_zero`, `kappaLow_decreasing_and_deriv_increasing`, `fold_witness_nonneg_above_r2`, `fold_perturbation_omega1_jump` (all $\varepsilon \in (0, 49/20250)$), `two_point_l1_minimax_lower_bound` | Exact Toeplitz Gaussian $\mathrm{KL}_T/(T\varepsilon^2) \approx 63.46$, Schur spectral radius $\rho < 0.91$, principal-branch convexity guard $\nu \ge (1-\theta)\kappa_-(1)W_{\min}$ |
