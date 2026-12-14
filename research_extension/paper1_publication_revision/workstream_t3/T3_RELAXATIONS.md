# Workstream T3: Relaxing the Strongest Economic Restrictions of Paper 1

**Paper:** *"When Can Prices Guide Trading Restrictions?"*  
**Scope:** Five priority-ordered structural relaxations extending Technical Appendix Sections **T15** (`appendix_T15_1_*`, endogenous policy-responsive rules), **T16** (`appendix_T16_1_*`, class-specific impact $\kappa_i \neq \kappa$), **T21** (`appendix_T21_1_*`, unknown dealer primitives), and Main Theorem `n:eqcut`, while preserving and sharpening Paper 1's central **aggregate-vs-composition** boundary.

**Verification Artifacts:**
- Lean 4 formalization: [`PublicationRevision99_T3Relaxations.lean`](file:///Users/pratik_n/Downloads/Machine_Markets_Master_Release/research_extension/paper1_publication_revision/PublicationRevision99_T3Relaxations.lean) (2,123 lines; namespace `Paper1Revision99`, 37 public theorems + 1 private helper)
- Axiom audit: [`PublicationRevision99_T3RelaxationsAxioms.lean`](file:///Users/pratik_n/Downloads/Machine_Markets_Master_Release/research_extension/paper1_publication_revision/PublicationRevision99_T3RelaxationsAxioms.lean) (48 lines; verifies all 37 public theorems depend solely on `[propext, Classical.choice, Quot.sound]`)
- Symbolic & high-precision numerical verification: [`verify_t3_relaxations.py`](file:///Users/pratik_n/Downloads/Machine_Markets_Master_Release/research_extension/paper1_publication_revision/workstream_t3/verify_t3_relaxations.py) and [`t3_relaxations_results.json`](file:///Users/pratik_n/Downloads/Machine_Markets_Master_Release/research_extension/paper1_publication_revision/workstream_t3/t3_relaxations_results.json)

---

## Executive Synthesis: Baseline vs. Extensions

| Priority | Baseline Already Proved in Paper 1 (T15 / T16 / T21) | Workstream T3 Extension | Central Aggregate-vs-Composition Boundary |
|---|---|---|---|
| **1. Heterogeneous Impact ($\kappa_i \neq \kappa$)** | **T16.1(i)–(vi)** (`appendix_T16_1_*` in `PublicationRevision95d9.lean`): under fixed impacts $\kappa_i$, prices depend only on the signed impact-weighted measure $\check{M}$, uniform cuts give $a + \theta(\check{S} - a)$, halts shift by $-\kappa_d q_d$, and $\check{S} < 1$ is necessary (not sufficient) for stationarity. | Endogenous/policy-induced impact repricing ($\kappa'_i = \lambda \kappa_i$, $\kappa'_i = \lambda \kappa_i + \delta$, and dealer-equilibrium $\kappa_i(D) = e_i \kappa_-(D)$ vs $\kappa_-(D) + c_i$), uniform flow caps, and exact necessary-and-sufficient weighted-survival condition. | **$\check{M}$-sufficiency survives if and only if repricing is proportional** ($\mu_i = \bar{\mu}$ across all classes). Additive repricing, uniform flow caps, and non-proportional dealer repricing break $\check{M}$-sufficiency by $\Omega(\Delta\kappa)$, creating identical pre-cut price laws at every lag $m \in \mathbb{N}$ with divergent post-cut budgets. |
| **2. Misspecified Dealer Knowledge of $S_M$** | **T21.1(i)–(iii)** (`appendix_T21_1_*` in `PublicationRevision95d16.lean`, `95g3.lean`, `95g5.lean`): rational dealers know $S_M$, while the outside observer does not know $(\bar{a}, A, \sigma_F, \sigma_\xi)$; compatibility reduces to $(\bar{a}, \varrho)$. | Relaxes rational-dealer knowledge of $S_M$: dealers solve $D - 1 + \theta \kappa_-(D) \hat{S}(D) = 0$ while true traders obey $M$. Derives exact closed-loop recursion, exact realized budget $S^*_{\theta,\mathrm{real}}$, $O(\varepsilon_S)$ root & budget bounds, consistency-vs-bias boundary, and structural bias floor. | Under consistent estimation ($\varepsilon_{\mathrm{mis}} = 0$, $\varepsilon_{\mathrm{est}}(T) \to 0$), realized error vanishes at the estimation rate; under persistent misspecification ($\delta \neq 0$), a non-vanishing bias floor $\Omega(|\delta|)$ persists even at $T = \infty$. |
| **3. Bounded Endogenous Retained-Rule Responses** | **T15.1(i)–(v)** (`appendix_T15_1_*` in `PublicationRevision95d7.lean`): unbounded CARA elasticity $b_i \in (0, \infty)$ leaves any retention vector $\phi \in (0, 1)^K$ consistent with pre-policy observables (partial vs self-consistent readings), while $b_i \to \infty$ recovers rigid rules. | Quantitative **bounded-response** regime ($\|\Delta M\|_{\mathrm{TV}} \le \varepsilon_{\mathrm{TV}}$ and memory shifts $|\Delta r_i| \le \varepsilon_r$): unified Stieltjes perturbation bound, fixed-impact & pilot-difference bounds, dealer-equilibrium root & budget bounds, zero-KL Le Cam lower bound, risk sandwich $\asymp \psi(T) + \varepsilon_{\mathrm{end}}$, and survival radius across a ceiling margin. | Sharp **survival-vs-breakdown dichotomy**: when $\varepsilon_{\mathrm{end}} < m_{\mathrm{ceil}} / C_{\mathrm{end}}$, safety survives without identifying elasticities; beyond $m_{\mathrm{ceil}} / C_{\mathrm{end}}$, a zero-KL pair sharing identical pre-cut laws breaches the ceiling even at $T = \infty$. |
| **4. Multiple-Root Regions & Branch Switching** | Main Theorem `n:eqcut` and **T21.1(iii)** (`95g3.lean`) establish strict convexity of $F(\cdot; \theta)$ on $(D_*, 1]$ and select the principal (largest) root; `solver_*` certificates in `95f20`/`95f26` check specific two-root rows. | Complete global root trichotomy (0, 1 fold, or 2 roots $x_- < x_v < x_+$), opposite-slope proof ($F'(x_-) < 0 < F'(x_+)$), convexity & curvature jump-size bounds $2\sqrt{2|m|/c_{\max}} \le x_+ - x_- \le 2\sqrt{2|m|/c_{\min}}$, low-load single-root elimination, opposite comparative statics on the two branches, and exact rational Pythagorean witness. | Two economies can share **identical dealer primitives and the exact same pre-cut root** $D_0 = 4/5$ ($\kappa_-(D_0) = 8/15$, $S_M(D_0) = 3/8$) yet sit on opposite branches ($F'_1(D_0) = +5/12$ vs $F'_2(D_0) = -5/4$), reversing the sign of a uniform cut's effect on $D_\theta$ and $S^*_\theta$. |
| **5. Zero / Vanishing Weights ($w_j \to 0$)** | Main Theorem `n:eqcut` imposes a uniform positive lower bound $W_{\min} > 0$ on group weights and separation $\mu > 0$ from poles; **T21.1(ii)** notes spacing-free persistence bounds degrade as rates approach $0$. | Relaxes $W_{\min} > 0$: $O(w_j / (D_{\mathrm{lo}} - r_j))$ stability away from folds and poles, automatic pole separation for tightening cuts ($0 < \theta < 1$), near-pole Stieltjes spikes ($w_j = c\varepsilon, r_j = D_0 - \varepsilon$), catastrophic root disappearance from an arbitrarily faint group, and fixed-$K$ collapse ($K+1 \to K$) with $O(w_j^2)$ squared $\ell^2$ tap norm. | Uniform cuts on the principal branch enjoy **automatic pole separation** ($D_\theta > D_1 > r_j$). Conversely, expanding rules ($\theta > 1$) or near-pole vanishing groups ($w_j = c\varepsilon \to 0$) create $\Theta(1)$ Stieltjes spikes that destroy equilibrium, while fixed-$K$ identification collapses as $T_{\min} \sim \Omega(w_j^{-2})$. |

---

## Detailed Extensions, Theorems, Counterexamples, and Proofs

### Priority 1: Heterogeneous Impact ($\kappa_i \neq \kappa$)

**Baseline in Paper 1 (T16):** Proposition T16.1 (`appendix_T16_1_i_*`–`vi_*` in `PublicationRevision95d9.lean`) proves that with exogenous heterogeneous impacts $\kappa_i \in \mathbb{R}$, prices depend on the classes solely through the impact-weighted signed measure $\check{M} = \sum_i \kappa_i w_i \delta_{r_i}$ (kernel taps $\check{k}_m = \sum_i \kappa_i w_i r_i^m$, budget $\check{S} = a + \sum_i \kappa_i q_i$). A uniform cut $\theta$ preserves $\check{M}$-sufficiency if impacts remain fixed (`appendix_T16_1_iii`), whereas targeted halts depend on individual $\kappa_i q_i$ (`appendix_T16_1_iv`, `appendix_T16_1_v`).

**What T3 Adds:** T3 characterizes the **exact boundary** where $\check{M}$-sufficiency survives vs. fails once cuts, caps, or dealer repricing alter impacts or flows non-proportionally:

1. **Proportional Repricing Sufficiency** (`proportional_repricing_sufficient`, lines 107–124):
   Under a uniform flow cut $\theta$ and common proportional impact repricing $\kappa'_i = \lambda \kappa_i$, every impact-weighted kernel tap scales uniformly, $\check{k}'_m = (\theta \lambda)\check{k}_m$ for all $m \in \mathbb{N}$, and the post-cut budget depends on the population solely through the pre-cut budget:
   $$\check{S}' = a' + (\theta\lambda)(\check{S} - a).$$

2. **Exact Necessary-and-Sufficient Weighted-Survival Characterization** (`weighted_survival_iff_constant_multiplier`, lines 130–167):
   For any class multipliers $\mu : \mathrm{Fin}\,K \to \mathbb{R}$ and scalar $\bar{\mu} \in \mathbb{R}$,
   $$\Big(\forall \check{q} \in \mathbb{R}_{>0}^K,\; \sum_{i=1}^K \mu_i \check{q}_i = \bar{\mu}\sum_{i=1}^K \check{q}_i\Big) \iff (\forall i,\; \mu_i = \bar{\mu}).$$
   *Proof idea:* Necessity tests $\check{q}_1 = \mathbf{1}$ against $\check{q}_2 = \mathbf{1} + e_i$; subtracting yields $\mu_i = \bar{\mu}$. Thus $\check{M}$-sufficiency survives **if and only if** the policy multiplier is identical across all classes.

3. **Exact Additive-Repricing Error Identity & $O(\Delta\kappa / \bar{\kappa})$ Dispersion Bound** (`additive_repricing_error_identity`, lines 172–188; `additive_repricing_bias_bound`, lines 193–223):
   When a uniform cut $\theta$ induces additive dealer repricing $\kappa'_i = \lambda \kappa_i + \delta$, the gap between the true post-cut budget and the homogeneous-impact proxy at reference $\bar{\kappa} \in [\kappa_{\min}, \kappa_{\max}]$ is **exact**:
   $$\check{S}_{\mathrm{true}} - \Big(a' + \theta\Big(\lambda + \frac{\delta}{\bar{\kappa}}\Big)(\check{S} - a)\Big) = \theta\delta \sum_{i=1}^K (\kappa_i q_i)\,\frac{\bar{\kappa} - \kappa_i}{\bar{\kappa}\kappa_i}.$$
   With $0 < \kappa_{\min} \le \kappa_i \le \kappa_{\max}$ and $\kappa_i q_i \ge 0$, triangle inequality gives the sharp dispersion bound:
   $$\left|\check{S}_{\mathrm{true}} - \check{S}_{\mathrm{hom}}\right| \le |\theta|\,|\delta|\,\Big(\sum_{i=1}^K \kappa_i q_i\Big)\,\frac{\kappa_{\max} - \kappa_{\min}}{\bar{\kappa}\kappa_{\min}} = O\!\left(\frac{\Delta\kappa}{\bar{\kappa}}\right).$$

4. **Explicit Aggregation-Failure Counterexamples (Identical Pre-Cut Price Laws at Every Lag $m \in \mathbb{N}$):**
   - **Counterexample 1A — Swapped Additive Repricing** (`counterexample_1A_swapped_repricing`, lines 230–255): Two economies with distinct memory rates $(r_1, r_2)$ and swapped impacts $(\kappa_{\min}, \kappa_{\max})$ vs $(\kappa_{\max}, \kappa_{\min})$ share identical $\check{k}_m$ for **all** $m \in \mathbb{N}$, yet diverge under uniform cut $\theta$ + additive repricing $\delta$ by
     $$\Delta\check{S}_{1\mathrm{A}} = \frac{\theta\delta(\check{q}_1 - \check{q}_2)(\kappa_{\max} - \kappa_{\min})}{\kappa_{\min}\kappa_{\max}}.$$
     *Verified numerics (`t3_relaxations_results.json`):* At $r=(0.3,0.7)$, $\check{q}=(0.30, 0.10)$, $\kappa=(0.5,1.5)$, $\theta=0.5$, $\delta=-0.2$: max kernel discrepancy across lags $0\dots 50$ is $8.35\times 10^{-53}$, $\check{S}_1 = 0.433333$, $\check{S}_2 = 0.46$, exact gap $= 0.026667 = \frac{2}{75}$ (within bias upper bound $0.08$).
   - **Counterexample 1B — Uniform Flow Cap** (`counterexample_1B_uniform_cap`, lines 262–290): Comparing homogeneous $(\kappa_{\max}, \kappa_{\max})$ vs heterogeneous $(\kappa_{\min}, \kappa_{\max})$ with identical $\check{q}_i = \check{q}$ and identical kernels at every lag $m \in \mathbb{N}$, imposing the uniform flow cap $\bar{q} = \check{q}/\kappa_{\max}$ leaves Economy 1 untouched while capping class 1 in Economy 2, yielding exact budget gap
     $$\Delta\check{S}_{1\mathrm{B}} = \check{q}\,\frac{\kappa_{\max} - \kappa_{\min}}{\kappa_{\max}}.$$
     *Verified numerics:* At $\check{q}=0.2$, $\kappa_{\min}=0.5$, $\kappa_{\max}=1.5$, gap $= 0.133333$.
   - **Counterexample 1C — Endogenous Dealer Repricing** (`counterexample_1C_proportional_eq_invariance`, lines 294–302; `counterexample_1C_nonprop_eq_divergence`, lines 310–353):
     - Under proportional dealer routing $\kappa_i(D) = e_i \kappa_-(D)$, $\sum_i e_i \kappa_-(D) w_i / (D - r_i) = \frac{\kappa_-(D)}{\kappa_-(D_0)} S_{\check{M}}(D)$, so $D_\theta$ is **invariant** to $e$ (numerical diff $= 0.0$).
     - Under non-proportional additive impact $\kappa_i(D) = \kappa_-(D) + c_i$ with swapped $(0, \Delta\kappa)$ vs $(\Delta\kappa, 0)$, both economies have identical pre-cut kernels at every lag $m \in \mathbb{N}$ and identical pre-cut root $D_0$, yet at any $D \neq D_0$ their post-cut equilibrium equations diverge by
       $$\frac{\theta(\kappa_-(D) - \kappa_-(D_0))\big(\check{w}_1/(D - r_1) - \check{w}_2/(D - r_2)\big)\Delta\kappa}{\kappa_-(D_0)(\kappa_-(D_0) + \Delta\kappa)}.$$
     *Verified numerics:* Across $\Delta\kappa \in \{0.05, 0.10, 0.20, 0.40, 0.80\}$ at $D_0=0.8$, $\theta=0.5$, budget gap rises monotonically from $0.0005316$ to $0.0036295$ (at $\Delta\kappa = 0.40$: $D_{\theta,E1} = 0.929102$, $D_{\theta,E2} = 0.926520$, budget gap $= 0.0026145$).

---

### Priority 2: Misspecified / Estimated Dealer Knowledge of $S_M$

**Baseline in Paper 1 (T21 & Main Theorem `n:eqcut`):** Dealers are assumed to know the true Stieltjes transform $S_M(D)$ exactly when solving $D - 1 + \theta \kappa_-(D) S_M(D) = 0$; T21.1 (`appendix_T21_1_*` in `PublicationRevision95d16.lean`, `95g3.lean`) varies only the *observer's* knowledge of dealer primitives $(\bar{a}, A, \sigma_F, \sigma_\xi)$.

**What T3 Adds:** Dealers solve $D - 1 + \theta \kappa_-(D)\hat{S}(D) = 0$ (producing $(\hat{\kappa}, \hat{D}_\theta)$), while **true** traders obey $M$ ($u_{i,t+1} = r_i u_{i,t} + \theta w_i x_t$):

1. **Slope Lower Bound & Root Perturbation** (`slope_lower_bound_of_deriv`, lines 362–378; `misspecified_root_perturbation`, lines 382–418; `misspecified_root_exists`, lines 422–461):
   If $F(D) = D - 1 + \theta \kappa(D) S_M(D)$ has fold margin $\nu > 0$ on $[D_\theta - \delta_1, 1]$, belief error satisfies $|\hat{S}(D) - S_M(D)| \le \varepsilon_S$, and $\theta \kappa_{\max} \varepsilon_S < \nu \min(\delta_1, 1 - D_\theta)$, then a perceived root $\hat{D}_\theta \in [D_\theta - \delta_1, 1]$ **exists** (by IVT) and satisfies
   $$|\hat{D}_\theta - D_\theta| \le \frac{\theta \kappa_{\max}}{\nu}\,\varepsilon_S.$$

2. **Exact Closed-Loop State-Space Recursion & Realized Effective Budget** (`misspecified_realized_recursion_step`, lines 467–501; `misspecified_realized_budget_eq`, lines 507–542):
   When dealers price at $(\hat{\kappa}, \hat{D})$ ($x_t = -\hat{\kappa} H_t + \hat{\kappa} \sum_i u_{i,t+1}/(\hat{D} - r_i)$) while true traders follow $M$ and $H_t = \bar{a} H_{t-1} - \sum_i u_{i,t} - \xi_t$, the realized pricing error obeys the exact linear recursion:
   $$\big(1 - \theta\hat{\kappa} S_M(\hat{D})\big) x_t - \bar{a} x_{t-1} = \hat{\kappa}\xi_t + \hat{\kappa}\sum_{i=1}^K \frac{\hat{D} - \bar{a}}{\hat{D} - r_i}\, u_{i,t}.$$
   With $\hat{S}(\hat{D}) = S_M(\hat{D}) + \delta$ and $1 - \hat{D} = \theta\hat{\kappa}(S_M(\hat{D}) + \delta)$, the realized denominator is $D_{\mathrm{real}} = 1 - \theta\hat{\kappa} S_M(\hat{D}) = \hat{D} + \theta\hat{\kappa}\delta$, and the exact realized effective budget is
   $$S^*_{\theta,\mathrm{real}} = 1 - \frac{1}{D_{\mathrm{real}}}\left(\frac{(\hat{D} - \bar{a})(S_M(1) + \delta)}{S_M(\hat{D}) + \delta} + \theta\hat{\kappa}\delta\right),$$
   which collapses identically to Main Theorem `n:eqcut`(i) at $\delta = 0$.
   *Verified numerics:* Exact state-space impulse-response sum over 400 lags matches $(\hat{\kappa}/D_{\mathrm{real}}) / (1 - S^*_{\theta,\mathrm{real}})$ to $1.34 \times 10^{-51}$ at $\varepsilon_S = 0.01$.

3. **Realized-Budget Perturbation Bound** (`realized_budget_perturbation_bound`, lines 549–683):
   Under $\hat{D} \le 1$, lower bounds $D_{\min} \le D, D_{\mathrm{real}}$, $S_{\min} \le S_M(D), \hat{S}(\hat{D})$, Lipschitz constant $M_S$ for $S_M$, $|\delta| \le \varepsilon_S$, and $|\hat{D} - D| \le c_D \varepsilon_S$:
   $$|S^*_{\theta,\mathrm{real}} - S^*_\theta| \le \frac{1}{D_{\min}}\left(\frac{c_D + \theta \kappa_{\max}}{D_{\min}} + c_D + \frac{M_S c_D + 1}{S_{\min}} + \theta \kappa_{\max}\right)\varepsilon_S.$$
   *Verified numerics:* At benchmark ($D_\theta = 0.952854$, $S^*_\theta = 0.488224$, $\nu = 0.679120$, $\kappa_{\max} = 0.362457$), the exact first-order sensitivity is $\left.\frac{d S^*_{\theta,\mathrm{real}}}{d\varepsilon_S}\right|_0 = 0.044821$, and all $|\delta| \in [10^{-4}, 0.02]$ satisfy the root bound strictly.

4. **Consistency-vs-Bias Boundary & Structural Bias Floor** (`consistency_vs_bias_bound`, lines 692–716; `persistent_misspecification_bias_floor`, lines 725–787):
   - **Consistency:** If $|\hat{S}_T(D) - S_M(D)| \le \varepsilon_{\mathrm{est}}(T) + \varepsilon_{\mathrm{mis}}$ with $\varepsilon_{\mathrm{est}}(T) \to 0$ and $\varepsilon_{\mathrm{mis}} = 0$, the root error bound converges to $0$ as $T \to \infty$.
   - **Irreducible bias floor:** If $F$ is $L_F$-Lipschitz on $[a, b]$ and dealers hold persistent bias $\delta$, then $|\hat{D} - D_\theta| \ge \frac{\theta \kappa_{\min}}{L_F}|\delta|$; if $g'(\delta) \ge c_S > 0$, then $|g(\delta) - g(0)| \ge c_S |\delta|$. An exact rational witness ($\bar{a}=0, \theta=1, \kappa=1/2, r=0, w=3/8, \delta = -11/160$) achieves $D_\theta = 3/4, \hat{D} = 4/5$, $S^*_\theta = 1/4, S^*_{\theta,\mathrm{real}} = 12/49$, with irreducible gap $|S^*_{\theta,\mathrm{real}} - S^*_\theta| = \frac{1}{196} > 0$.

---

### Priority 3: Bounded Endogenous Retained-Rule Responses

**Baseline in Paper 1 (T15):** Proposition T15.1 (`appendix_T15_1_i`–`v` in `PublicationRevision95d7.lean`) proves that when CARA risk tolerances $b_i \in (0,\infty)$ are unrestricted, any retention vector $\phi \in (0,1)^K$ can be induced by parameters sharing identical pre-policy ratios $\beta_i/b_i = q_i^0$, so any post-policy budget in $(a, S_0)$ is achievable (`appendix_T15_1_ii_budgets`); conversely, in the rigid limit $\min_i b_i \to \infty$, scales converge to $q_i^0$ (`appendix_T15_1_iv_limit`).

**What T3 Adds:** Bridges unbounded T15 non-identification and rigid exogenous cuts via **quantitative bounded-response analysis**:

1. **Unified Endogenous Stieltjes Bound** (`endogenous_stieltjes_bound`, lines 794–847):
   Under simultaneous weight shifts $w \to w'$, memory shifts $r \to r'$, and added signed masses $(\Delta w, r_0)$ with all denominators $\ge \mu > 0$:
   $$\big|S_{M'}(D) + S_{\Delta M}(D) - S_M(D)\big| \le \frac{\sum_i |w'_i - w_i| + \sum_j |\Delta w_j|}{\mu} + \frac{\sum_i |w_i|\,|r'_i - r_i|}{\mu^2}.$$

2. **Fixed-Impact, Pilot-Difference, and Dealer-Equilibrium Endogenous Bounds:**
   - **Fixed-impact uniform cut** (`fixed_cut_endogenous_bias`, lines 855–877): $|S_{\mathrm{end}} - S_{\mathrm{nom}}| \le |\kappa|\big(\frac{\sum |w'_i - \theta w_i| + \sum |\Delta w_j|}{1 - \bar{r}} + \frac{\sum |\theta w_i|\,|r'_i - r_i|}{(1 - \bar{r})^2}\big)$. For pure TV shifts with $r'=r$, $C_{\mathrm{end,fix}} = \frac{|\kappa|}{1 - \bar{r}}$ ($= 3.3333$ at $\kappa=1, \bar{r}=0.7$).
   - **Pilot differences** (`pilot_diff_endogenous_bias`, lines 885–903): $|(S_{\mathrm{end}}(\theta_1) - S_{\mathrm{end}}(\theta_0)) - (\theta_1 - \theta_0)\kappa S_M(1)| \le |\kappa|(\varepsilon_1 + \varepsilon_0)$, and slope bias $\le |\kappa|(\varepsilon_1 + \varepsilon_0)/|\theta_1 - \theta_0|$.
   - **Dealer equilibrium** (`eq_cut_endogenous_root_bound`, lines 910–929; `eq_cut_endogenous_budget_bound`, lines 936–1056): Under $|S_{M_{\mathrm{end}}}(D_{\mathrm{end}}) - \theta S_M(D_{\mathrm{end}})| \le \varepsilon_{\mathrm{end}}$,
     $$|D_{\mathrm{end}} - D_\theta| \le \frac{\kappa_{\max}}{\nu}\,\varepsilon_{\mathrm{end}}, \qquad |S^*_{\mathrm{end}} - S^*_\theta| \le L_{\mathrm{end}}\,\varepsilon_{\mathrm{end}}.$$

3. **Zero-KL Minimax Lower Bound & Risk Sandwich** (`endogenous_two_point_lower_bound`, lines 1065–1114; `endogenous_minimax_risk_sandwich`, lines 1123–1143):
   Consider two post-cut economies $(E_+, E_-)$ that share the **exact same** pre-cut population $M$ (hence $\mathrm{KL}(P_+^T \| P_-^T) = 0$ for every sample size $T$), while their post-cut retained rules diverge by $\Delta M = \pm \varepsilon_{\mathrm{end}}\delta_{r_0}$, giving $|S_+ - S_-| \ge 2\Delta$ (with $\Delta = |\kappa|\varepsilon_{\mathrm{end}} / |1 - r_0|$ in fixed-impact). Then **every** pre-cut estimator $\hat{S}$ satisfies $\max(|\hat{S}(\omega) - S_+|, |\hat{S}(\omega) - S_-|) \ge \Delta$ pointwise and
   $$\max\Big(P\{|\hat{S} - S_+| \ge \Delta\},\; P\{|\hat{S} - S_-| \ge \Delta\}\Big) \ge \frac{1}{2}.$$
   Combining with Paper 1's exogenous rate $\psi(T)$ yields the minimax risk sandwich:
   $$\frac{1}{2}\min(c_{\mathrm{stat}}, c_{\mathrm{end}})\big(\psi(T) + \varepsilon_{\mathrm{end}}\big) \le R(T, \varepsilon_{\mathrm{end}}) \le \max(C_{\mathrm{stat}}, C_{\mathrm{end}})\big(\psi(T) + \varepsilon_{\mathrm{end}}\big).$$
   *Verified numerics:* Across $\varepsilon_{\mathrm{TV}} \in [5\times 10^{-4}, 0.02]$ at $r_0 = r_c = 0.6$, the Le Cam floor $|S_+ - S_-|/2$ scales cleanly at $\approx 2.1145\text{–}2.1545\,\varepsilon_{\mathrm{TV}}$.

4. **Survival-Radius vs. Breakdown Dichotomy** (`endogenous_survival_radius`, lines 1150–1156; `endogenous_breakdown_beyond_margin`, lines 1162–1173):
   Across ceiling slack $m_{\mathrm{ceil}} = \bar{s} - S_{\mathrm{nom}} > 0$:
   - If $\varepsilon_{\mathrm{end}} < m_{\mathrm{ceil}} / C_{\mathrm{end}}$, **every** admissible endogenous economy remains strictly below $\bar{s}$ ($S_{\mathrm{end}} < \bar{s}$).
   - If $\varepsilon_{\mathrm{end}} > m_{\mathrm{ceil}} / C_{\mathrm{end}}$ (in fixed impact with $C_{\mathrm{end}} = \kappa / (1 - \bar{r})$), the zero-KL perturbation $+\varepsilon_{\mathrm{end}}\delta_{\bar{r}}$ strictly breaches $\bar{s}$ even at $T = \infty$.
   *Verified numerics:* At test ceiling $\bar{s} = S_{\theta,\mathrm{fixed}} + 0.01 = 0.498224$: $\varepsilon_{\mathrm{TV}} = 0.001$ survives ($S_+ = 0.490348 < \bar{s}$), whereas $\varepsilon_{\mathrm{TV}} = 0.02$ breaks down ($S_- = 0.449257 < \bar{s} < 0.535436 = S_+$).

---

### Priority 4: Multiple-Root Regions & Branch Switching

**Baseline in Paper 1 (Main Theorem `n:eqcut`, T21.1(iii)):** Paper 1 proves strict convexity of $F(\cdot; \theta)$ and selects the largest (principal) root $D_\theta$ on $(D_*, 1]$; `PublicationRevision95g3.lean` characterizes compatible pairs $(\bar{a}, \varrho)$ and fold equality of $F(\cdot; 1)$, while `95f20` checks specific numerical solver examples.

**What T3 Adds:** Full global characterization of the multi-root region, inter-branch geometry, and branch-switching impossibility:

1. **Global Strict-Convexity Root Trichotomy & Convexity Jump Bound** (`strict_convex_root_trichotomy`, lines 1238–1392):
   For any continuous strictly convex function $F$ on $[a, b]$ with $F(a) > 0, F(b) > 0$ and interior global minimizer $x_v \in (a, b)$ with minimum value $m = F(x_v)$:
   - $m > 0 \implies$ **0 roots** in $[a, b]$ ($F > 0$ everywhere);
   - $m = 0 \implies$ **unique fold root** $x_v$ in $[a, b]$;
   - $m < 0 \implies$ **exactly 2 roots** $x_- \in (a, x_v)$ and $x_+ \in (x_v, b)$ with **opposite slopes** $F'(x_-) < 0 < F'(x_+)$ and exact convexity jump lower bound:
     $$|m|\left(\frac{1}{|F'(x_-)|} + \frac{1}{F'(x_+)}\right) \le x_+ - x_-.$$

2. **Curvature Lower and Upper Jump-Size Bounds** (`jump_size_curvature_bounds`, lines 1401–1524):
   If $0 < c_{\min} \le F''(x) \le c_{\max}$ on $(x_-, x_+)$ with $F'(x_v) = 0$:
   $$2\sqrt{\frac{2|m|}{c_{\max}}} \le x_+ - x_- \le 2\sqrt{\frac{2|m|}{c_{\min}}}.$$
   *Verified numerics (Economy $E_2$):* At $\theta = 1$, $D_v = 0.847550$, $m = -0.023926$, roots $[0.800000, 0.918357]$, jump $= 0.118357$, convexity LB $= 0.061563$, curvature bounds $[0.064116, 0.211895]$; at fold $\theta_{\mathrm{crit}} = 1.195689$, $m = 0$, 1 root $D_{\mathrm{fold}} = 0.860628$; at $1.05\,\theta_{\mathrm{crit}}$, $m = +0.006876$, 0 roots.

3. **Low-Load Single-Root Elimination** (`single_root_of_nonpos_left_endpoint`, lines 1530–1580):
   In the discriminant-boundary regime ($D_{\min} > \max r_i$), for $0 < \theta < \theta_{\mathrm{bdry}}$ where $F(a) < 0 < F(b)$, strict convexity guarantees a **unique** root $x_+ \in (a, b)$ with $F'(x_+) > 0$ (no lower branch exists).

4. **Opposite Comparative Statics Under Cuts** (`opposite_comparative_statics`, lines 1589–1659):
   Under any tightening cut $\theta' < \theta$ (with $\kappa(D_0) S_M(D_0) > 0$ and strictly decreasing $S_M > 0$):
   - On the **principal branch**, $D_{\theta'} > D_0$ and $S^*(D_{\theta'}) < S^*(D_0)$ (cut reduces persistence/budget).
   - On the **lower branch**, $D'_- < D_0$ and $S^*(D'_-) > S^*(D_0)$ (cut **increases** effective persistence/budget!).

5. **Exact Rational Pythagorean-Triple Same-Root Opposite-Branch Witness** (`pythagorean_same_root_opposite_branch_witness`, lines 1668–1790):
   With shared dealer primitives $(\bar{a}, A, \sigma_F, \sigma_\xi) = (3/10, 3/10, 1, 1/2)$ ($D_{\min} = 3/5$) and shared pre-cut root $D_0 = 4/5$ (using the 3-4-5 radical $\sqrt{(1/2)^2 - (3/10)^2} = 2/5$):
   - Both Economy 1 ($r_1 = 1/5, w_1 = 9/40$) and Economy 2 ($r_2 = 7/10, w_2 = 3/80$) have **identical** $\kappa_-(D_0) = 8/15$, $\kappa'_-(D_0) = -2/3$, $S_M(D_0) = 3/8$, and $F(D_0; 1) = 0$.
   - Yet **Economy 1 is on the principal branch** with $F'_1(D_0) = +\frac{5}{12} > 0$, $S^*_1 = \frac{17}{32} = 0.53125$, whereas **Economy 2 is on the lower branch** with $F'_2(D_0) = -\frac{5}{4} < 0$, $S^*_2 = \frac{19}{24} \approx 0.791667$.
   - Under a $\theta = 0.9$ cut (`verify_t3_relaxations.py`): Economy 1 moves **up** to $0.837852$ ($S^*$ falls to $0.488170$), while Economy 2's lower root moves **down** to $0.785513$ ($S^*$ rises to $0.823819$).

---

### Priority 5: Zero / Vanishing Weights ($w_j \to 0$)

**Baseline in Paper 1 (Main Theorem `n:eqcut` & T21.1(ii)):** Main Theorem `n:eqcut` assumes $W_{\min} > 0$ and pole separation $\mu > 0$; T21.1(ii) (`appendix_T21_1_ii_bound`, `_unbounded` in `PublicationRevision95d16.lean`) treats spacing-free persistence bounds when rates approach $0$.

**What T3 Adds:** Distinguishes where $W_{\min} \to 0$ is harmless vs. where it breaks equilibrium or identification:

1. **Uniform-Cut Stability Away from Folds & Poles** (`vanishing_weight_uniform_cut_root_bound`, lines 1797–1839; `vanishing_weight_uniform_cut_budget_bound`, lines 1846–1884):
   Adding a group $(w_j, r_j)$ with $w_j \ge 0$ and $r_j < D_{\mathrm{lo}} = D_\theta - \delta_1$ shifts the root and effective budget by at most $O\!\big(\frac{w_j}{D_{\mathrm{lo}} - r_j}\big)$:
   $$|D_{\theta,j} - D_\theta| \le \frac{\theta\kappa_{\max}}{\nu}\,\frac{w_j}{D_{\mathrm{lo}} - r_j}, \qquad |S^*_{\theta,j} - S^*_\theta| \le L_V\,\frac{w_j}{D_{\mathrm{lo}} - r_j}.$$
   *Verified numerics:* Over $w_j \in \{10^{-2}, 10^{-3}, 10^{-4}, 10^{-5}\}$ at $r_j = 0.5$, root shifts scale linearly from $4.555\times 10^{-3}$ to $4.477\times 10^{-6}$, strictly below the bound.

2. **Automatic Pole Separation Under Tightening Cuts** (`tightening_cut_automatic_pole_separation`, lines 1892–1915):
   Using $F(D; \theta) = (1 - \theta)(D - 1) + \theta F(D; 1)$, for any tightening cut $0 < \theta < 1$ and pre-cut root $D_1 < 1$, we have $F(D_1; \theta) < 0$, so every post-cut root $D_\theta \in [D_1, 1]$ satisfies $D_\theta > D_1$ and stays strictly separated from any pre-cut pole $r_j < D_1$: $D_\theta - r_j > D_1 - r_j > 0$. By contrast, an expanding rule ($\theta > 1$) reverses the sign ($F(D_1; \theta) > 0$), pulling $D_\theta$ down toward pre-cut poles.

3. **Near-Pole Stieltjes Spikes & Catastrophic Equilibrium Breakdown** (`near_pole_stieltjes_spike`, lines 1921–1969; `near_pole_equilibrium_breakdown`, lines 1977–2011):
   - **Stieltjes spike:** Setting $r_j = D_0 - \varepsilon$ and $w_j = c\varepsilon$ ($c > 0$) gives $w_j \to 0$ and $\ell^2$ tap norm $\sum_{m=0}^{N-1} (w_j (1-\varepsilon)^m)^2 \le c^2 \varepsilon \to 0$, while $w_j / (D_0 - r_j) = c = \Theta(1)$ remains pinned!
   - **Catastrophic breakdown:** If a base equilibrium $F_0$ satisfies $F_0(D) \ge 0$ on $[D_0, 1]$ and $F_0(D) \ge -L_0(D_0 - D)$ on $(r_j, D_0]$, then whenever $L_0 \varepsilon < \theta \kappa_{\min} c$ (which holds for **arbitrarily small** $w_j = c\varepsilon > 0$), $F_M(D) = F_0(D) + \theta\kappa(D)\frac{w_j}{D - r_j} > 0$ on the **entire** interval $(r_j, 1]$ — eliminating all equilibrium roots!
   *Verified numerics:* In the benchmark expanding economy ($\theta_{\mathrm{exp}} = 1.5$, $D_{\mathrm{exp},0} = 0.920024$) with $c_{\mathrm{eq}} = 0.04$ and $\varepsilon \in \{10^{-2}, 10^{-3}, 10^{-4}, 10^{-5}\}$, the pre-cut KL rate vanishes as $\approx 1.71\,\varepsilon^2$ ($1.19\times 10^{-4} \to 1.71\times 10^{-10}$), yet $S_M$ spikes by $0.04$ and `post_exp_num_roots = 0` for every $\varepsilon$.

4. **Fixed-$K$ Composition Collapse ($K+1 \to K$) & $O(w_j^2)$ Squared $\ell^2$ Tap Bound** (`vanishing_weight_K_collapse_continuity`, lines 2018–2030; `vanishing_weight_tap_l2_bound`, lines 2041–2119):
   - Adding group $(w_j, r_j)$ shifts tap $m$ by $\kappa_j w_j r_j^m$ and $S_M(D)$ by $w_j / (D - r_j)$.
   - When two $K$-class populations differ only in group $j$'s rate ($r_j$ vs $r'_j \in [0, \bar{r}]$, $\bar{r} < 1$) at weight $w_j$:
     $$\sum_{m=0}^{N-1} (\check{k}_m - \check{k}'_m)^2 \le \frac{(\kappa_j w_j)^2}{1 - \bar{r}^2} = O(w_j^2), \qquad S_M(D) - S_{M'}(D) = \frac{w_j (r_j - r'_j)}{(D - r_j)(D - r'_j)} = \Theta(w_j).$$
     Thus the Gaussian KL divergence rate collapses as $O(w_j^2)$, forcing the sample complexity to distinguish $r_j$ from $r'_j$ to explode as $T_{\min} = \Omega(w_j^{-2})$.
   *Verified numerics:* At $r_2 = 0.3$ vs $r'_2 = 0.7$ for $w_2 \in \{0.05, 0.01, 0.002, 0.0005, 0.0001\}$, $\mathrm{KL}/w_2^2 \to 0.7342$ and Pinsker minimum $T_{\min} = 0.5/\mathrm{KL}$ scales as $0.6810 / w_2^2$ (reaching $6.81 \times 10^7$ observations at $w_2 = 10^{-4}$).

---

## Complete Lean 4 Declaration Mapping & Axiom Audit

All 37 public theorems in namespace `Paper1Revision99` ([`PublicationRevision99_T3Relaxations.lean`](file:///Users/pratik_n/Downloads/Machine_Markets_Master_Release/research_extension/paper1_publication_revision/PublicationRevision99_T3Relaxations.lean)) are audited by [`PublicationRevision99_T3RelaxationsAxioms.lean`](file:///Users/pratik_n/Downloads/Machine_Markets_Master_Release/research_extension/paper1_publication_revision/PublicationRevision99_T3RelaxationsAxioms.lean). Every theorem depends **only** on `[propext, Classical.choice, Quot.sound]`, with **zero** `sorry`, `admit`, `axiom`, `native_decide`, or compiler warnings under `-DwarningAsError=true`.

| Part | Declaration (`Paper1Revision99.*`) | Lines | Mathematical Role |
|---|---|---|---|
| Shared | `hetKernel`, `hetBudget`, `stieltjesSum`, `kappaMinus`, `F_eq`, `eqEffectiveBudget` | 77–98 | Core kernels, budgets, Stieltjes transform, $\kappa_-(D)$, $F(D;\theta)$, $S^*_\theta$ |
| **P1** | `proportional_repricing_sufficient` | 107–124 | $\check{M}$-sufficiency under $\kappa'_i = \lambda\kappa_i$ and uniform cut $\theta$ |
| **P1** | `weighted_survival_iff_constant_multiplier` | 130–167 | Exact iff characterization $\mu_i = \bar{\mu}$ for weighted survival |
| **P1** | `additive_repricing_error_identity` | 172–188 | Exact bias identity under $\kappa'_i = \lambda\kappa_i + \delta$ |
| **P1** | `additive_repricing_bias_bound` | 193–223 | $O(\Delta\kappa/\bar{\kappa})$ bias bound |
| **P1** | `counterexample_1A_swapped_repricing` | 230–255 | Identical $\check{k}_m$ $\forall m\in\mathbb{N}$, $\Omega(\Delta\kappa)$ divergence under $\delta$ |
| **P1** | `counterexample_1B_uniform_cap` | 262–290 | Identical $\check{k}_m$ $\forall m\in\mathbb{N}$, $\Omega(\Delta\kappa)$ divergence under cap $\bar{q}$ |
| **P1** | `counterexample_1C_proportional_eq_invariance` | 294–302 | Proportional routing $\kappa_i(D)=e_i\kappa_-(D)$ preserves $\check{M}$-sufficiency |
| **P1** | `counterexample_1C_nonprop_eq_divergence` | 310–353 | Additive $\kappa_i(D)=\kappa_-(D)+c_i$ breaks $\check{M}$-sufficiency at $D\neq D_0$ |
| **P2** | `slope_lower_bound_of_deriv` | 362–378 | Mean-value slope lower bound under $\nu \le F'$ |
| **P2** | `misspecified_root_perturbation` | 382–418 | $|\hat{D}_\theta - D_\theta| \le (\theta\kappa_{\max}/\nu)\varepsilon_S$ |
| **P2** | `misspecified_root_exists` | 422–461 | Existence + perturbation bound on $[D_\theta - \delta_1, 1]$ |
| **P2** | `misspecified_realized_recursion_step` | 467–501 | Exact closed-loop recursion with $D_{\mathrm{real}} = 1 - \theta\hat{\kappa}S_M(\hat{D})$ |
| **P2** | `misspecified_realized_budget_eq` | 507–542 | Exact closed-form $S^*_{\theta,\mathrm{real}}$ (collapsing to `n:eqcut`(i) at $\delta=0$) |
| **P2** | `realized_budget_perturbation_bound` | 549–683 | $|S^*_{\theta,\mathrm{real}} - S^*_\theta| \le L_S \varepsilon_S$ |
| **P2** | `consistency_vs_bias_bound` | 692–716 | Consistency at $\varepsilon_{\mathrm{mis}}=0$ vs persistent bias at $\varepsilon_{\mathrm{mis}}>0$ |
| **P2** | `persistent_misspecification_bias_floor` | 725–787 | General root & budget bias floors + rational witness ($1/196$ gap) |
| **P3** | `endogenous_stieltjes_bound` | 794–847 | Unified Stieltjes shift bound (simultaneous weight, memory, and TV shifts) |
| **P3** | `fixed_cut_endogenous_bias` | 855–877 | Endogenous uniform-cut bias in fixed-impact model |
| **P3** | `pilot_diff_endogenous_bias` | 885–903 | Endogenous extrapolation bias in pilot differences |
| **P3** | `eq_cut_endogenous_root_bound` | 910–929 | $|D_{\mathrm{end}} - D_\theta| \le (\kappa_{\max}/\nu)\varepsilon_{\mathrm{end}}$ |
| **P3** | `eq_cut_endogenous_budget_bound` | 936–1056 | $|S^*_{\mathrm{end}} - S^*_\theta| \le L_{\mathrm{end}}\varepsilon_{\mathrm{end}}$ |
| **P3** | `endogenous_two_point_lower_bound` | 1065–1114 | Zero-KL two-point Le Cam lower bound (pathwise & probability $\ge 1/2$) |
| **P3** | `endogenous_minimax_risk_sandwich` | 1123–1143 | Minimax risk sandwich $\asymp \psi(T) + \varepsilon_{\mathrm{end}}$ |
| **P3** | `endogenous_survival_radius` | 1150–1156 | Safety guaranteed for $\varepsilon_{\mathrm{end}} < m_{\mathrm{ceil}}/C_{\mathrm{end}}$ |
| **P3** | `endogenous_breakdown_beyond_margin` | 1162–1173 | Ceiling breach beyond $m_{\mathrm{ceil}}/C_{\mathrm{end}}$ even at $T = \infty$ |
| **P4** | `strict_convex_root_trichotomy` | 1238–1392 | 0 / 1 fold / 2 roots ($F'(x_-)<0<F'(x_+)$) + convexity jump LB |
| **P4** | `jump_size_curvature_bounds` | 1401–1524 | $2\sqrt{2|m|/c_{\max}} \le x_+ - x_- \le 2\sqrt{2|m|/c_{\min}}$ |
| **P4** | `single_root_of_nonpos_left_endpoint` | 1530–1580 | Unique positive-slope root when $F(a) < 0 < F(b)$ |
| **P4** | `opposite_comparative_statics` | 1589–1659 | Tightening cut lowers $S^*$ on principal branch, raises $S^*$ on lower branch |
| **P4** | `pythagorean_same_root_opposite_branch_witness` | 1668–1790 | Exact rational witness at $D_0 = 4/5$: $F'_1(D_0)=5/12$ vs $F'_2(D_0)=-5/4$ |
| **P5** | `vanishing_weight_uniform_cut_root_bound` | 1797–1839 | $O(w_j / (D_{\mathrm{lo}} - r_j))$ root stability away from folds & poles |
| **P5** | `vanishing_weight_uniform_cut_budget_bound` | 1846–1884 | $O(w_j / (D_{\mathrm{lo}} - r_j))$ effective-budget stability |
| **P5** | `tightening_cut_automatic_pole_separation` | 1892–1915 | $0 < \theta < 1 \implies D_\theta > D_1 > r_j$ (vs $\theta > 1$ sign reversal) |
| **P5** | `near_pole_stieltjes_spike` | 1921–1969 | $w_j = c\varepsilon, r_j = D_0 - \varepsilon$: $\ell^2$ tap energy $\le c^2\varepsilon$ yet $w_j/(D_0 - r_j) = c$ |
| **P5** | `near_pole_equilibrium_breakdown` | 1977–2011 | $F_M > 0$ on $(r_j, 1]$ (0 roots) once $L_0\varepsilon < \theta\kappa_{\min}c$ |
| **P5** | `vanishing_weight_K_collapse_continuity` | 2018–2030 | Exact tap and Stieltjes shift under $K+1 \to K$ collapse |
| **P5** | `vanishing_weight_tap_l2_bound` | 2041–2119 | $O(w_j^2)$ squared $\ell^2$ tap norm vs $\Theta(w_j)$ Stieltjes shift |

---

## Verification & Reproducibility Commands

All checks passed cleanly with zero warnings or errors:

1. **Python symbolic & numerical verification:**
   ```sh
   /Users/pratik_n/Downloads/Machine_Markets_Master_Release/.venv/bin/python \
     research_extension/paper1_publication_revision/workstream_t3/verify_t3_relaxations.py
   ```
   - Exit code: `0` (`ALL VERIFICATIONS PASSED.`)

2. **Standalone Lean 4 compilation (`-DwarningAsError=true`):**
   ```sh
   export PATH="/Users/pratik_n/.elan/bin:/Users/pratik_n/Downloads/Machine_Markets_Master_Release/.venv/bin:/opt/homebrew/bin:$PATH"
   cd research_extension/current_manuscript_lean_20261008
   lake env lean -DwarningAsError=true --root=../paper1_publication_revision \
     ../paper1_publication_revision/PublicationRevision99_T3Relaxations.lean
   ```
   - Exit code: `0` (no warnings, no errors, no `sorry`/`axiom`/`native_decide`).

3. **Compiled `.olean` + `#print axioms` verification (`-DwarningAsError=true`):**
   ```sh
   TMP=$(mktemp -d)
   lake env lean -DwarningAsError=true --root=../paper1_publication_revision \
     -o "$TMP/PublicationRevision99_T3Relaxations.olean" \
     ../paper1_publication_revision/PublicationRevision99_T3Relaxations.lean
   LEAN_PATH="$TMP:$(lake env printenv LEAN_PATH)" lake env lean -DwarningAsError=true \
     ../paper1_publication_revision/PublicationRevision99_T3RelaxationsAxioms.lean
   rm -rf "$TMP"
   ```
   - Exit code: `0`. Every `#print axioms` output across all 37 declarations in `Paper1Revision99` printed solely `[propext, Classical.choice, Quot.sound]`.
