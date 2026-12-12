# Extension questions A-F (master plan phases 7, 8, 9)

12 December 2026. Post hoc and exploratory. Proofs are on paper, written with an AI tool and not reviewed by anyone else; nothing here is in Lean. No data file was read. Numbers come from `extensions_check_1212.py` (seed 20261212) and its results file unless marked "scratch". Labels refer to the paper: S = supplement, T = technical appendix.

Notation is the paper's: `x_t = a x_{t-1} + kappa sum_m k_m x_{t-1-m} + eps_t`, `k_m = sum_i w_i r_i^m`, `S = a + kappa sum_i q_i`, `q_i = w_i/(1-r_i)`. The autoregressive coefficients are `phi_0 = a + kappa k_0`, `phi_j = kappa k_j` for `j >= 1`.

## Verdicts

| Item | Answer | New relative to the paper? | Would a referee call it obvious? | Recommendation |
|---|---|---|---|---|
| A. Unknown primitives | Proved. The uniform cut can be bounded with no dealer primitive; two scalars are enough to pin it | Yes. S-Cor. `unknown_primitives` covers reset probes and recovers `a` only at the composition rate; Main Thm 7.4 assumes the primitives known | (i) yes, (ii) short but not obvious, (iii) no | **INCLUDE** (one proposition) |
| B. Signed feedback | Split: a cut can destabilize with three memory rates (counterexample), cannot with two (proved) | The conditions on `S < 1`, small gain and equal-rate cancellation are already in S-`sec:mixed_sign` and T-Prop. `hetimpact`(i),(v),(vi). The 2/3 threshold is new | The counterexample needs extreme contrarian feedback | **INCLUDE** (one short paragraph) |
| C. Regret and value of a record | Proved; in the paper's own pair the record has no value under a natural cost | Sharpens T-Cor. `decisionloss`; the zero-value case is new | The bound yes; the zero-value case is worth saying | **INCLUDE** (one short paragraph) |
| D. Noisy labels | Proved for symmetric known error and for coarse labels; local result for unknown error | Not in the paper | Known invertible Q: yes. Unknown error rate, exponent 4: no, but a side question | FUTURE WORK |
| E. Common signal | Both examples exist | S has independent shocks ("a second merged object"); common shocks are new | Yes | **INCLUDE** as three sentences in the existing paragraph |
| F. Policy-dependent populations | Already there (T-Prop. `lucas`, T-eq. `reopt_gap`); the drift bound is one line; a theorem under drift is open | No | Yes | **DROP** |

### The five integration questions

| | 1 Central objection | 2 New | 3 Complete proof | 4 Changes a decision | 5 Short |
|---|---|---|---|---|---|
| A | Yes: "the supervisor does not know the dealers' primitives" | Yes | Yes | Yes: certify or abstain without them | Yes |
| B | Partly: signs of weights | Yes | Yes | Yes, in rare cases: check the roots at the chosen cut | Yes |
| C | Yes: "why target at all?" | Partly | Yes | Yes: when tags are worth nothing | Yes |
| D | Partly: "verified" tags | Yes | Partly (local) | Little | No |
| E | No | Small | Yes | Yes, for variance only | Yes |
| F | No | No | Static bound only | No | - |

## A. The uniform cut when primitives are unknown

### A.1 Fixed impact, `a` unknown

**Statement.** Weights nonnegative, `S < 1`, `0 < theta < 1`, memory rates in `[0, rbar]`, memory zero allowed, `kappa` unknown. Let `c_i = kappa w_i` be the atoms at positive rates and `a' = phi_0 - sum c_i`. (1) `S_theta = theta S + (1-theta) a`. (2) The law of the record is compatible with exactly `a in [0, a']`. (3) `a' <= phi_0 - phi_1^2/phi_2` if `phi_2 > 0`, with equality iff one positive rate carries weight. (4) If `a in [a_lo, a_hi]` is known, `a_lo <= a'`, the compatible values fill `[theta S + (1-theta) a_lo, theta S + (1-theta) min(a_hi, a')]`.

**Proof.** (1) The cut scales everything in `phi` except `a`. (2) For Gaussian (or any) news the law is fixed by `phi` and the news law. `phi_j`, `j >= 1`, are the moments of orders `1, 2, ...` of the positive-rate atoms and so fix them. Then `phi_0 - sum c_i = a + kappa M({0})`, and `M({0}) >= 0` is free. (3) Cauchy-Schwarz: `(sum c_i r_i)^2 <= (sum c_i)(sum c_i r_i^2)`. (4) `S_theta` is increasing and affine in `a`. QED

**Width and rule.** The interval has positive width iff `min(a_hi, a') > a_lo`. Certify `theta` if the upper end is at most `sbar`; certify a breach if the lower end is above `sbar`; otherwise abstain. Some `theta` can be certified iff `min(a_hi, a') <= sbar`. A singleton `a` gives the paper's rule back. Nested knowledge gives nested intervals.

**Check A4.** 20,000 random populations, no violation of (3). For the two-group Gauss pair at 0.6 the bound overstates `a` by 3.6% of the feedback weight at spacing 0.2 and by 0.06% at 0.025; for widely spread random populations by a median of 24%.

### A.2 What unknown `a` costs

**Statement.** If two economies have at most `K` groups each with rates at least `eps`, then `|a - a~| <= (1+1/eps)^{2K} max_{j<=2K} |phi_j - phi~_j|`. If `K` is unrestricted and the rates range over `[eps, rbar]`, no constant works, even with all coefficients in the `l2` norm.

**Proof.** `nu`, the difference of the two atom measures, has at most `2K` atoms `rho_l >= eps`. `p(r) = 1 - prod(1 - r/rho_l)` has `p(0) = 0` and equals 1 at each atom. So `int dnu = int p dnu = sum_{j=1}^{2K} p_j (phi_j - phi~_j)`, `a - a~ = (phi_0 - phi~_0) - int dnu`, and `1 + sum|p_j| <= prod(1 + 1/rho_l)`. For the second part suppose a constant `C` works for every `K`. For each finitely supported signed `nu` on `[eps, rbar]`, small multiples of `nu+` and `nu-` are admissible atom measures, and `a` can be adjusted so that `phi_0` agrees. Hence `|nu([eps,rbar])| <= C ||(int r^j dnu)_{j>=1}||_2`. Total mass is then a bounded linear functional on the span of these sequences, so by the Riesz theorem some `g in l2` has `sum_{j>=1} g_j r^j = 1` on `[eps, rbar]` (take `nu` a point mass). The series is analytic in the unit disk, so it is 1 everywhere, but it is 0 at `r = 0`. QED

**Consequence.** With `K` bounded and memory bounded below, any class member that fits the estimated coefficients within `delta` has `a` within `2(1+1/eps)^{2K} delta`. So the uniform cut keeps its freedom from the spacing without known `a`. This is better than S-Cor. `unknown_primitives`(iii), whose bound on `a` carries the composition penalty. With `K` free, that conclusion fails.

**Check A3.** 48,000 pairs, `K = 1..4`, spacing 0.1 to 0.001, half of them adversarially matched: no violation, largest ratio to the bound 0.80. Linear program with 60 possible rates in `[0.3, 0.7]`: the ratio `sup|a-a~|/delta` is 18, 45, 110, 263 at `delta = 1e-2, 1e-3, 1e-4, 1e-5`, so it grows without a bound on `K`.

**Check A6 (unfavorable on constants).** One passive record, `T = 20,000`, two groups at `0.6 -+ spacing/sqrt(3)`, 200 records per cell, 50% cut:

| spacing | RMSE of the post-cut budget, `a` unknown | same, `a` known | RMSE of weights (true weight 0.12) |
|---|---|---|---|
| 0.2 | 0.055 | 0.0036 | 0.090 |
| 0.1 | 0.042 | 0.0039 | 0.091 |
| 0.05 | 0.041 | 0.0036 | 0.093 |
| 0.025 | 0.042 | 0.0038 | 0.092 |

The error does not grow as the spacing falls, but not knowing `a` multiplies it by more than ten. The weights are not learned at any of these spacings.

### A.3 Dealer equilibrium

**Statement.** Setting of Main Thm. `eqcut`: positive weights, pre-cut principal equilibrium on the low-impact root. Let `phi` and `sigma_e` come from the law of the pricing error, `varrho = sigma_F/sigma_e`. Then `varrho > 1`, and given that law and `0 < theta < 1`, `S*_theta` depends on `(abar, A, sigma_F^2, sigma_xi^2)` only through `(abar, varrho)`. It is strictly increasing in each. `abar <= abar_max = a'(1-phi_0)/(1-a')`. Every pair with `0 <= abar <= abar_max`, `1 < varrho < inf`, at which `D = 1 + abar - phi_0` exceeds the memory rates and is the principal root, is realized by some primitives with the same law.

**Proof.** Put `d = 1-phi_0`, `b = phi_0-abar`, `D = d+abar` (Main Thm. `eqreduced`(iii)).
*Reduction.* `kappa* = kappa/D`, `sigma_e = kappa* sigma_xi`, and `kappa(D-abar) = AVD` with `V = sigma_F^2 + sigma_e^2` gives `kappa* = A(sigma_F^2+sigma_e^2)/d`. Hence `2A sigma_F sigma_xi = 2 sigma_F sigma_e d/(sigma_F^2+sigma_e^2)`, so `4A^2 sigma_F^2 sigma_xi^2 = s := 4 d^2 varrho^2/(1+varrho^2)^2`. The product of the two impact roots at `D` is `D^2 sigma_F^2/sigma_xi^2`, so the low root has `sigma_e < sigma_F`. From `kappa_-(z) = z * 4A^2 sigma_F^2 sigma_xi^2 / {(u + sqrt(u^2-s)) 2A sigma_xi^2}`, `u = z - abar`, we get `kappa_-(D+y)/kappa_-(D) = (1+y/D) h(y)`, `h(y) = (d + sqrt(d^2-s))/(v + sqrt(v^2-s))`, `v = d+y`. Also `kappa w_i = c_i D(D-r_i)/d`; memory zero contributes `c_0 = a' - abar/D`. With `z = D+y` the post-cut equation is
`G(y) = y - b + (theta h/d){a'D - abar + sum c_i z(D-r_i)/(z-r_i)} = 0`.
At `y = 0` the brace is `phi_0 D - abar = d b`, so `G(0) = -(1-theta) b < 0`, and `G(b) > 0`. `G` is strictly convex (S-Thm. `fragility`(i)), so it has one root in `(0,b)`, the principal one, and `G_y > 0` there. Main Thm. `eqcut`(i) with `theta kappa_- S_M = 1-D_theta` gives `1 - S*_theta = theta(1-S)(v h/d) b/(b-y)`.
*In varrho.* `d/ds log h = -1/{2 sqrt(d^2-s)(d+sqrt(d^2-s))} + 1/{2 sqrt(v^2-s)(v+sqrt(v^2-s))} < 0` for `v > d`, and `s` falls in `varrho > 1`. So `h`, hence `G`, rises; the root falls; `S*_theta` is strictly decreasing in `D_theta` at a fixed population and `abar` (Main Thm. `eqcut`(ii)); so it rises.
*In abar.* `q_i = theta h c_i r_i/d`, `Q = sum q_i (D-r_i)/(z-r_i)^2`, `R = sum q_i/(z-r_i)^2`, `lam = 1/sqrt(v^2-s) >= 1/v`, `u = b-y`. Direct differentiation: `G_abar = 1 - theta h + yR`. The root condition reads `y = b(1-theta h) + y sum q_i/(z-r_i)`, and `sum q_i/(z-r_i) = Q + yR`, so `b G_abar = y(1-Q+uR)`. Since `h' = -lam h` and `(theta h/d){brace} = u`, `G_y = 1 - lam u - Q`. With `y' = -G_abar/G_y`, `d log(1-S*_theta)/d abar = y'{1/u - (lam - 1/v)} + y/(bu)`, which is negative iff `(1-Q+uR){1-(lam-1/v)u} > 1-Q-lam u`. The difference is `u[R{1-(lam-1/v)u} + lam Q + (1-Q)/v] > 0`, because `G_y > 0` gives `lam u < 1-Q <= 1`.
*Admissible set.* `a* = abar/D <= a'` gives `abar_max`. Given an admissible pair, take any `sigma_xi`, then `kappa* = sigma_e/sigma_xi`, `A = kappa* d/(sigma_F^2+sigma_e^2)`, and the weights above. At `theta = 1`, `G` still rises in both arguments (`1 - h + yR >= 0`), so raising either keeps `D` principal, and `D` itself rises with `abar`. The upper corner is therefore admissible when the true pair is. QED

**Second derivation.** The three algebraic identities were checked symbolically (sympy, `K = 2`, general `h`), by central differences (largest error 1e-10), and against a solver that starts from the primitives.

**Checks A1, A2, A2b.** 3,000 economies drawn from primitives: the formula agrees with the direct solution to 1.4e-11, no violation of monotonicity or of the certificate. 3,000 economies drawn at the level of the law with budgets up to 0.98: no violation. With `abar` known the bound at `varrho = inf` exceeds the true budget by a median of 0.0007 and at most 0.027 (`varrho >= 1.05`). With `abar` also unknown the excess has median 0.030 and maximum 0.380.

**Check A5 (the paper's examples, 50% cut, `abar` known).**

| economy | `varrho` | true | limit `varrho -> 1` | bound `varrho = inf` | fixed-impact formula |
|---|---|---|---|---|---|
| one group, 0.02 at 0.7 | 3.22 | 0.6379 | 0.6267 | 0.6385 | 0.6583 |
| Gauss economy, spacing 0.1 | 4.70 | 0.4866 | 0.4521 | 0.4881 | 0.5571 |

**What is left open.** Rates for the plug-in with estimated `(abar, varrho)`; confidence sets with stated coverage; a finite-sample version of the bound at `abar_max`. `sigma_F^2` is the long-run variance of returns, because the pricing error is stationary and its difference has no spectrum at frequency zero, but estimating it from returns was not studied. The principal branch is still assumed.

## B. Signed feedback

**Already in the paper.** `S < 1` excludes only a root at 1; it is necessary and not sufficient; the exact test is the roots of `1 - z(a + kappa sum k_m z^m)`; `sup|g| < 1` is sufficient and survives every uniform cut; opposite weights at one rate cancel in prices and tags with a common impact reveal them, while class-specific impacts at one rate are not separated even by tags; a halt of a contrarian raises the budget. These are not repeated.

**Question left.** Can a uniform cut turn a stable signed economy into an unstable one?

**Statement.** (1) If at most two distinct memory rates carry weight, no: for `a in [0,1)` the set of stable `theta in [0,1]` is all of `[0,1]` when `theta = 1` is stable, whatever the signs. (2) With three it can.

**Proof.** (1) The characteristic polynomial `(z-a) prod(z-r_i) - theta z sum kappa w_i prod_{j!=i}(z-r_j)` is affine in `theta`, and its value at 0 is free of `theta`. For `z^3 + c2 z^2 + c1 z + c0` the Schur-Cohn conditions are `|c0| < 1`, `1+c0+c2+c1 > 0`, `1-c0-c2+c1 > 0`, `|c1 - c0 c2| < 1 - c0^2`. With `c0` fixed they are linear in `(c1, c2)`, so the stable set is an interval in `theta`. For degree two the conditions `|c0| < 1`, `|c1| < 1 + c0` are linear as well. `theta = 0` has roots `a, r_i`. (2) `a = 0.9`, `r = (0.1, 0.4, 0.8)`, contributions `kappa q = (-3, 10, -29)`. At `theta = 1` the polynomial is `z^4 + (3/10)z^3 + (87/100)z^2 + (47/250)z + 18/625`; at `theta = 2/5` it is `z^4 - (6/5)z^3 + (657/500)z^2 - (227/1250)z + 18/625`. The step-down recursion in rational arithmetic says stable at 1 and unstable at 2/5. QED

**Numbers.** Spectral radius by `theta`: 0.900 (0), 0.988 (0.1), 1.037 (0.2), 1.070 (0.4), 1.056 (0.6), 1.004 (0.8), 0.962 (0.9), 0.905 (1). 517,909 random stable economies with one or two rates and seven cuts each: none destabilized. The cubic conditions agree with computed roots on 200,000 random cubics (scratch).

**How relevant.** Not very. The example has `S = -21.1`. The smallest gross feedback `sum|kappa q_i|` that a global optimizer found for such an example is 19.2 (heuristic, not a bound). Scratch searches with three to five rates and net positive feedback (`S > a`) found none; this is not a proof that none exists. The conclusion is a caution: with strong contrarians, check the roots at the chosen `theta`. Gross and net feedback differ exactly by the cancelled part, which is a definition and not a result.

## C. Regret and the value of a class record

**Setting.** The hard pair of T-Cor. `decisionloss`: in economy 0 the halt costs `b > 0` more than the uniform cut (it breaches the ceiling); in economy 1 the uniform cut costs `c` more than the halt. `P_0, P_1` are the record laws, `delta = TV(P_0, P_1)`.

**Statement.** (1) If `c > 0`, every rule that chooses between the two actions has regret at least `(1-delta) bc/(b+c)` in one economy, and `bc/(b+c)` is attained without data. The uniform cut alone has regret `c`. (2) A record of cost `F` that reveals the economy lowers the worst-case regret if `F < (1-delta) bc/(b+c)` and does not if `F >= bc/(b+c)`. (3) If the cost of a policy is the feedback it removes, the uniform cut is at least as good as the halt in both economies and the record is worth nothing. (4) With linear cost `c_T` per unit for the halted class and `cbar` on average, `c > 0` iff `c_T/cbar < (S - sbar)/(kappa q_T)`.

**Proof.** (1) With halt probabilities `p_0, p_1`, `p_1 <= p_0 + delta`, so the regrets are `b p_0` and at least `c(1-p_0-delta)`; weight them by `c/(b+c)` and `b/(b+c)`. With no data take `p = c/(b+c)`. (2) With the record the regret is `F` in both economies. (3) The cut removes `S - sbar`; a halt that meets the ceiling removes `kappa q_T >= S - sbar`. This is also T-Cor. `robustuniform`(ii). (4) `c = cbar(S-sbar) - c_T kappa q_T`. QED

With `KL <= C T (Delta eta)^{4K-2}`, `delta <= sqrt(KL/2)`, so prices bring the regret below `F` only after `T >= 2{1 - F(b+c)/(bc)}^2 / {C (Delta eta)^{4K-2}}`.

**Numbers.** In the Gaussian shift experiment with `b = 1`, `c = 0.4` the exact minimax regret over threshold tests is 0.286, 0.266, 0.235, 0.184, 0.097 at mean differences 0, 0.2, 0.5, 1, 2; the bound gives 0.286, 0.263, 0.229, 0.176, 0.091. In the paper's pair (`sbar = 0.375`) the halt removes 0.1061 in economy 0, where 0.1257 is needed, and 0.1552 in economy 1, where the uniform cut removes 0.1256. The break-even ratio in (4) is 0.810.

**Limits.** Two actions and two economies; reduced-form losses; `F` is paid in both economies. (1) improves the constant of T-Cor. `decisionloss`, since `bc/(b+c) >= min(b,c)/2`, and is otherwise the same argument.

## D. Noisy labels

Reported flows `f~ = Q f`, `Q` column-stochastic and fixed over time, reset experiments of S-Thm. `discvalue`.

**D.1 Known invertible Q.** `f = Q^{-1} f~`; errors grow by at most `1/sigma_min(Q)`. This is matrix inversion (check D3: RMSE 0.0050, 0.0086, 0.041 at `sigma_min` 1, 0.5, 0.1; the sum over labels keeps its error because the columns of `Q` sum to one).

**D.2 Labels wrong at random, rate known.** `Q = (1-e) I + (e/K) 11'`. *Statement:* on the families of S-Thm. `discvalue`(i) the number of experiments that recovers the weights to a fixed accuracy is of order `min{(1-e)^{-2}, (Delta eta)^{-(4K-2)}}`. *Proof.* For the Gauss and Gauss-Radau pair, the difference of reported flow `j` is `(1-e)` times a difference of order one plus `e/K` times the difference of aggregate flow, which is `O((Delta eta)^{2K-1})`. The divergence of one experiment is at most `C{(1-e)^2 + (Delta eta)^{4K-2}}`; Le Cam gives the lower bound. For the upper bound invert `Q`, or ignore the labels and use S-Thm. `esprit`. QED. So labels help until `1-e` falls to the order of `(Delta eta)^{2K-1}`. Check D1: over `K = 2, 3`, three spacings and seven values of `e`, divergence divided by `max{(1-e)^2, (Delta eta)^{4K-2}}` stays within [0.0015, 0.036] and [0.0004, 0.025].

**D.3 Rank deficiency.** It does not by itself destroy identification. With distinct rates and noiseless records every reported flow still gives its own atoms `(r_i, Q_ji w_i)`, and the columns of `Q` sum to one, so the weights follow even when `Q` is unknown or all its columns are equal. What is lost is the freedom from the spacing. With coarse labels (each class in one label, label `g` pooling `K_g` classes) the exponent is `4 max_g K_g - 2` when `max_g K_g >= 2`: the lower bound puts the hard pair inside the largest label, and Prony's method applies label by label. At exactly tied rates a rank-deficient `Q` does leave the weights unidentified: any change of `w` in the null space of `Q` leaves every record unchanged.

**D.4 Unknown symmetric error, K = 2.** The moments of orders 0 and 1 of the two reported flow measures are four numbers; the unknowns `(w_1, w_2, e, s_1, s_2)` are five. *Statement (local):* at a point where the first map has rank 4, the weights move along its fiber, and the map of moments 0 to 2 has rank 5, separating nearby economies takes order `(Delta eta)^{-4}` experiments. *Proof.* Two points a fixed distance apart on the fiber have records that differ by `O((Delta eta)^2)`, hence divergence `O((Delta eta)^4)` per experiment. Conversely rescaled moments up to order 2 have error `N^{-1/2}(Delta eta)^{-2}`, and the map is locally invertible. QED. Check D2 at `w = (0.13, 0.07)`, `e = 0.1`, rescaled offsets `(-0.6, 0.6)`: ranks 4 and 5 (smallest singular value 0.072 for the second map), and the divergence along the fiber falls with fitted slope 4.16. So the exponents for `K = 2` are 0 with a known error rate, 4 with an unknown one and 6 without labels. Global uniqueness and `K > 2` are open. With tied rates and only `e <= ebar < 1/2` known, the weight gap is bracketed by `[|m_1-m_2|, |m_1-m_2|/(1-2 ebar)]`, where `m_j` is the weight reported under label `j`.

**Verdict.** FUTURE WORK. D.2 and D.4 are short and correct as far as they go, but they answer a question the paper does not ask. Strategic mislabeling, which it does ask about, is in Main Prop. `relabelmain` and T-Prop. `auditfine`.

## E. Common signal

Group `i` trades a shock through its memory, as in the paragraph "Group-specific demand shocks" of the supplement. With one common shock `Z` of variance `sigma_Z^2` and loadings `beta_i` the aggregate shock has spectral density `sigma_Z^2 |sum_i w_i beta_i/(1-r_i e^{iw})|^2`; with independent shocks it is `sum_i w_i^2 sigma_i^2 |1-r_i e^{iw}|^{-2}`.

1. *Same kernel, different price law.* Two groups with equal `(w, r)` and loadings `(1,1)` or `(1,-1)`: same kernel, aggregate shock nonzero or zero. Prices differ, so equal kernels alone do not make a hard pair.
2. *Same price law, different halt effect.* `n` groups with equal `(w, r)`. Common loading `beta` gives density `n^2 w^2 beta^2 sigma_Z^2 |1-re^{iw}|^{-2}`; independent shocks of variance `n beta^2 sigma_Z^2` give the same. Kernels and innovations agree, so the Gaussian price laws agree. After a halt of one group the variance of the aggregate shock is multiplied by `(1-1/n)^2` or by `1-1/n`. The budget after the halt is the same in both, so this concerns price variance and not the ceiling.
3. *Hedged loadings.* With loadings `(1,-1)` prices show no trace of the signal before a halt, and a halt of either group exposes it.
4. *What separates them.* The covariance between class flows, or a record of `Z`.

**Check E.** Price autocovariances at lags 0 to 7 agree to 6e-17. For `n = 2` the part of the price variance due to the shock after the halt is 0.0073 (common) and 0.0147 (independent); flow covariances are 0.0580 and 0.0424. In case 3 the pre-halt laws agree to 2e-16 and the post-halt variances are 1.164 and 1.157.

**Verdict.** INCLUDE as three sentences in the existing paragraph. Nothing here supports a claim that shared AI models are destabilizing.

## F. Populations that respond to policy

T-Prop. `lucas`(ii) already gives economies with one pre-policy law (prices and tags) and different post-policy budgets, filling `(a, S_0)`; part (v) already says a record under the policy fixes it; T-eq. `reopt_gap` already states a maintained response bound.

**Static bound.** If each contribution after the cut is within `rho kappa q_i` of `theta kappa q_i` at fixed `a`, then `|S_post - {a + theta(S-a)}| <= rho(S-a)`, with equality when every class deviates by the same share and sign. One line from the triangle inequality; 20,000 random cases, no violation. The bound has to be on contributions. A small drift of memory at fixed merged weight is not enough: at `r = 0.9` a drift of 0.05 doubles a contribution and 0.08 multiplies it by five, because `q = w/(1-r)`.

**Drift over time (open).** For a budget that moves during the record no estimation theorem was proved; the passive proofs use stationarity. Simulation only (sinusoidal budget, sliding least squares with 12 lags): with no drift the error falls with the window, 0.129 at 250 to 0.018 at 8,000; with peak drift 1e-4 per period it is smallest, 0.073, at 1,000 and rises to 0.183 at 8,000.

**Verdict.** DROP.

## Run log

* First complete run: one of 3,000 economies failed the corner check by 1.8e-11 (rounding at `1-D = 2e-6`); D2 had left the admissible set and its output was meaningless. Both were changed as described in the script's docstring. A2b, the known-`a` column of A6 and B3 were completed afterwards. The A6 errors with `a` unknown did not change between runs.
* Scratch searches for B used differential evolution and random search. The first setups found no example (the weight range was too small, or the open loop dominated the objective). They were heuristic and are not evidence of absence.
* Not done: Lean, independent review, literature search for items B to F, any use of data.
