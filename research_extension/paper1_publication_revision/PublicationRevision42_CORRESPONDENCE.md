# Revision 42 correspondence note: item 16 (uniform crowding and monitoring payoff asymptotics)

Files: `PublicationRevision42a.lean` (standard normal law, CDF, quantile), `PublicationRevision42b.lean`
(generic power-family crowding and the monitoring game), `PublicationRevision42.lean` (Gaussian
instantiation, first-order conditions and rates), and the three `*Axioms.lean` receipts.
Namespace `Paper1Revision42`. Lean 4.34.1, pinned Mathlib, compiled through `check.sh`
(`-DwarningAsError=true`). The proofs use no `sorry`, `axiom`, `native_decide` or other banned
tokens. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` for every theorem.

## 1. Paper statements

**Supplement, Proposition `prop:endogenous_supervisor`** (Paper1_JEDC_online_supplement.tex, l. 1213):

> In the Gaussian experiment of Theorem~\ref{n:paradox} ($J = c N \delta^n$, $n > 2$), suppose the supervisor chooses monitoring size $\alpha \in \{0\} \cup [\alpha_{\min}, \bar{\alpha}]$ ($\alpha_{\min} > 0$) at cost $C(\alpha) \ge c_{\min} > 0$ on $[\alpha_{\min}, \bar{\alpha}]$ ($C(0) = 0$) to maximize $V_{\mathrm{det}}(P_{\mathrm{d}}(\alpha, J) - \alpha) - C(\alpha)$, while the untagged group chooses $\delta \in [0, \delta_0]$ to minimize $L P_{\mathrm{d}}(\alpha, J) + k(\delta_0 - \delta)^2$.
> (i) *High-stakes crowding and low-stakes separation.* Fix $\alpha \ge \alpha_{\min}$. Under high stakes $L(1 - \alpha) > k \delta_0^2$, the global minimizer for large $N$ obeys $\delta_N^* = (4 k \delta_0/(n \beta L))^{2/(n-2)} (c N)^{-1/(n-2)} (1 + o(1))$, $J_N^* = c N (\delta_N^*)^n \asymp N^{-2/(n-2)} \to 0$, where $\beta = \sqrt{2}\phi(z_\alpha)$ for a one-sided test along a known normal direction, so $P_{\mathrm{d}}(\alpha, J_N^*) \to \alpha$ and distortion cost $k(\delta_0 - \delta_N^*)^2 \to k\delta_0^2$. Conversely, if $L(1 - \alpha) < k \delta_0^2$, full separation prevails ($\delta_N^* \to \delta_0$, $P_{\mathrm{d}} \to 1$). Without a known normal direction, a two-sided composite-null GLRT ($P_{\mathrm{d}}(J) - \alpha = c_2 J + O(J^2)$, $c_2 > 0$) slows crowding to $\delta_N^* \asymp N^{-1/(n-1)}$ and $J_N^* \asymp N^{-1/(n-1)}$ ($N^{-1/3}$ at $n=4$).
> (ii) *Stackelberg collapse and simultaneous mixed-strategy auditing.* Under high stakes, if the supervisor commits to a pure $\alpha$ before $\delta$ is chosen, $P_{\mathrm{d}}(\alpha, J_N^*) - \alpha \to 0$ uniformly on $[\alpha_{\min}, \bar{\alpha}]$ drives committed net supervisory payoff strictly below zero for large $N$, forcing $\alpha_N^* = 0$. In a simultaneous-move game with $V_{\mathrm{det}}(1 - \alpha_{\min}) > C(\alpha_{\min})$ ($V_{\mathrm{det}} > c_{\min}$), no pure-strategy Nash equilibrium exists for large $N$; equilibrium requires randomized monitoring ($p^* > 0$) leaving traders indifferent. Verified class tags decouple $P_{\mathrm{d}}$ from $\delta$ and restore $\delta^* = \delta_0$.

**Main text, Theorem `n:crowding`(iii)** (Paper1_JEDC_main.tex, l. 577):

> If the supervisor chooses its monitoring level at a positive cost and commits to it first, then under high stakes its net payoff from monitoring is negative for large $N$ and it does not monitor. If it moves at the same time as the group and detection is worth more than its cost, no pure-strategy equilibrium exists for large $N$, and monitoring is randomized.

**Written proof, Paper1_Four_Proof_Gaps.md §4.** It works uniformly on $[\alpha_{\min},\bar\alpha]\subset(0,1/2)$ with $s_N(d)=\sqrt{2cN}d^{n/2}$, one-sided $P_\alpha(s)=\Phi(s-z_\alpha)$, two-sided $P_\alpha(s)=\Phi(s-z_{\alpha/2})+\Phi(-s-z_{\alpha/2})$ and the margin $L(1-\bar\alpha)>kd_0^2$. Its conclusions are $d_N\to0$ uniformly, $s_N(d_N)\to0$, interior minimizers, and the first-order condition. The one-sided rate is $d_N=(4kd_0/(nL\sqrt2\phi(z_\alpha)))^{2/(n-2)}(cN)^{-1/(n-2)}(1+o(1))$ and the two-sided rate is $d_N=[2kd_0/(nLc_2cN)]^{1/(n-1)}(1+o(1))$ with $c_2=2z_{\alpha/2}\phi(z_{\alpha/2})$. The section also covers low-stakes convergence to $d_0$, the Stackelberg collapse and the absence of a pure equilibrium.

## 2. Lean objects (definitions)

- `stdPDF x = gaussianPDFReal 0 1 x` (the actual N(0,1) density), `Phi x = cdf (gaussianReal 0 1) x` (Mathlib's CDF of the actual measure), `zq α = ε x, Phi x = 1 - α` (Hilbert choice). `Phi_zq` proves `Phi (zq α) = 1 - α` for `0 < α < 1`, so `zq α` is the paper's `z_α = Φ⁻¹(1-α)`, which is unique by `Phi_strictMono`.
- `info c n N d = c * N * d ^ n` (`J`, real exponent `n`), `snr c n N d = √(2 J)`; `snr_eq`: `= √(2cN) d^{n/2}` for `d ≥ 0`.
- `P1 α s = Phi (s - zq α)`; `P2 α s = Phi (s - zq (α/2)) + Phi (-s - zq (α/2))`.
- `loss Q k L d₀ c n N d = k (d₀-d)² + L Q(snr)`; `IsBestResponse` = global minimizer on `[0, d₀]`.
- `dstar1 = K1 · (cN)^{-1/(n-2)}`, `K1 = (4 k d₀ / (n (√2 φ(z_α)) L))^{2/(n-2)}`; `Jstar1 = K1^n (cN)^{-2/(n-2)}`.
- `c2 α = 2 zq(α/2) φ(zq(α/2))`; `Jstar2 = K2^n (cN)^{-1/(n-1)}`, `K2 = (2kd₀/(nLc₂))^{1/(n-1)}`.
- Game: `detect P α J = if α = 0 then 0 else P α (√(2J))`; `traderLoss = k(d₀-d)² + L·detect`; `supPay P V C c n N α d = V (detect - α) - C α`; `IsTraderBR`.
- `PowerFamily A P` (Prop structure): level `P α 0 = α`, monotone and continuous on `[0,∞)`, `≤ 1`, uniform saturation, uniform positive gap at every `σ > 0`, and `P α s - α ≤ s`. It is **proved** for both Gaussian powers on `[α_min, ᾱ] ⊂ (0,1/2)` (`oneSided_powerFamily`, `twoSided_powerFamily`), so it is a lemma interface, not an assumption.

## 3. Lean statements (verbatim)

```lean
theorem oneSided_crowding_asymptotics {αmin αbar k L d₀ c n : ℝ} (hαmin : 0 < αmin)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d, IsBestResponse (P1 α) k L d₀ c n N d →
      0 < d ∧ d < d₀ ∧ |d / dstar1 k L d₀ c n N α - 1| < ε ∧
      |info c n N d / Jstar1 k L d₀ c n N α - 1| < ε ∧
      |P1 α (snr c n N d) - α| < ε ∧ |k * (d₀ - d) ^ 2 - k * d₀ ^ 2| < ε

theorem twoSided_crowding_asymptotics {αmin αbar k L d₀ c n : ℝ} (hαmin : 0 < αmin)
    (hαα : αmin ≤ αbar) (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀)
    (hc : 0 < c) (hn : 2 < n) (hstake : k * d₀ ^ 2 < L * (1 - αbar)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∀ d, IsBestResponse (P2 α) k L d₀ c n N d →
      0 < d ∧ d < d₀ ∧
      |d / (2 * k * d₀ / (n * L * c2 α * (c * N))) ^ (1 / (n - 1)) - 1| < ε ∧
      |info c n N d / Jstar2 k L d₀ c n N α - 1| < ε ∧
      |P2 α (snr c n N d) - α| < ε ∧ |k * (d₀ - d) ^ 2 - k * d₀ ^ 2| < ε

theorem oneSided_lowStakes {α k L d₀ c n : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hk : 0 < k)
    (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n) (hlow : L * (1 - α) < k * d₀ ^ 2) :
    (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P1 α) k L d₀ c n N d → d₀ - ε < d) ∧
    (∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P1 α) k L d₀ c n N d →
      1 - η < P1 α (snr c n N d))

theorem gaussian_commitment_selects_zero {αmin αbar k L d₀ c n V cmin : ℝ} {C : ℝ → ℝ}
    (hαmin : 0 < αmin) (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀)
    (hc : 0 < c) (hn : 2 < n) (hstake : k * d₀ ^ 2 < L * (1 - αbar)) (hV : 0 ≤ V)
    (hcmin : 0 < cmin) (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0) :
    ∀ᶠ N : ℕ in atTop, ∀ sel : ℝ → ℝ,
      (∀ α ∈ insert 0 (Icc αmin αbar), IsTraderBR P1 k L d₀ c n N α (sel α)) →
      ∀ α ∈ insert 0 (Icc αmin αbar),
        (IsMaxOn (fun a => supPay P1 V C c n N a (sel a)) (insert 0 (Icc αmin αbar)) α ↔
          α = 0)

theorem gaussian_no_pure_equilibrium {αmin αbar k L d₀ c n V cmin : ℝ} {C : ℝ → ℝ}
    (hαmin : 0 < αmin) (hαα : αmin ≤ αbar) (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L)
    (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n) (hstake : k * d₀ ^ 2 < L * (1 - αbar))
    (hV : 0 ≤ V) (hcmin : 0 < cmin) (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0)
    (hworth : C αmin < V * (1 - αmin)) :
    ∀ᶠ N : ℕ in atTop, ¬ ∃ α ∈ insert 0 (Icc αmin αbar), ∃ d ∈ Icc 0 d₀,
      (∀ α' ∈ insert 0 (Icc αmin αbar), supPay P1 V C c n N α' d ≤ supPay P1 V C c n N α d) ∧
      (∀ d' ∈ Icc 0 d₀, traderLoss P1 k L d₀ c n N α d ≤ traderLoss P1 k L d₀ c n N α d')
```

Supporting results include `twoSided_no_pure_equilibrium` (the same conclusion against the two-sided test) and `oneSided_foc` / `twoSided_foc` (the exact first-order conditions at interior best responses). Non-vacuity is shown by `oneSided_exists_bestResponse` and `twoSided_exists_bestResponse`. The generic results are `uniform_crowding`, `uniform_snr_small`, `uniform_premium_and_distortion`, `bestResponse_pos` (positive spacing for every `N`), `eventually_interior`, `lowStakes_separation`, `stackelberg_collapse`, `commitment_selects_zero` and `no_pure_equilibrium`. The analytic lemmas are `twoSided_deriv_expansion` (`|φ(s-z) - φ(s+z) - c₂ s| ≤ 2s²`), `Phi_hasDerivAt`, `Phi_neg`, `Phi_zero`, `Phi_lipschitz`, `stdPDF_lipschitz`, `stdPDF_deriv_lipschitz`, `Phi_zq` and `zq_antitone`.

## 4. Differences from the paper (each stated explicitly)

1. **Uniformity is stronger than the paper requires.** Part (i) of the paper fixes `α`. The Lean rate theorems hold uniformly over `α ∈ [α_min, ᾱ]` under the uniform margin `k d₀² < L(1-ᾱ)`, which is the "high stakes" hypothesis of part (ii). Taking `α_min = ᾱ = α` recovers the fixed-`α` statement under `L(1-α) > k d₀²`.
2. **"The global minimizer" means "every global minimizer".** The Lean theorems apply to every global minimizer on `[0, d₀]`, and existence is proved. Uniqueness of the minimizer, which the paper's proof sketch obtains from convexity, is **not** proved. The paper's statement does not need it, because the asymptotics hold for every minimizer.
3. **Form of `≍` and `o(1)`.** `δ*_N(1+o(1))` is stated as `|d/δ*_N - 1| < ε` for all large `N`, uniformly in `α`. `J* ≍ N^{-2/(n-2)}` is proved in the sharper form `J_N / (K^n (cN)^{-2/(n-2)}) → 1`, and the two-sided `J* ≍ N^{-1/(n-1)}` as `J_N / (K₂^n (cN)^{-1/(n-1)}) → 1`. The two-sided spacing `≍ N^{-1/(n-1)}` comes with the explicit constant of the written proof.
4. **The two-sided test is a concrete one.** The paper describes the two-sided test abstractly as a "composite-null GLRT" with `P_d(J) - α = c₂J + O(J²)`. Lean instantiates it with the two-sided normal test `Φ(s - z_{α/2}) + Φ(-s - z_{α/2})`, exactly as in the written proof (§4). The expansion `P_d - α = c₂J + O(J²)` is not stated as a separate theorem. The rate uses the derivative expansion `P'(s) = c₂ s + O(s²)` (`twoSided_deriv_expansion`), with the same `c₂ = 2z_{α/2}φ(z_{α/2})`. No general GLRT is formalized.
5. **Monitoring size zero.** The paper's `P_d(0, J)` (a size-0 test) is modeled as `detect P 0 J = 0`, and `C(0) = 0` is the hypothesis `hC0`.
6. **Payoff sign hypothesis.** `hV : 0 ≤ V` (`V_det ≥ 0`) is an explicit hypothesis. The paper uses it implicitly, and in the simultaneous game it already follows from `V(1-α_min) > C(α_min) ≥ c_min > 0` once `α_min < 1`.
7. **"Forcing α* = 0"** is formalized as follows. For every selection of the group's best responses, `α` in `{0} ∪ [α_min, ᾱ]` is an optimal commitment iff `α = 0`. `stackelberg_collapse` additionally proves that the payoff is strictly negative at every positive `α` and every best response.
8. **Not formalized, as instructed and as the paper scopes it.** The paper's "equilibrium requires randomized monitoring (p* > 0) leaving traders indifferent" and the main text's "monitoring is randomized" assert the existence and support of a mixed equilibrium. They are **not** proved. Lean proves only the absence of a pure equilibrium. The tag clause ("verified class tags ... restore δ* = δ₀") is not part of item 16. `traderBR_zero_iff` proves the related fact that at zero detection the unique best response is `d₀`.
9. **The model, not the market.** `J = cNδ^n` and "power depends on the alternative only through J" are the paper's stipulated Gaussian experiment. Lean takes them as the definition of the experiment and does not derive them from the spectral model.

## 5. What remains open

- Uniqueness of the group's global minimizer for large `N` (not needed for the stated asymptotics).
- The existence and support of mixed equilibria (not claimed; requires separate hypotheses).
- The derivation of `J = cNδ^n` and of the Gaussian power envelope from the price-record model. These are outside item 16; the paper stipulates them.
