# Revision 49 correspondence note: existence of a randomized-monitoring equilibrium, and the unique minimizer

**Files.**
- `PublicationRevision49a.lean` has the generic results: mixed strategies, the equilibrium definition, the connectedness step, existence, "every equilibrium randomizes", and the counterexample.
- `PublicationRevision49b.lean` covers the Gaussian powers as functions of the size α, and the uniqueness of the group's minimizer.
- `PublicationRevision49.lean` has the Gaussian instantiations, the combined statement of Theorem `n:crowding`(iii), and the concrete instances.
- Each file has an `*Axioms.lean` receipt.

Namespace `Paper1Revision49`; it builds on `Paper1Revision42` (Revisions 42, 42a and 42b). Lean 4.34.1 with the pinned Mathlib. Every file is compiled only through `check.sh` (`-DwarningAsError=true`).

**Audit.** There is no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque` or `set_option`. All 68 theorems report `#print axioms` = `[propext, Classical.choice, Quot.sound]`.

## 1. Paper statements

**Main text, Theorem `n:crowding`(iii)** (Paper1_JEDC_main.tex, l. 577):

> If the supervisor chooses its monitoring level at a positive cost and commits to it first, then under high stakes its net payoff from monitoring is negative for large $N$ and it does not monitor. If it moves at the same time as the group and detection is worth more than its cost, no pure-strategy equilibrium exists for large $N$, so any equilibrium randomizes monitoring (existence is not shown).

**Supplement, Proposition `prop:endogenous_supervisor`** (Paper1_JEDC_online_supplement.tex, l. 1213). The setting:

> suppose the supervisor chooses monitoring size $\alpha \in \{0\} \cup [\alpha_{\min}, \bar{\alpha}]$ ($0 < \alpha_{\min} \le \bar\alpha < 1/2$) at cost $C(\alpha) \ge c_{\min} > 0$ on $[\alpha_{\min}, \bar{\alpha}]$ ($C(0) = 0$) to maximize $V_{\mathrm{det}}(P_{\mathrm{d}}(\alpha, J) - \alpha) - C(\alpha)$, while the untagged group chooses $\delta \in [0, \delta_0]$ to minimize $L P_{\mathrm{d}}(\alpha, J) + k(\delta_0 - \delta)^2$.

Part (i) speaks of "the global minimizer for large $N$". Part (ii) reads:

> In a simultaneous-move game with $V_{\mathrm{det}}(1 - \alpha_{\min}) > C(\alpha_{\min})$ ($V_{\mathrm{det}} > c_{\min}$), no pure-strategy Nash equilibrium exists for large $N$, so any equilibrium randomizes monitoring.

The proof ends: "hence no pure Nash equilibrium exists, and any equilibrium randomizes monitoring (existence is not shown)."

## 2. Lean objects

The game is the one in Revision 42, unchanged:

- `supPay P V C c n N α d = V (detect P α (info c n N d) - α) - C α`.
- `traderLoss P k L d₀ c n N α d = k (d₀ - d)² + L · detect P α (info c n N d)`.
- `detect P 0 J = 0`.
- The supervisor's strategy set is `A = insert 0 (Icc αmin αbar)` and the group's is `Icc 0 d₀`.
- The tests are `P1 α s = Φ(s - z_α)` and the two-sided normal test `P2 α s = Φ(s - z_{α/2}) + Φ(-s - z_{α/2})`, with `s = √(2J)` and `J = c N d^n`.

New definitions (verbatim):

```lean
structure Mixture (ι : Type) [Fintype ι] (S : Set ℝ) where
  w : ι → ℝ
  pt : ι → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1
  pt_mem : ∀ i, pt i ∈ S

noncomputable def exp (m : Mixture ι S) (f : ℝ → ℝ) : ℝ := ∑ i, m.w i * f (m.pt i)

def IsMixedNash (A : Set ℝ) (P : ℝ → ℝ → ℝ) (k L d₀ c n V : ℝ) (C : ℝ → ℝ) (N : ℕ)
    (μ : Mixture ι A) (ν : Mixture κ (Icc 0 d₀)) : Prop :=
  (∀ α' ∈ A, ν.exp (fun d => supPay P V C c n N α' d) ≤
      μ.exp (fun α => ν.exp (fun d => supPay P V C c n N α d))) ∧
  (∀ d' ∈ Icc 0 d₀, μ.exp (fun α => ν.exp (fun d => traderLoss P k L d₀ c n N α d)) ≤
      μ.exp (fun α => traderLoss P k L d₀ c n N α d'))

structure AlphaRegular (αmin αbar : ℝ) (P : ℝ → ℝ → ℝ) : Prop where
  small : ∀ ε > 0, ∃ σ > 0, ∀ α ∈ Icc αmin αbar, ∀ s, 0 ≤ s → s ≤ σ →
    (P α s - α) - (P αmin s - αmin) ≤ ε * (α - αmin)
  large : ∀ ε > 0, ∃ S, ∀ α ∈ Icc αmin αbar, ∀ s, S ≤ s →
    P α s - P αmin s ≤ ε * (α - αmin)

noncomputable def jumpCost (αmin c₀ γ K α : ℝ) : ℝ :=
  if α = 0 then 0 else if α = αmin then c₀ + γ else c₀ + K * (α - αmin)
```

**`IsMixedNash` is the standard condition.** No pure deviation by either player gains against the opponent's mixture. `IsMixedNash.no_mixed_deviation` proves that no finitely supported mixed deviation gains either.

**`AlphaRegular` is not assumed in the Gaussian results.** It is **proved** for both Gaussian powers on `[αmin, αbar] ⊂ (0, 1/2)`: see `oneSided_alphaRegular` and `twoSided_alphaRegular`. Those proofs use the explicit bounds `φ(z_{αmin})(z_{αmin} - z_α) ≤ α - αmin` (`zq_gap`) and `φ(x) ≤ 1/x`.

## 3. Main Lean statements (verbatim)

```lean
theorem twoSided_simultaneous_game (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) (hcmin : 0 < cmin)
    (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0)
    (hworth : C αmin < V * (1 - αmin)) (hcheap : ∀ α ∈ Icc αmin αbar, C αmin ≤ C α) :
    ∀ᶠ N : ℕ in atTop,
      (¬ ∃ α ∈ insert 0 (Icc αmin αbar), ∃ d ∈ Icc 0 d₀,
        (∀ α' ∈ insert 0 (Icc αmin αbar), supPay P2 V C c n N α' d ≤ supPay P2 V C c n N α d) ∧
        (∀ d' ∈ Icc 0 d₀, traderLoss P2 k L d₀ c n N α d ≤ traderLoss P2 k L d₀ c n N α d')) ∧
      (∀ (ι κ : Type) [Fintype ι] [Fintype κ]
        (μ : Mixture ι (insert 0 (Icc αmin αbar))) (ν : Mixture κ (Icc 0 d₀)),
        IsMixedNash (insert 0 (Icc αmin αbar)) P2 k L d₀ c n V C N μ ν →
        ¬ ∃ α, ∀ i, 0 < μ.w i → μ.pt i = α) ∧
      (∃ (μ : Mixture (Fin 2) (insert 0 (Icc αmin αbar))) (ν : Mixture (Fin 2) (Icc 0 d₀)),
        IsMixedNash (insert 0 (Icc αmin αbar)) P2 k L d₀ c n V C N μ ν ∧
        μ.pt 0 = 0 ∧ μ.pt 1 = αmin ∧ 0 < μ.w 1 ∧ μ.w 1 < 1 ∧
        0 < ν.w 0 ∧ 0 < ν.w 1 ∧ ν.pt 0 < ν.pt 1)

theorem twoSided_mixed_equilibrium_binary {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (hk : 0 < k)
    (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n) (hstake : k * d₀ ^ 2 < L * (1 - α))
    (hCα : 0 < C α) (hC0 : C 0 = 0) (hworth : C α < V * (1 - α)) :
    ∀ᶠ N : ℕ in atTop, ∃ (μ : Mixture (Fin 2) (insert 0 (Icc α α)))
      (ν : Mixture (Fin 2) (Icc 0 d₀)),
      IsMixedNash (insert 0 (Icc α α)) P2 k L d₀ c n V C N μ ν ∧
      μ.pt 0 = 0 ∧ μ.pt 1 = α ∧ 0 < μ.w 1 ∧ μ.w 1 < 1 ∧
      0 < ν.w 0 ∧ 0 < ν.w 1 ∧ ν.pt 0 < ν.pt 1

theorem no_mixed_equilibrium_of_jump (hF : PowerFamily (Icc αmin αbar) P)
    (hmonoα : ∀ α ∈ Icc αmin αbar, ∀ s, 0 ≤ s → P αmin s ≤ P α s)
    (hM : ∀ α ∈ Icc αmin αbar, ∀ s, 0 ≤ s → P α s - P αmin s ≤ M * (α - αmin))
    (hM0 : 0 ≤ M) (hαmin : 0 < αmin) (hαα : αmin < αbar) (hk : 0 < k) (hd₀ : 0 < d₀)
    (hc : 0 < c) (hn : 0 < n) (hV : 0 < V) (hγ : 0 < γ) (hworth : c₀ + γ < V * (1 - αmin)) :
    ∀ᶠ N : ℕ in atTop, ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
      (μ : Mixture ι (insert 0 (Icc αmin αbar))) (ν : Mixture κ (Icc 0 d₀)),
      ¬ IsMixedNash (insert 0 (Icc αmin αbar)) P k L d₀ c n V
        (jumpCost αmin c₀ γ (V * M)) N μ ν

theorem twoSided_theMinimizer {αmin αbar k L d₀ c n : ℝ} (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ α ∈ Icc αmin αbar, ∃ d, IsBestResponse (P2 α) k L d₀ c n N d ∧
      (∀ d', IsBestResponse (P2 α) k L d₀ c n N d' → d' = d) ∧
      0 < d ∧ d < d₀ ∧
      |d / (2 * k * d₀ / (n * L * c2 α * (c * N))) ^ (1 / (n - 1)) - 1| < ε ∧
      |info c n N d / Jstar2 k L d₀ c n N α - 1| < ε ∧
      |P2 α (snr c n N d) - α| < ε ∧ |k * (d₀ - d) ^ 2 - k * d₀ ^ 2| < ε
```

**One-sided analogues.** The same results hold for the one-sided test:
- `oneSided_mixed_equilibrium` and `oneSided_equilibrium_randomizes`;
- `oneSided_no_mixed_equilibrium_of_jump` and `oneSided_theMinimizer`;
- `oneSided_existsUnique` and `twoSided_existsUnique` (the `∃!` form of the minimizer).

**Generic versions.** The statements for any `PowerFamily`, plus `AlphaRegular` where needed, are:
- `exists_mixed_equilibrium`;
- `equilibrium_randomizes`;
- `no_mixed_equilibrium_of_jump`.

**Non-vacuity.**
- `flatCost_instance` is a concrete parameter set where the existence theorem applies. It has `α_min = 1/10`, `ᾱ = 1/5`, `k = 1`, `L = 10`, `d₀ = 1`, `c = 1`, `n = 4`, `V = 1`, and `C ≡ 1/10` off zero.
- `jump_counterexample` is a concrete parameter set where every paper hypothesis holds and no equilibrium exists.

## 4. Proof outline (existence)

**Reduction to one number.**
- The supervisor plays `(1-p) δ₀ + p δ_{α_min}`.
- The group's expected cost is then `f(p, d) = k (d₀ - d)² + L p P(α_min, s(d))`. This is the Revision 42 problem with stakes `Lp`.
- The supervisor's gain from `α_min` at `d` is `G(d) = V (P(α_min, s(d)) - α_min) - C(α_min)`.

**Intermediate-value step (`exists_crossing`).**
- Let `T₁ = {p ∈ [0,1] : some minimizer of f(p, ·) has G ≥ 0}` and `T₂ = {p ∈ [0,1] : some minimizer has G ≤ 0}`.
- Both sets are closed: each is the projection of a compact set.
- They cover `[0, 1]`, since minimizers exist.
- `T₁ ∋ 0` and `T₂ ∋ 1`.
- `[0, 1]` is connected, so the two sets meet at some `p*`. This is the IVT in the form that tolerates a jumping best-response correspondence.

**Large-N facts.**
- (a) If `p ≤ p_lo = k d₀²/(4L)`, every minimizer has `d ≥ d₀/2`, hence a huge signal and `G ≥ W/2 > 0`, where `W = V(1-α_min) - C(α_min)`. So `p* > p_lo`.
- (b) At `p = 1`, every minimizer gives `G < 0` (Revision 42 `stackelberg_collapse`). So `p* < 1`.
- (c) Dichotomy for `p ≥ p_lo`: a minimizer with signal `≥ σ` has `d ≥ d₀ g/8`, hence signal `≥ S`.

**Consequences.**
- At `p*` the two minimizers are a crowded one `d₂` (signal `< σ`, `G ≤ -c_min/2`) and a separated one `d₁ > d₂` (signal `≥ S`, `G ≥ W/2`).
- The group mixes with weight `q = -G(d₂)/(G(d₁) - G(d₂)) ∈ (0, 1)`. This makes the supervisor indifferent, and `q ≥ c_min/(2V)`.

**Deviation to `α ∈ (α_min, ᾱ]`.**
- By `AlphaRegular`, the premium change is at most `ε (α - α_min)` at the crowded point.
- It is at most `(ε - 1)(α - α_min)` at the separated point.
- The expected change is at most `(α - α_min)(ε - q) ≤ 0`.
- Adding `C(α) ≥ C(α_min)` gives no profitable deviation.

## 5. Differences from the paper (each explicit)

1. **Extra hypothesis for existence: `hcheap : ∀ α ∈ [α_min, ᾱ], C(α_min) ≤ C(α)`.** The paper assumes no regularity of `C`.
   - The hypothesis holds automatically for binary monitoring (`α_min = ᾱ`; see `twoSided_mixed_equilibrium_binary`, which uses exactly the paper's hypotheses) and for every nondecreasing `C`.
   - It is satisfiable (`flatCost_instance`).
   - Some condition of this kind is necessary; see item 2.

2. **Under the paper's hypotheses as stated, existence is false (counterexample).**
   - The cost `jumpCost α_min c₀ γ K` sets `C(0) = 0`, `C(α_min) = c₀ + γ`, and `C(α) = c₀ + K(α - α_min)` otherwise, with `K = V/φ(z_{α_min/2})` for `P2` (`V/φ(z_{α_min})` for `P1`).
   - It satisfies `C ≥ c_min = c₀ > 0` on `[α_min, ᾱ]`, `C(0) = 0` and `C(α_min) < V(1 - α_min)`.
   - Because the power is `K/V`-Lipschitz in `α` and nondecreasing in `α`, the supervisor's expected payoff against **every** group mixture is strictly below `F = V(E_ν P(α_min) - α_min) - c₀` at every `α ∈ [α_min, ᾱ]`. Yet it comes arbitrarily close to `F` as `α ↓ α_min`.
   - So the supervisor has no best response when monitoring is attractive, and its only possible best response otherwise is `0`.
   - If the supervisor plays `0`, the group plays `d₀`, and then `F > 0` for large `N`. This is a contradiction.
   - `jump_counterexample` instantiates this with `α_min = 1/10`, `ᾱ = 1/5`, `k = 1`, `L = 10`, `d₀ = c = V = 1`, `n = 4` and `c₀ = γ = 1/10`. It proves every hypothesis (including high stakes and `n > 2`), Revision 42's "no pure equilibrium", and "no mixed equilibrium".
   - In that instance, "any equilibrium randomizes monitoring" is true only vacuously. The cause is the failure of lower semicontinuity of `C` at `α_min`.
   - The paper's current wording ("existence is not shown") is therefore accurate. A claim of existence needs a condition on `C`.

3. **Mixed strategies are finitely supported** (`Fintype`-indexed `Mixture`).
   - The constructed equilibrium uses two points for each player.
   - `equilibrium_randomizes` (every equilibrium randomizes) and the counterexample quantify over all finitely supported mixtures of both players, so the group may randomize.
   - Measure-valued mixed strategies are not formalized. The constructed equilibrium is also an equilibrium against measure-valued deviations whenever the payoffs are integrable, because each such deviation is an average of pure ones. That last step is not machine-checked.

4. **"Monitoring is randomized" is formalized as follows.** In the constructed equilibrium the supervisor puts weight `p* = μ.w 1 ∈ (0, 1)` on `α_min` and `1 - p*` on `0`. In every equilibrium the supervisor's mixture is not concentrated on a single size. The proof also gives `p* > k d₀²/(4L)`, but that bound is not part of the statement.

5. **The group also randomizes in the constructed equilibrium.** It mixes between a crowded and a strictly larger separated spacing and is indifferent between them. This matches the paper's "leaving traders indifferent". Whether every equilibrium has a randomizing group is **not** proved.

6. **No uniqueness of equilibrium** is claimed or proved. The equilibrium is not characterized beyond the statement, and `p*` has no closed form.

7. **"For large N"** is `∀ᶠ N in atTop`. The thresholds are not explicit.

8. **The exponent.** The generic theorems need only `0 < n`. The Gaussian statements use the paper's `n > 2`, which is needed for uniqueness and for Revision 42's interior results.

9. **Uniqueness of the group's minimizer (closes Revision 42, difference 2).**
   - Under high stakes, for all large `N` and uniformly over `α ∈ [α_min, ᾱ]`, the global minimizer on `[0, d₀]` is unique (`oneSided_unique`, `twoSided_unique`, `*_existsUnique`). The Revision 42 asymptotics therefore hold for **the** minimizer (`*_theMinimizer`).
   - The proof does not use convexity. Every minimizer is interior with signal `s < z_ᾱ` (respectively `z_{ᾱ/2}`). On that region the marginal-detection factor `φ(s - z)` (respectively `φ(s - w) - φ(s + w)`) is nondecreasing in `d`, while `2k(d₀ - d)` strictly decreases. So two first-order points cannot coexist (`foc_strict`).
   - For a fixed `α`, as in the paper's (i), take `α_min = ᾱ = α`.
   - Uniqueness in the low-stakes regime is **not** proved.

10. **`V ≥ 0`** is not a hypothesis of the existence theorem; it is derived from `hworth` and `c_min > 0`.

## 6. Possible manuscript wording (not applied; the manuscript was not edited)

> (iii) … If it moves at the same time as the group and detection is worth more than its cost, no pure-strategy equilibrium exists for large $N$ and every equilibrium randomizes monitoring. If, in addition, the smallest positive monitoring level is the cheapest (as with binary monitoring), an equilibrium exists for large $N$. In it the supervisor monitors with probability $p^* \in (0,1)$, and the group mixes between crowding and separating. Without some such condition on $C$, an equilibrium need not exist.

## 7. What remains open

- Existence for a general continuous (or lower semicontinuous) `C` whose minimizer of `C(α)/(1 - α)` is not `α_min`. Glicksberg's theorem should give it, since the payoffs are continuous on compact strategy sets when `C` and `z_α` are continuous. Mathlib has no Glicksberg or Kakutani theorem, and this case is not attempted.
- The uniqueness or structure of equilibria, and whether the group randomizes in every equilibrium.
- Measure-valued mixed strategies (see item 3).
- Uniqueness of the minimizer under low stakes.
- The derivation of `J = cNδ^n` and of the Gaussian power from the price-record model. This is outside the item, as in Revision 42.

## 8. Compilation (all through `/home/claude/leanbuild/check.sh`, final run)

| Command | Exit |
|---|---|
| `check.sh …/PublicationRevision49a.lean -o /home/claude/leanbuild/olean/PublicationRevision49a.olean` | 0 |
| `check.sh …/PublicationRevision49b.lean -o /home/claude/leanbuild/olean/PublicationRevision49b.olean` | 0 |
| `check.sh …/PublicationRevision49.lean -o /home/claude/leanbuild/olean/PublicationRevision49.olean` | 0 |
| `check.sh …/PublicationRevision49aAxioms.lean` | 0 (31 theorems, all `[propext, Classical.choice, Quot.sound]`) |
| `check.sh …/PublicationRevision49bAxioms.lean` | 0 (27 theorems, same) |
| `check.sh …/PublicationRevision49Axioms.lean` | 0 (10 theorems, same) |

Here `…` = `/home/claude/fianince/research_extension/paper1_publication_revision`.
