# PublicationRevision55b: correspondence note (Supplement Theorem S8.4, `thm:eqhalt`)

Files (new): `PublicationRevision55b.lean` (22 theorems, namespace `Paper1Revision55b`),
`PublicationRevision55bAxioms.lean` (`#print axioms` for all 22). Imports: `CurrentProofs.Paper1HaltKernelBound`,
`CurrentProofs.Paper1EquilibriumExtras`, `Mathlib.Analysis.SpecificLimits.Normed`.
The file compiles through `/home/claude/leanbuild/check.sh` (`-DwarningAsError=true`); every theorem prints
`[propext, Classical.choice, Quot.sound]` in the Axioms file. No `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `unsafe`, `opaque` or `set_option`. No existing file was edited.

Reused, not re-proved: `CurrentMM.p1_halt_kernel_bound` (the termwise bound for `m ≥ 3`),
`CurrentMM.p1_halt_kernel_gap` (the `W/4` gap at lag 0).

## Paper statement (quoted)

> **Theorem (Targeted intervention in equilibrium).** Take the Gauss and Radau pairs of Theorem `thm:eqinv`(iv), with
> total weight $W$, on rates $c+ds$ with $\rho=|c|+|d|<1$. Place them in the market above, with the same dealer rule
> $(\lambda,\hat k)$, the same insider schedule and the same draws.
> (i) The kernels agree for $m\le2$, and $|k^G_m-k^R_m|\le2W\binom m3|d|^3\rho^{m-3}$ for $m\ge3$. Hence
> $\|k^G-k^R\|_1\le2W|d|^3/(1-\rho)^4$.
> (ii) Before any intervention, the price paths differ by at most $\lambda^2T\|k^G-k^R\|_1\|x+z\|$ divided by
> $(1-\lambda\|k^G-\hat k\|_1)(1-\lambda\|k^R-\hat k\|_1)$, which is $O(|d|^3)$. The insider's values differ by $O(|d|^3)$.
> (iii) Halting the largest group leaves kernels $\tfrac W2(c-d\sigma)^m$ (the Gauss weights tie; we remove the group at
> $c+d\sigma$) and $\tfrac W4(c-d)^m$, which differ by $\tfrac W4$ at $m=0$ for every spacing. The post-halt responses
> therefore differ at order one, and so do the post-halt feedback budgets $\sum_mk_m$.

The market (above Theorem `thm:rents`): dates $t=0,\ldots,T-1$, $s_t=p_t-p_{t-1}$, $p_{-1}=0$;
$s_t=\lambda(y_t-\hat f_t)$, $\hat f_t=\sum_{m<t}\hat k_ms_{t-1-m}$; $y=x+z+f$, $f_t=\sum_{m<t}k_ms_{t-1-m}$;
$x=bv$; $J(b)=\Sigma_0(\mathbf 1^\top b-b^\top Ab)$.

## Lean statements (verbatim)

Kernels and part (i):

```lean
noncomputable def kG (W c d σ : ℝ) (m : ℕ) : ℝ := W / 2 * (c + d * σ) ^ m + W / 2 * (c + d * (-σ)) ^ m
```

```lean
noncomputable def kR (W c d : ℝ) (m : ℕ) : ℝ := W / 4 * (c + d * (-1)) ^ m + 3 * W / 4 * (c + d * (1 / 3)) ^ m
```

```lean
theorem kernels_agree_low (W c d σ : ℝ) (hσ : σ ^ 2 = 1 / 3) (m : ℕ) (hm : m ≤ 2) :
    kG W c d σ m = kR W c d m
```

```lean
theorem kernel_gap_le_all (W c d σ : ℝ) (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ) (m : ℕ) :
    |kG W c d σ m - kR W c d m| ≤ 2 * W * (m.choose 3 : ℝ) * |d| ^ 3 * (|c| + |d|) ^ (m - 3)
```

```lean
theorem kernel_gap_l1_le (W c d σ : ℝ) (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ)
    (hρ : |c| + |d| < 1) (T : ℕ) :
    ∑ m ∈ range T, |kG W c d σ m - kR W c d m| ≤ 2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4
```

```lean
theorem kernel_gap_tsum_le (W c d σ : ℝ) (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ)
    (hρ : |c| + |d| < 1) :
    Summable (fun m => |kG W c d σ m - kR W c d m|) ∧
    ∑' m, |kG W c d σ m - kR W c d m| ≤ 2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4
```

The market and part (ii), prices:

```lean
def IsDealerPath (lam : ℝ) (k khat x z : ℕ → ℝ) (T : ℕ) (s : ℕ → ℝ) : Prop :=
  ∀ t < T, s t = lam * ((x t + z t + ∑ m ∈ range t, k m * s (t - 1 - m)) -
    ∑ m ∈ range t, khat m * s (t - 1 - m))
```

```lean
def pricePath (s : ℕ → ℝ) (t : ℕ) : ℝ := ∑ j ∈ range (t + 1), s j
```

```lean
theorem dealerS_isDealerPath (lam : ℝ) (k khat x z : ℕ → ℝ) (T : ℕ) :
    IsDealerPath lam k khat x z T (dealerS lam k khat x z)
```

```lean
theorem dealer_price_diff {lam : ℝ} {kA kB khat x z sA sB : ℕ → ℝ} {T : ℕ} {E : ℝ} (hlam : 0 ≤ lam)
    (hA : IsDealerPath lam kA khat x z T sA) (hB : IsDealerPath lam kB khat x z T sB)
    (hE : ∀ t < T, |x t + z t| ≤ E)
    (hεA : lam * ∑ m ∈ range (T - 1), |kA m - khat m| < 1)
    (hεB : lam * ∑ m ∈ range (T - 1), |kB m - khat m| < 1) :
    ∀ t < T, |pricePath sA t - pricePath sB t| ≤ lam ^ 2 * T * (∑ m ∈ range (T - 1), |kA m - kB m|) * E /
      ((1 - lam * ∑ m ∈ range (T - 1), |kA m - khat m|) *
        (1 - lam * ∑ m ∈ range (T - 1), |kB m - khat m|))
```

```lean
theorem eqhalt_ii_prices (W c d σ lam : ℝ) (khat x z sG sR : ℕ → ℝ) (T : ℕ) (E : ℝ)
    (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ) (hρ : |c| + |d| < 1) (hlam : 0 ≤ lam)
    (hG : IsDealerPath lam (kG W c d σ) khat x z T sG) (hR : IsDealerPath lam (kR W c d) khat x z T sR)
    (hE : ∀ t < T, |x t + z t| ≤ E)
    (hεG : lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m| < 1)
    (hεR : lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m| < 1) :
    ∀ t < T, |pricePath sG t - pricePath sR t| ≤
      lam ^ 2 * T * (∑ m ∈ range (T - 1), |kG W c d σ m - kR W c d m|) * E /
        ((1 - lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m|) *
          (1 - lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m|)) ∧
      |pricePath sG t - pricePath sR t| ≤
      lam ^ 2 * T * (2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4) * E /
        ((1 - lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m|) *
          (1 - lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m|))
```

Part (ii), insider:

```lean
noncomputable def realizedProfit (v : ℝ) (X s : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, (v - pricePath s t) * X t
```

```lean
noncomputable def insiderJ (Sig0 lam : ℝ) (k khat b : ℕ → ℝ) (T : ℕ) : ℝ :=
  Sig0 * (∑ t ∈ range T, b t - ∑ t ∈ range T, b t * pricePath (dealerS lam k khat b (fun _ => 0)) t)
```

```lean
noncomputable def insiderValue (Sig0 lam : ℝ) (k khat : ℕ → ℝ) (T : ℕ) (B : ℝ) : ℝ :=
  sSup ((fun b => insiderJ Sig0 lam k khat b T) '' {b : ℕ → ℝ | ∀ t < T, |b t| ≤ B})
```

```lean
theorem eqhalt_ii_realized (W c d σ lam v : ℝ) (khat X z sG sR : ℕ → ℝ) (T : ℕ) (E : ℝ)
    (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ) (hρ : |c| + |d| < 1) (hlam : 0 ≤ lam)
    (hG : IsDealerPath lam (kG W c d σ) khat X z T sG) (hR : IsDealerPath lam (kR W c d) khat X z T sR)
    (hE : ∀ t < T, |X t + z t| ≤ E)
    (hεG : lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m| < 1)
    (hεR : lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m| < 1) :
    |realizedProfit v X sG T - realizedProfit v X sR T| ≤
      (∑ t ∈ range T, |X t|) * (lam ^ 2 * T * (2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4) * E /
        ((1 - lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m|) *
          (1 - lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m|)))
```

```lean
theorem eqhalt_ii_schedule (W c d σ lam Sig0 : ℝ) (khat b : ℕ → ℝ) (T : ℕ) (Eb : ℝ)
    (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ) (hρ : |c| + |d| < 1) (hlam : 0 ≤ lam)
    (hSig0 : 0 ≤ Sig0) (hb : ∀ t < T, |b t| ≤ Eb)
    (hεG : lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m| < 1)
    (hεR : lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m| < 1) :
    |insiderJ Sig0 lam (kG W c d σ) khat b T - insiderJ Sig0 lam (kR W c d) khat b T| ≤
      Sig0 * ((∑ t ∈ range T, |b t|) * (lam ^ 2 * T * (2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4) * Eb /
        ((1 - lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m|) *
          (1 - lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m|))))
```

```lean
theorem eqhalt_ii_value_sup (W c d σ lam Sig0 : ℝ) (khat : ℕ → ℝ) (T : ℕ) (B : ℝ)
    (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ) (hρ : |c| + |d| < 1) (hlam : 0 ≤ lam)
    (hSig0 : 0 ≤ Sig0) (hB : 0 ≤ B)
    (hεG : lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m| < 1)
    (hεR : lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m| < 1) :
    |insiderValue Sig0 lam (kG W c d σ) khat T B - insiderValue Sig0 lam (kR W c d) khat T B| ≤
      Sig0 * (T * B * (lam ^ 2 * T * (2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4) * B /
        ((1 - lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m|) *
          (1 - lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m|))))
```

```lean
theorem eqhalt_ii_values (W c d σ lam Sig0 : ℝ) (khat bG bR : ℕ → ℝ) (T : ℕ) (B : ℝ)
    (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ) (hρ : |c| + |d| < 1) (hlam : 0 ≤ lam)
    (hSig0 : 0 ≤ Sig0) (hbG : ∀ t < T, |bG t| ≤ B) (hbR : ∀ t < T, |bR t| ≤ B)
    (hoptG : ∀ b, insiderJ Sig0 lam (kG W c d σ) khat b T ≤ insiderJ Sig0 lam (kG W c d σ) khat bG T)
    (hoptR : ∀ b, insiderJ Sig0 lam (kR W c d) khat b T ≤ insiderJ Sig0 lam (kR W c d) khat bR T)
    (hεG : lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m| < 1)
    (hεR : lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m| < 1) :
    |insiderJ Sig0 lam (kG W c d σ) khat bG T - insiderJ Sig0 lam (kR W c d) khat bR T| ≤
      Sig0 * (T * B * (lam ^ 2 * T * (2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4) * B /
        ((1 - lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m|) *
          (1 - lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m|))))
```

Part (iii):

```lean
theorem posthalt_kernels (W c d σ : ℝ) (m : ℕ) :
    kG W c d σ m - W / 2 * (c + d * σ) ^ m = W / 2 * (c - d * σ) ^ m ∧
    kR W c d m - 3 * W / 4 * (c + d * (1 / 3)) ^ m = W / 4 * (c - d) ^ m
```

```lean
theorem eqhalt_iii_budgets (W c d σ : ℝ) (hW : 0 < W) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hρ : |c| + |d| < 1) :
    HasSum (fun m : ℕ => W / 2 * (c - d * σ) ^ m) (W / 2 / (1 - (c - d * σ))) ∧
    HasSum (fun m : ℕ => W / 4 * (c - d) ^ m) (W / 4 / (1 - (c - d))) ∧
    W / 2 * (c - d * σ) ^ 0 - W / 4 * (c - d) ^ 0 = W / 4 ∧
    (|d| ≤ (1 - c) / 4 → 2 * W / (25 * (1 - c)) ≤ W / 2 / (1 - (c - d * σ)) - W / 4 / (1 - (c - d)))
```

```lean
theorem eqhalt_iii_response (W c d σ lam : ℝ) (khat sG sR : ℕ → ℝ)
    (hG : IsDealerPath lam (fun m => W / 2 * (c - d * σ) ^ m) khat (fun t => if t = 0 then 1 else 0)
      (fun _ => 0) 2 sG)
    (hR : IsDealerPath lam (fun m => W / 4 * (c - d) ^ m) khat (fun t => if t = 0 then 1 else 0)
      (fun _ => 0) 2 sR) :
    pricePath sG 1 - pricePath sR 1 = lam ^ 2 * (W / 4)
```

## Norms fixed in Lean for part (ii)

* Kernels: `ℓ¹` over the lags that the horizon uses, `∑_{m<T-1} |·|` (the paper's `ε=∑_{m≤T-2}|Δk_m|`), bounded
  by the full `ℓ¹` bound `2W|d|³/(1-ρ)⁴` of part (i).
* Flows: `E` is any bound on `sup_{t<T} |x_t + z_t|` (sup norm).
* Prices: the bound is for `|p^G_t - p^R_t|` at every date `t < T` (sup norm over dates).
* Hypotheses `hεG`, `hεR`: `λ‖k^G - k̂‖₁ < 1` and `λ‖k^R - k̂‖₁ < 1`, i.e. the two denominators of the paper's
  bound are positive (needed for the bound to mean anything; the paper uses them implicitly).

So the Lean bound is `sup_t|p^G_t-p^R_t| ≤ λ²T‖k^G-k^R‖₁‖x+z‖_∞ / ((1-λ‖k^G-k̂‖₁)(1-λ‖k^R-k̂‖₁))`. The paper does not
name its norm; with the sup norm on both sides the displayed bound is what is proved. If the paper's `‖·‖` is the
Euclidean norm on both sides, the Lean statement gives the paper's right-hand side for the sup of the price gap
(`‖x+z‖_∞ ≤ ‖x+z‖₂`), and the Euclidean norm of the price gap up to an extra factor `√T`.
`dealerS_isDealerPath` shows the market path exists for every input (so `IsDealerPath` is satisfiable).

## Differences from the paper, and what remains open

1. **Part (i): closed.** `σ` is any number with `σ² = 1/3`, `σ ≥ 0`. The `ℓ¹` bound is proved for every finite
   horizon and as a `tsum` with summability.
2. **Part (ii), prices: closed** in the norms above, for the Gauss/Radau pair and for any two kernels
   (`dealer_price_diff`).
3. **Part (ii), insider's values.** `insiderJ` is the paper's `J(b)` written as
   `Σ₀(∑ b_t - ∑ b_t p_t(b))` with `p(b)` the price path generated by the flow `b` and no noise; the expectation step
   that produces this formula (`E v = 0`, `v ⊥ z`, Theorem `thm:rents`(i)) is taken from the paper and not re-derived
   probabilistically here. Proved: the realized profits of a common schedule under common draws differ by an
   explicit `O(|d|³)` bound (`eqhalt_ii_realized`); `J` of a common schedule differs by `O(|d|³)`
   (`eqhalt_ii_schedule`); the values `sup {J(b) : |b_t| ≤ B}` over schedules bounded by `B` differ by
   `Σ₀·T·B·(λ²T·2W|d|³/(1-ρ)⁴·B)/((1-λε_G)(1-λε_R))`, with no assumption that optimal schedules exist
   (`eqhalt_ii_value_sup`); and the unconstrained optimal values differ by the same bound whenever optimal schedules
   exist in both economies and are bounded by `B` (`eqhalt_ii_values`). **Left on paper:** that the unconstrained
   optimal schedules exist and are bounded by a constant independent of `d` (the `Q ≻ 0` perturbation argument of
   Theorem `thm:rents`(ii)); without it the Lean statement for the unconstrained value is conditional on those two
   facts.
4. **Part (iii): closed with one correction to the wording.** The post-halt kernels are `(W/2)(c-dσ)^m` and
   `(W/4)(c-d)^m` (`posthalt_kernels`); they differ by `W/4` at lag 0 for every spacing
   (`CurrentMM.p1_halt_kernel_gap`); the budgets are the geometric sums `(W/2)/(1-(c-dσ))` and `(W/4)/(1-(c-d))`
   (`HasSum`), and they differ by at least `2W/(25(1-c))`, a positive constant that does not depend on `d`, whenever
   `|d| ≤ (1-c)/4` (`eqhalt_iii_budgets`). The restriction to small `|d|` cannot be dropped: the two budgets are equal
   at the single spacing `d = -(1-c)/(2-σ)` (for example `c = 0`, `d ≈ -0.70`, which satisfies `ρ < 1`). So "the
   post-halt feedback budgets differ at order one" is true for small spacings (the regime of the theorem), not "for
   every spacing"; the kernel gap `W/4` at lag 0 is for every spacing. Responses: with the same dealer rule, a unit
   insider impulse at date 0 moves the date-1 price by amounts that differ by exactly `λ²W/4`, for every `d`
   (`eqhalt_iii_response`).

**Status: (i) FULLY, (ii) prices FULLY (norms as stated), (ii) values PARTIALLY (point 3), (iii) FULLY (with the
small-spacing condition for budgets).**

## Update (2 December 2026)

The paper's Theorem S8.4(iii) now says that the post-halt budgets differ at order one for `|d| ≤ (1 - c)/4`
(point 4); the register lists the unconstrained values of (ii) as on paper.
