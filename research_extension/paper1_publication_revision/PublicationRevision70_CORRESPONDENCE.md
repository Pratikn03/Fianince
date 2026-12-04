# PublicationRevision70.lean: correspondence note

Subject: Online Supplement, Proposition S11.2(i) (`prop:endogenous_supervisor`), the low-stakes case for the
two-sided test. Namespace `Paper1Revision70`. The file imports `PublicationRevision54c`.

## Paper statement (quoted)

Online Supplement, Proposition S11.2(i) (`Paper1_JEDC_online_supplement.tex`):

> Conversely, if $\mathcal{L}(1 - \alpha) < c_{\mathrm{d}} \delta_0^2$, full separation prevails
> ($\delta_N^* \to \delta_0$, $P_{\mathrm{d}} \to 1$).

Revision 42 proves this for the one-sided test, and the registers recorded the scope "low stakes for the one-sided
test at a fixed $\alpha$". Every other part of the proposition was already checked for both normal tests
(Revisions 42, 49, 54a and 54c).

## Lean statements (verbatim)

```lean
theorem twoSided_lowStakes {α k L d₀ c n : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hk : 0 < k)
    (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n) (hlow : L * (1 - α) < k * d₀ ^ 2) :
    (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P2 α) k L d₀ c n N d → d₀ - ε < d) ∧
    (∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P2 α) k L d₀ c n N d →
      1 - η < P2 α (snr c n N d))

theorem S11_2_i_lowStakes_twoSided {α k L d₀ c n : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hk : 0 < k)
    (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n) (hlow : L * (1 - α) < k * d₀ ^ 2) :
    (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P2meas α) k L d₀ c n N d → d₀ - ε < d) ∧
    (∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P2meas α) k L d₀ c n N d →
      1 - η < P2meas α (snr c n N d))
```

## Correspondence

| Paper | Lean |
|---|---|
| $\mathcal L$, $c_{\mathrm d}$, $\delta_0$, $c$, $n$, $N$ | `L`, `k`, `d₀`, `c`, `n`, `N` |
| the group's objective $\mathcal L P_{\mathrm d}(\alpha,J)+c_{\mathrm d}(\delta_0-\delta)^2$, $J=cN\delta^n$ | `IsBestResponse (P2 α) k L d₀ c n N d` (Revision 42b) |
| power of the two-sided test, $\Phi(s-z_{\alpha/2})+\Phi(-s-z_{\alpha/2})$, $s=\sqrt{2J}$ | `P2 α (snr c n N d)`; as a rejection probability, `P2meas α` (Revision 54c) |
| $\delta_N^*\to\delta_0$ | `∀ ε > 0, ∀ᶠ N in atTop, ∀ d, IsBestResponse … → d₀ - ε < d` |
| $P_{\mathrm d}\to1$ | `∀ η > 0, ∀ᶠ N in atTop, ∀ d, IsBestResponse … → 1 - η < P2 α (snr c n N d)` |

## What is established

At a fixed size `α ∈ (0, 1/2)` with `L (1 - α) < k d₀²`, every best response of the group to the two-sided test
converges to `d₀` and the detection probability converges to one. With Revision 42 this gives the low-stakes
statement for both normal tests.

## Proof

`lowStakes_separation` (Revision 42b) holds for any power family; `twoSided_powerFamily` (Revision 54a) shows the
two-sided power is one. `P2meas_eq` identifies the formula with the rejection probability of the test.

## Hypotheses and scope

`0 < α < 1/2`, positive `k`, `L`, `d₀`, `c`, `n`, and the low-stakes inequality. The statement is for every best
response, so no uniqueness is assumed. As in the paper, `α` is fixed.

## What is not formalized

Nothing in the proposition is left on paper by this file.

## Axioms

`PublicationRevision70Axioms.lean` prints the axioms of two declarations. Each line lists only `propext`,
`Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by` or `unsafe`, and compiles with warnings as errors.
