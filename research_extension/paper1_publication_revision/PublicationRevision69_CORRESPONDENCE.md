# PublicationRevision69.lean: correspondence note

Subject: Online Supplement, Theorem S10.1(iv) (`thm:questions`), the duality formula for the modulus of a linear
question, over all positive measures on `[0, r̄]`. Namespace `Paper1Revision69`. The file imports
`PublicationRevision68` and Mathlib's files on finite measures, Prokhorov compactness and continuous functions on
a compact space.

## Paper statement (quoted)

Online Supplement, Theorem S10.1 (`Paper1_JEDC_online_supplement.tex`), with
$\omega_L(\delta)=\sup\{F_g(M_1)-F_g(M_0): M_0,M_1\in\mathcal M(\bar r,\bar W),\ \|k_{0:L}(M_1)-k_{0:L}(M_0)\|_2\le\delta\}$:

> (iv) *Exact cost.* For every depth $L$ and $\delta>0$,
> $\omega_L(\delta)=\min_{c\in\mathbb R^L}\{\delta\|c\|_2+\bar W\,\mathcal R(g-p_c)\}$, and
> $\omega_L(0)=2\bar WE_L(g)$.

`CurrentMM.p1_question_modulus_strong_duality_finite` proves the formula on a finite set of memory rates. The
registers listed the general case as proved on paper only.

## Lean statements (verbatim)

```lean
noncomputable def comb (φ : Fin L → C(K, ℝ)) (c : EuclideanSpace ℝ (Fin L)) : C(K, ℝ) := ∑ t, c t • φ t

noncomputable def posRange (h : C(K, ℝ)) : ℝ := max (⨆ x, h x) 0 + max (-(⨅ x, h x)) 0

noncomputable def dualObj (W δ : ℝ) (g : C(K, ℝ)) (φ : Fin L → C(K, ℝ)) (c : EuclideanSpace ℝ (Fin L)) : ℝ :=
  δ * ‖c‖ + W * posRange (g - comb φ c)

def Admissible (W δ : ℝ) (φ : Fin L → C(K, ℝ)) (M0 M1 : Measure K) : Prop :=
  M0 univ ≤ ENNReal.ofReal W ∧ M1 univ ≤ ENNReal.ofReal W ∧
    ∑ t, (∫ x, φ t x ∂M1 - ∫ x, φ t x ∂M0) ^ 2 ≤ δ ^ 2

theorem weak_duality {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 ≤ δ) (g : C(K, ℝ)) (φ : Fin L → C(K, ℝ))
    {M0 M1 : Measure K} (hadm : Admissible W δ φ M0 M1) (c : EuclideanSpace ℝ (Fin L)) :
    ∫ x, g x ∂M1 - ∫ x, g x ∂M0 ≤ dualObj W δ g φ c

theorem strong_duality [Nonempty K] {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 ≤ δ) (g : C(K, ℝ))
    (φ : Fin L → C(K, ℝ)) :
    ∃ M0 M1 : Measure K, Admissible W δ φ M0 M1 ∧
      ∀ d : ℝ, (∀ c, d ≤ dualObj W δ g φ c) → d ≤ ∫ x, g x ∂M1 - ∫ x, g x ∂M0

theorem modulus_isGreatest [Nonempty K] {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 ≤ δ) (g : C(K, ℝ))
    (φ : Fin L → C(K, ℝ)) :
    IsGreatest {v : ℝ | ∃ M0 M1 : Measure K, Admissible W δ φ M0 M1 ∧
        v = ∫ x, g x ∂M1 - ∫ x, g x ∂M0} (⨅ c, dualObj W δ g φ c)

theorem dual_min_attained [Nonempty K] {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 < δ) (g : C(K, ℝ))
    (φ : Fin L → C(K, ℝ)) : ∃ c₀, ∀ c, dualObj W δ g φ c₀ ≤ dualObj W δ g φ c

theorem modulus_eq_min [Nonempty K] {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 < δ) (g : C(K, ℝ))
    (φ : Fin L → C(K, ℝ)) :
    ∃ (M0 M1 : Measure K) (c₀ : EuclideanSpace ℝ (Fin L)), Admissible W δ φ M0 M1 ∧
      (∀ M0' M1' : Measure K, Admissible W δ φ M0' M1' →
        ∫ x, g x ∂M1' - ∫ x, g x ∂M0' ≤ ∫ x, g x ∂M1 - ∫ x, g x ∂M0) ∧
      (∀ c, dualObj W δ g φ c₀ ≤ dualObj W δ g φ c) ∧
      ∫ x, g x ∂M1 - ∫ x, g x ∂M0 = dualObj W δ g φ c₀

noncomputable def power (rbar : ℝ) (t : ℕ) : C(Icc (0 : ℝ) rbar, ℝ) :=
  ⟨fun r => (r : ℝ) ^ t, by fun_prop⟩

theorem thm_questions_iv {rbar : ℝ} (hr : 0 ≤ rbar) (L : ℕ) {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 < δ)
    (g : C(Icc (0 : ℝ) rbar, ℝ)) :
    ∃ (M0 M1 : Measure (Icc (0 : ℝ) rbar)) (c₀ : EuclideanSpace ℝ (Fin L)),
      (M0 univ ≤ ENNReal.ofReal W ∧ M1 univ ≤ ENNReal.ofReal W ∧
        ∑ t : Fin L, (∫ r, (r : ℝ) ^ (t : ℕ) ∂M1 - ∫ r, (r : ℝ) ^ (t : ℕ) ∂M0) ^ 2 ≤ δ ^ 2) ∧
      (∀ M0' M1' : Measure (Icc (0 : ℝ) rbar),
        M0' univ ≤ ENNReal.ofReal W → M1' univ ≤ ENNReal.ofReal W →
        ∑ t : Fin L, (∫ r, (r : ℝ) ^ (t : ℕ) ∂M1' - ∫ r, (r : ℝ) ^ (t : ℕ) ∂M0') ^ 2 ≤ δ ^ 2 →
        ∫ r, g r ∂M1' - ∫ r, g r ∂M0' ≤ ∫ r, g r ∂M1 - ∫ r, g r ∂M0) ∧
      (∀ c : EuclideanSpace ℝ (Fin L),
        δ * Real.sqrt (∑ t, c₀ t ^ 2) + W * posRange (g - comb (fun t : Fin L => power rbar t) c₀) ≤
          δ * Real.sqrt (∑ t, c t ^ 2) + W * posRange (g - comb (fun t : Fin L => power rbar t) c)) ∧
      ∫ r, g r ∂M1 - ∫ r, g r ∂M0 =
        δ * Real.sqrt (∑ t, c₀ t ^ 2) + W * posRange (g - comb (fun t : Fin L => power rbar t) c₀)

theorem thm_questions_iv_inf {rbar : ℝ} (hr : 0 ≤ rbar) (L : ℕ) {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 ≤ δ)
    (g : C(Icc (0 : ℝ) rbar, ℝ)) :
    IsGreatest {v : ℝ | ∃ M0 M1 : Measure (Icc (0 : ℝ) rbar),
        (M0 univ ≤ ENNReal.ofReal W ∧ M1 univ ≤ ENNReal.ofReal W ∧
          ∑ t : Fin L, (∫ r, (r : ℝ) ^ (t : ℕ) ∂M1 - ∫ r, (r : ℝ) ^ (t : ℕ) ∂M0) ^ 2 ≤ δ ^ 2) ∧
        v = ∫ r, g r ∂M1 - ∫ r, g r ∂M0}
      (⨅ c : EuclideanSpace ℝ (Fin L),
        δ * Real.sqrt (∑ t, c t ^ 2) + W * posRange (g - comb (fun t : Fin L => power rbar t) c))

theorem iInf_posRange_eq [Nonempty K] (g : C(K, ℝ)) (φ : Fin L → C(K, ℝ)) (t₀ : Fin L)
    (hone : ∀ x, φ t₀ x = 1) :
    (⨅ c : EuclideanSpace ℝ (Fin L), posRange (g - comb φ c)) =
      2 * ⨅ c : EuclideanSpace ℝ (Fin L), ‖g - comb φ c‖

theorem thm_questions_iv_zero {rbar : ℝ} (hr : 0 ≤ rbar) (L : ℕ) (hL : 1 ≤ L) {W : ℝ} (hW : 0 ≤ W)
    (g : C(Icc (0 : ℝ) rbar, ℝ)) :
    IsGreatest {v : ℝ | ∃ M0 M1 : Measure (Icc (0 : ℝ) rbar),
        (M0 univ ≤ ENNReal.ofReal W ∧ M1 univ ≤ ENNReal.ofReal W ∧
          ∀ t : Fin L, ∫ r, (r : ℝ) ^ (t : ℕ) ∂M1 = ∫ r, (r : ℝ) ^ (t : ℕ) ∂M0) ∧
        v = ∫ r, g r ∂M1 - ∫ r, g r ∂M0}
      (2 * W * ⨅ c : EuclideanSpace ℝ (Fin L), ‖g - comb (fun t : Fin L => power rbar t) c‖)
```

## Correspondence

| Paper | Lean |
|---|---|
| the interval $[0,\bar r]$ | the compact space `Icc (0 : ℝ) rbar` (general statements: any compact Hausdorff space `K`) |
| $M_0,M_1\in\mathcal M(\bar r,\bar W)$ | measures `M0 M1` with `M univ ≤ ENNReal.ofReal W` |
| $k_t(M)=\int r^t\,dM$, $t<L$ | `∫ r, (r : ℝ) ^ (t : ℕ) ∂M`, `t : Fin L` (general: `∫ x, φ t x ∂M`) |
| $\|k_{0:L}(M_1)-k_{0:L}(M_0)\|_2\le\delta$ | `∑ t, (… ∂M1 - … ∂M0) ^ 2 ≤ δ ^ 2` |
| $p_c$ | `comb φ c` |
| $\mathcal R(h)=(\sup h)_++(-\inf h)_+$ | `posRange h` |
| $\delta\|c\|_2+\bar W\mathcal R(g-p_c)$ | `dualObj W δ g φ c`; on `[0, r̄]` written with `Real.sqrt (∑ t, c t ^ 2)` |
| $\omega_L(\delta)$ is a maximum, equal to the minimum of the dual objective | `thm_questions_iv` |
| $E_L(g)=\min_{\deg p<L}\max_{[0,\bar r]}|g-p|$ | `⨅ c, ‖g - comb (fun t => power rbar t) c‖` (the norm of `C(K, ℝ)` is the sup norm) |
| $\omega_L(0)=2\bar WE_L(g)$ | `thm_questions_iv_zero`, for `1 ≤ L` |

## What is established

For every continuous `g`, depth `L`, mass bound `W ≥ 0` and `δ > 0`: an admissible pair of measures and a
coefficient vector exist such that the pair attains the largest answer gap, the vector minimizes the dual
objective, and the two values are equal (`thm_questions_iv`). For `δ ≥ 0` the largest answer gap is attained and
equals the infimum of the dual objective (`thm_questions_iv_inf`). At `δ = 0` and `L ≥ 1` it equals
`2 W̄ E_L(g)` (`thm_questions_iv_zero`). The measures are arbitrary positive Borel measures on `[0, r̄]`; no finite
population is assumed.

## Proof

Weak duality is the first display of the paper's proof. For strong duality the set of pairs of finite measures of
mass at most `W` is compact in the topology of weak convergence (Mathlib's Prokhorov theorem on a compact space),
the map to `(∫ g dM₁ - ∫ g dM₀, (∫ φ_t dM₁ - ∫ φ_t dM₀)_t)` is continuous, and its image is a compact convex subset
of `ℝ × ℝ^L`. Revision 68 (Sion's theorem) is applied on that image. The inner maximum is attained by point
masses at a maximizer and at a minimizer of `g - p_c`. For `δ > 0` the dual objective is continuous and at least
`δ ‖c‖`, so it attains its minimum. At `δ = 0`, `𝓡(h) ≤ 2 ‖h‖_∞`, and subtracting the midrange of `h` (possible
when the constants are among the features) gives a residual with `2 ‖·‖_∞ ≤ 𝓡(h)`.

## Hypotheses and scope

`0 ≤ rbar`, `0 ≤ W`, `g` continuous on `[0, r̄]`. `thm_questions_iv` needs `δ > 0`; `thm_questions_iv_zero` needs
`L ≥ 1`. At `L = 0` the identity `ω_0(0) = 2 W̄ E_0(g)` fails for `g` of one sign (the left side is `W̄ 𝓡(g)`), so the
paper's statement now carries `L ≥ 1`; the same condition `T ≥ 1` is added to part (ii).

## What is not formalized

The statistical parts of (iv) (the lower bound from the Gaussian law of the tap averages and the affine interval)
are covered by the declarations named in the claims register, for finite populations where noted there. The
extended confidence range in (iii) is proved on paper.

## Axioms

`PublicationRevision69Axioms.lean` prints the axioms of ten declarations. Each line lists only `propext`,
`Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by` or `unsafe`, and compiles with warnings as errors.
