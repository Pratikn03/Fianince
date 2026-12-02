import PublicationRevision42
import PublicationRevision49a
import PublicationRevision49b
import Mathlib

/-!
# Revision 49: mixed-strategy auditing in the Gaussian monitoring game

Paper 1, main text Theorem `n:crowding`(iii) and online supplement Proposition
`prop:endogenous_supervisor`(ii): "If [the supervisor] moves at the same time as the group and
detection is worth more than its cost, no pure-strategy equilibrium exists for large `N`, so any
equilibrium randomizes monitoring (existence is not shown)."

For the two-sided normal test `P2` (and the one-sided test `P1`) of `PublicationRevision42`:

* `twoSided_mixed_equilibrium`: for all large `N` an equilibrium **exists** in which the
  supervisor monitors at `α_min` with probability `p* ∈ (0, 1)`, provided `α_min` is the cheapest
  positive size (`C(α_min) ≤ C(α)` on `[α_min, ᾱ]`);
* `twoSided_mixed_equilibrium_binary`: with binary monitoring (`α_min = ᾱ`) the same holds
  under exactly the paper's hypotheses;
* `twoSided_simultaneous_game`: no pure equilibrium (Revision 42), every equilibrium randomizes
  monitoring, and one exists;
* `twoSided_no_mixed_equilibrium_of_jump` and `jump_counterexample`: under the paper's
  hypotheses as stated (no regularity of `C`), existence is **false** for a cost that jumps up at
  `α_min`;
* `flatCost_instance`: a concrete satisfiable instance of the existence theorem.
-/

open Filter Set
open scoped Topology

namespace Paper1Revision49

open Paper1Revision42

section Gaussian

variable {αmin αbar k L d₀ c n V cmin : ℝ} {C : ℝ → ℝ}

/-- **Existence, two-sided normal test.** Under `0 < α_min ≤ ᾱ < 1/2`, high stakes
`k d₀² < L (1 - ᾱ)`, `C ≥ c_min > 0` on `[α_min, ᾱ]`, `C(0) = 0`, detection worth more than its
cost `C(α_min) < V (1 - α_min)`, and `α_min` the cheapest positive size, for all large `N` the
simultaneous game has a mixed equilibrium in which the supervisor monitors at `α_min` with
probability `p* ∈ (0, 1)` and the group randomizes between a crowded and a separated spacing. -/
theorem twoSided_mixed_equilibrium (hαmin : 0 < αmin) (hαα : αmin ≤ αbar) (hαbar : αbar < 1 / 2)
    (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) (hcmin : 0 < cmin)
    (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0)
    (hworth : C αmin < V * (1 - αmin)) (hcheap : ∀ α ∈ Icc αmin αbar, C αmin ≤ C α) :
    ∀ᶠ N : ℕ in atTop, ∃ (μ : Mixture (Fin 2) (insert 0 (Icc αmin αbar)))
      (ν : Mixture (Fin 2) (Icc 0 d₀)),
      IsMixedNash (insert 0 (Icc αmin αbar)) P2 k L d₀ c n V C N μ ν ∧
      μ.pt 0 = 0 ∧ μ.pt 1 = αmin ∧ 0 < μ.w 1 ∧ μ.w 1 < 1 ∧
      0 < ν.w 0 ∧ 0 < ν.w 1 ∧ ν.pt 0 < ν.pt 1 :=
  exists_mixed_equilibrium (twoSided_powerFamily hαmin hαα hαbar)
    (twoSided_alphaRegular hαmin hαbar) hαmin hαα hk hL hd₀ hc (by linarith) hstake hcmin hC hC0
    hworth hcheap

/-- **Existence, one-sided test.** -/
theorem oneSided_mixed_equilibrium (hαmin : 0 < αmin) (hαα : αmin ≤ αbar) (hαbar : αbar < 1 / 2)
    (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) (hcmin : 0 < cmin)
    (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0)
    (hworth : C αmin < V * (1 - αmin)) (hcheap : ∀ α ∈ Icc αmin αbar, C αmin ≤ C α) :
    ∀ᶠ N : ℕ in atTop, ∃ (μ : Mixture (Fin 2) (insert 0 (Icc αmin αbar)))
      (ν : Mixture (Fin 2) (Icc 0 d₀)),
      IsMixedNash (insert 0 (Icc αmin αbar)) P1 k L d₀ c n V C N μ ν ∧
      μ.pt 0 = 0 ∧ μ.pt 1 = αmin ∧ 0 < μ.w 1 ∧ μ.w 1 < 1 ∧
      0 < ν.w 0 ∧ 0 < ν.w 1 ∧ ν.pt 0 < ν.pt 1 :=
  exists_mixed_equilibrium (oneSided_powerFamily hαmin hαbar)
    (oneSided_alphaRegular hαmin hαbar) hαmin hαα hk hL hd₀ hc (by linarith) hstake hcmin hC hC0
    hworth hcheap

/-- **Existence with binary monitoring, exactly under the paper's hypotheses.** With
`α_min = ᾱ = α` (the supervisor monitors at size `α` or not at all), `0 < α < 1/2`, high stakes,
`C(α) > 0`, `C(0) = 0` and `C(α) < V (1 - α)`, for all large `N` an equilibrium exists with
monitoring probability `p* ∈ (0, 1)`. -/
theorem twoSided_mixed_equilibrium_binary {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (hk : 0 < k)
    (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n) (hstake : k * d₀ ^ 2 < L * (1 - α))
    (hCα : 0 < C α) (hC0 : C 0 = 0) (hworth : C α < V * (1 - α)) :
    ∀ᶠ N : ℕ in atTop, ∃ (μ : Mixture (Fin 2) (insert 0 (Icc α α)))
      (ν : Mixture (Fin 2) (Icc 0 d₀)),
      IsMixedNash (insert 0 (Icc α α)) P2 k L d₀ c n V C N μ ν ∧
      μ.pt 0 = 0 ∧ μ.pt 1 = α ∧ 0 < μ.w 1 ∧ μ.w 1 < 1 ∧
      0 < ν.w 0 ∧ 0 < ν.w 1 ∧ ν.pt 0 < ν.pt 1 :=
  twoSided_mixed_equilibrium hα le_rfl hα2 hk hL hd₀ hc hn hstake hCα
    (fun β hβ => by rw [le_antisymm hβ.2 hβ.1]) hC0 hworth
    (fun β hβ => by rw [le_antisymm hβ.2 hβ.1])

/-- **Every equilibrium randomizes monitoring, two-sided normal test.** -/
theorem twoSided_equilibrium_randomizes (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) (hV : 0 ≤ V) (hcmin : 0 < cmin)
    (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0)
    (hworth : C αmin < V * (1 - αmin)) :
    ∀ᶠ N : ℕ in atTop, ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
      (μ : Mixture ι (insert 0 (Icc αmin αbar))) (ν : Mixture κ (Icc 0 d₀)),
      IsMixedNash (insert 0 (Icc αmin αbar)) P2 k L d₀ c n V C N μ ν →
      ¬ ∃ α, ∀ i, 0 < μ.w i → μ.pt i = α :=
  equilibrium_randomizes (twoSided_powerFamily hαmin hαα hαbar) hαmin hαα hk hL hd₀ hc
    (by linarith) hstake hV hcmin hC hC0 hworth

/-- **Every equilibrium randomizes monitoring, one-sided test.** -/
theorem oneSided_equilibrium_randomizes (hαmin : 0 < αmin) (hαα : αmin ≤ αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 2 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) (hV : 0 ≤ V) (hcmin : 0 < cmin)
    (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0)
    (hworth : C αmin < V * (1 - αmin)) :
    ∀ᶠ N : ℕ in atTop, ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
      (μ : Mixture ι (insert 0 (Icc αmin αbar))) (ν : Mixture κ (Icc 0 d₀)),
      IsMixedNash (insert 0 (Icc αmin αbar)) P1 k L d₀ c n V C N μ ν →
      ¬ ∃ α, ∀ i, 0 < μ.w i → μ.pt i = α :=
  equilibrium_randomizes (oneSided_powerFamily hαmin hαbar) hαmin hαα hk hL hd₀ hc
    (by linarith) hstake hV hcmin hC hC0 hworth

/-- **Theorem `n:crowding`(iii), simultaneous game, two-sided normal test.** Under the paper's
hypotheses and `C(α_min) ≤ C(α)` on `[α_min, ᾱ]`, for all large `N`: (a) no pure-strategy
equilibrium exists (Revision 42); (b) in every mixed equilibrium the supervisor randomizes;
(c) a mixed equilibrium exists, with monitoring probability `p* ∈ (0, 1)` at `α_min`. -/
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
        0 < ν.w 0 ∧ 0 < ν.w 1 ∧ ν.pt 0 < ν.pt 1) := by
  have hmem : αmin ∈ Icc αmin αbar := ⟨le_rfl, hαα⟩
  have hV : 0 ≤ V := by
    have h1 := hcmin.trans_le (hC αmin hmem)
    by_contra h; push Not at h
    nlinarith
  filter_upwards [twoSided_no_pure_equilibrium hαmin hαα hαbar hk hL hd₀ hc hn hstake hV hcmin hC
      hC0 hworth,
    twoSided_equilibrium_randomizes hαmin hαα hαbar hk hL hd₀ hc hn hstake hV hcmin hC hC0 hworth,
    twoSided_mixed_equilibrium hαmin hαα hαbar hk hL hd₀ hc hn hstake hcmin hC hC0 hworth hcheap]
    with N h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Counterexample to existence, two-sided normal test.** For the cost `jumpCost` (which
satisfies the paper's cost hypotheses, `jumpCost_ge`, `jumpCost_zero`, `jumpCost_min`), for all
large `N` the simultaneous game has no mixed equilibrium. -/
theorem twoSided_no_mixed_equilibrium_of_jump {c₀ γ : ℝ} (hαmin : 0 < αmin) (hαα : αmin < αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n) (hV : 0 < V)
    (hγ : 0 < γ) (hworth : c₀ + γ < V * (1 - αmin)) :
    ∀ᶠ N : ℕ in atTop, ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
      (μ : Mixture ι (insert 0 (Icc αmin αbar))) (ν : Mixture κ (Icc 0 d₀)),
      ¬ IsMixedNash (insert 0 (Icc αmin αbar)) P2 k L d₀ c n V
        (jumpCost αmin c₀ γ (V * (1 / stdPDF (zq (αmin / 2))))) N μ ν := by
  have hφ := stdPDF_pos (zq (αmin / 2))
  exact no_mixed_equilibrium_of_jump (twoSided_powerFamily hαmin hαα.le hαbar)
    (twoSided_mono_alpha hαmin hαbar) (twoSided_lip_alpha hαmin hαbar) (by positivity) hαmin hαα
    hk hd₀ hc hn hV hγ hworth

/-- **Counterexample to existence, one-sided test.** -/
theorem oneSided_no_mixed_equilibrium_of_jump {c₀ γ : ℝ} (hαmin : 0 < αmin) (hαα : αmin < αbar)
    (hαbar : αbar < 1 / 2) (hk : 0 < k) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n) (hV : 0 < V)
    (hγ : 0 < γ) (hworth : c₀ + γ < V * (1 - αmin)) :
    ∀ᶠ N : ℕ in atTop, ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
      (μ : Mixture ι (insert 0 (Icc αmin αbar))) (ν : Mixture κ (Icc 0 d₀)),
      ¬ IsMixedNash (insert 0 (Icc αmin αbar)) P1 k L d₀ c n V
        (jumpCost αmin c₀ γ (V * (1 / stdPDF (zq αmin)))) N μ ν := by
  have hφ := stdPDF_pos (zq αmin)
  exact no_mixed_equilibrium_of_jump (oneSided_powerFamily hαmin hαbar)
    (oneSided_mono_alpha hαmin hαbar) (oneSided_lip_alpha hαmin hαbar) (by positivity) hαmin hαα
    hk hd₀ hc hn hV hγ hworth

end Gaussian

/-! ## Concrete instances -/

/-- The cost of the concrete counterexample: `α_min = 1/10`, `c₀ = γ = 1/10`, `V = 1`. -/
noncomputable def exampleJumpCost : ℝ → ℝ :=
  jumpCost (1 / 10) (1 / 10) (1 / 10) (1 * (1 / stdPDF (zq (1 / 10 / 2))))

/-- **A concrete counterexample to existence.** Take the two-sided normal test with
`α_min = 1/10`, `ᾱ = 1/5`, `k = 1`, `L = 10`, `d₀ = 1`, `c = 1`, `n = 4`, `V = 1` and the cost
`exampleJumpCost` (`C(0) = 0`, `C(1/10) = 1/5`, `C(α) = 1/10 + K (α - 1/10)` otherwise).  Every
hypothesis of the paper's simultaneous-game claim holds (with `c_min = 1/10`); for all large `N`
there is no pure equilibrium (Revision 42), and there is **no mixed equilibrium either**, so the
statement "any equilibrium randomizes monitoring" is vacuous here. -/
theorem jump_counterexample :
    ((0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1 / 5 ∧ (1 / 5 : ℝ) < 1 / 2 ∧
      (1 : ℝ) * 1 ^ 2 < 10 * (1 - 1 / 5) ∧ (2 : ℝ) < 4 ∧
      (∀ α ∈ Icc (1 / 10 : ℝ) (1 / 5), (1 / 10 : ℝ) ≤ exampleJumpCost α) ∧
      exampleJumpCost 0 = 0 ∧ exampleJumpCost (1 / 10) < 1 * (1 - 1 / 10)) ∧
    (∀ᶠ N : ℕ in atTop, ¬ ∃ α ∈ insert 0 (Icc (1 / 10 : ℝ) (1 / 5)), ∃ d ∈ Icc (0 : ℝ) 1,
      (∀ α' ∈ insert 0 (Icc (1 / 10 : ℝ) (1 / 5)),
        supPay P2 1 exampleJumpCost 1 4 N α' d ≤ supPay P2 1 exampleJumpCost 1 4 N α d) ∧
      (∀ d' ∈ Icc (0 : ℝ) 1,
        traderLoss P2 1 10 1 1 4 N α d ≤ traderLoss P2 1 10 1 1 4 N α d')) ∧
    (∀ᶠ N : ℕ in atTop, ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
      (μ : Mixture ι (insert 0 (Icc (1 / 10 : ℝ) (1 / 5)))) (ν : Mixture κ (Icc (0 : ℝ) 1)),
      ¬ IsMixedNash (insert 0 (Icc (1 / 10 : ℝ) (1 / 5))) P2 1 10 1 1 4 1 exampleJumpCost N
        μ ν) := by
  have hφ := stdPDF_pos (zq (1 / 10 / 2))
  have hK : (0 : ℝ) ≤ 1 * (1 / stdPDF (zq (1 / 10 / 2))) := by positivity
  have hge : ∀ α ∈ Icc (1 / 10 : ℝ) (1 / 5), (1 / 10 : ℝ) ≤ exampleJumpCost α :=
    jumpCost_ge (by norm_num) (by norm_num) hK
  have h0 : exampleJumpCost 0 = 0 := jumpCost_zero _ _ _ _
  have hmin : exampleJumpCost (1 / 10) = 1 / 10 + 1 / 10 := jumpCost_min (by norm_num)
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hge, h0,
    by rw [hmin]; norm_num⟩, ?_, ?_⟩
  · exact twoSided_no_pure_equilibrium (cmin := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hge h0 (by rw [hmin]; norm_num)
  · exact twoSided_no_mixed_equilibrium_of_jump (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

/-- A flat monitoring cost: `C(0) = 0` and `C(α) = c₀` for `α ≠ 0`. -/
noncomputable def flatCost (c₀ α : ℝ) : ℝ := if α = 0 then 0 else c₀

/-- **The existence theorem is not vacuous.** With the two-sided normal test, `α_min = 1/10`,
`ᾱ = 1/5`, `k = 1`, `L = 10`, `d₀ = 1`, `c = 1`, `n = 4`, `V = 1` and the flat cost
`C(α) = 1/10` (`α ≠ 0`), for all large `N` the simultaneous game has a mixed equilibrium with
monitoring probability in `(0, 1)`. -/
theorem flatCost_instance :
    ∀ᶠ N : ℕ in atTop, ∃ (μ : Mixture (Fin 2) (insert 0 (Icc (1 / 10 : ℝ) (1 / 5))))
      (ν : Mixture (Fin 2) (Icc (0 : ℝ) 1)),
      IsMixedNash (insert 0 (Icc (1 / 10 : ℝ) (1 / 5))) P2 1 10 1 1 4 1 (flatCost (1 / 10)) N μ ν ∧
      μ.pt 0 = 0 ∧ μ.pt 1 = 1 / 10 ∧ 0 < μ.w 1 ∧ μ.w 1 < 1 ∧
      0 < ν.w 0 ∧ 0 < ν.w 1 ∧ ν.pt 0 < ν.pt 1 := by
  have hflat : ∀ α ∈ Icc (1 / 10 : ℝ) (1 / 5), flatCost (1 / 10) α = 1 / 10 := by
    intro α hα
    have : α ≠ 0 := by linarith [hα.1]
    simp [flatCost, this]
  exact twoSided_mixed_equilibrium (cmin := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun α hα => (hflat α hα).ge) (by simp [flatCost])
    (by rw [hflat _ ⟨le_rfl, by norm_num⟩]; norm_num)
    (fun α hα => by rw [hflat α hα, hflat _ ⟨le_rfl, by norm_num⟩])

end Paper1Revision49
