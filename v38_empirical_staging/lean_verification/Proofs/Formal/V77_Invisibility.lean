import Mathlib

/-!
# prop:mf_invisibility (ii): internal netting leaves the public tape unchanged

Part (i) (dormant sleeves) is `MFSmoothClarke.tape_eq_of_dormant`, `tape_law_eq_of_dormant`.
-/

open MeasureTheory

namespace V77Invisibility

variable {Ω : Type*} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Public path of (price, flow): `Q_t = ξ_t + Σ_j u_j(t, ω, history)`, `p_t = Φ_t(ω, Q_t, history)`. -/
noncomputable def path (Φ : ℕ → Ω → ℝ → (ℕ → ℝ × ℝ) → ℝ) (ξ : ℕ → Ω → ℝ)
    (u : ι → ℕ → Ω → (ℕ → ℝ × ℝ) → ℝ) : ℕ → Ω → ℕ → ℝ × ℝ
  | 0, _ => 0
  | t + 1, ω =>
    let h := path Φ ξ u t ω
    let Q := ξ t ω + ∑ j, u j t ω h
    Function.update h t (Φ t ω Q h, Q)

/-- Partitioning or recombining flow into internal sleeves with the same sum (at every date and
history) leaves the path unchanged, hence its law. -/
theorem netting_invisible [MeasurableSpace Ω] (P : Measure Ω)
    (Φ : ℕ → Ω → ℝ → (ℕ → ℝ × ℝ) → ℝ) (ξ : ℕ → Ω → ℝ) (u : ι → ℕ → Ω → (ℕ → ℝ × ℝ) → ℝ)
    (v : κ → ℕ → Ω → (ℕ → ℝ × ℝ) → ℝ) (h : ∀ t ω x, ∑ j, u j t ω x = ∑ k, v k t ω x) (t : ℕ) :
    (∀ ω, path Φ ξ u t ω = path Φ ξ v t ω) ∧
      P.map (path Φ ξ u t) = P.map (path Φ ξ v t) := by
  have key : ∀ ω, path Φ ξ u t ω = path Φ ξ v t ω := by
    intro ω
    induction t with
    | zero => rfl
    | succ t ih => simp only [path]; rw [ih, h]
  exact ⟨key, by rw [funext key]⟩

end V77Invisibility
