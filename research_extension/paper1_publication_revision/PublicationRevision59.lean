import CurrentProofs.Paper1EquilibriumExtras
import Mathlib.Analysis.Complex.Basic

/-!
# Paper 1, revision 59: Schur stability of the inventory equilibrium (Theorem 5.1)

Main text, Theorem 5.1 (`n:thm_inventory`), part (i): the pricing law
`x_t = -κ H_t + κ ∑ i, u_{i,t+1} / (D - r_i)` "is an equilibrium if and only if the induced state dynamics are Schur
stable and (κ, D, V) solve" the system `D = 1 - κ S_M(D)`, `κ (D - ā) = A V D`, `V = σ_F² + κ² σ_ξ² / D²`. Part (iv)
ends "Stability holds by continuity of eigenvalues from M = 0".

The state of the economy at date `t` is dealer inventory and next-period feedback trades, `(H_t, u_{1,t+1}, …,
u_{K,t+1})`. Without shocks it moves by

* `H_{t+1} = ā H_t - ∑ i, u_{i,t+1}`,
* `u_{i,t+2} = r_i u_{i,t+1} + w_i x_{t+1}`,

where the price `x_{t+1}` is given by the pricing law at date `t + 1`. The pricing law contains `u_{i,t+2}`, hence
`x_{t+1}` itself; with `D = 1 - κ S_M(D)` its solution is
`x_{t+1} = (-κ H_{t+1} + κ ∑ i, r_i u_{i,t+1} / (D - r_i)) / D` (`price_consistent`). `inventoryTransC` is this
transition on complex vectors.

Results.

* `inventory_schur_stable_of_abs`: for weights of any sign, if `0 ≤ ā < D`, `ā < 1`, the rates lie in `[0, 1)` and
  differ from `D`, the equation `D = 1 - κ S_M(D)` holds and `κ ∑ i, |w_i / (D - r_i)| / (1 - r_i) < 1`, then every
  eigenvalue of the transition lies in the open unit disk.
* `inventory_equilibrium_schur_stable`: for positive weights with every rate below `D`, the last condition follows
  from the equation (`CurrentMM.p1_eq_stability_K`), so every solution of the system has Schur-stable dynamics.
* `inventory_equilibrium_schur_stable_of_system`: the same from the first two equations of the system, with `A, V > 0`.
* `inventory_schur_stable_example`: the hypotheses are satisfiable.

So in part (i) the stability clause is automatic for positive populations whose rates lie below `D`, and in part (iv)
stability is proved for positive weights and for signed weights of small total variation. For signed weights that are
small only in the norm of part (iv), stability is not derived here.
-/

namespace Paper1Revision59

open Finset Complex

/-- The transition of the state `(H_t, u_{·,t+1})` of the inventory economy, without shocks, on complex vectors. The
`none` coordinate is dealer inventory and `some i` is group `i`'s next-period feedback trade. -/
noncomputable def inventoryTransC {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ) (z : Option (Fin K) → ℂ) :
    Option (Fin K) → ℂ :=
  fun i => i.elim ((ab : ℂ) * z none - ∑ j, z (some j))
    (fun j => (r j : ℂ) * z (some j) + (w j : ℂ) *
      ((-(κ : ℂ) * ((ab : ℂ) * z none - ∑ k, z (some k))
        + (κ : ℂ) * ∑ k, (r k : ℂ) * z (some k) / ((D : ℂ) - (r k : ℂ))) / (D : ℂ)))

/-- **The price in the transition is the one the pricing law gives.** If `D = 1 - κ ∑ i, w_i / (D - r_i)` and
`D ≠ 0`, the price `X = (-κ H' + κ ∑ i, r_i u_i / (D - r_i)) / D` satisfies the pricing law at the next date,
`X = -κ H' + κ ∑ i, u'_i / (D - r_i)` with `u'_i = r_i u_i + w_i X`. -/
theorem price_consistent {K : ℕ} (κ D : ℝ) (w r u : Fin K → ℝ) (H' : ℝ) (hD0 : D ≠ 0)
    (hD : D = 1 - κ * ∑ i, w i / (D - r i)) :
    (-κ * H' + κ * ∑ i, r i * u i / (D - r i)) / D
      = -κ * H' + κ * ∑ i, (r i * u i + w i * ((-κ * H' + κ * ∑ i, r i * u i / (D - r i)) / D)) / (D - r i) := by
  set X := (-κ * H' + κ * ∑ i, r i * u i / (D - r i)) / D with hX
  have hsplit : ∑ i, (r i * u i + w i * X) / (D - r i)
      = ∑ i, r i * u i / (D - r i) + X * ∑ i, w i / (D - r i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hDX : D * X = -κ * H' + κ * ∑ i, r i * u i / (D - r i) := by
    rw [hX]; field_simp
  rw [hsplit]
  have hS : κ * ∑ i, w i / (D - r i) = 1 - D := by linarith
  have : κ * (∑ i, r i * u i / (D - r i) + X * ∑ i, w i / (D - r i))
      = κ * ∑ i, r i * u i / (D - r i) + X * (1 - D) := by rw [← hS]; ring
  linarith

/-- **Schur stability of the inventory economy, weights of any sign.** -/
theorem inventory_schur_stable_of_abs {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ)
    (hκ : 0 < κ) (hab0 : 0 ≤ ab) (habD : ab < D) (hab1 : ab < 1)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (hDr : ∀ i, D ≠ r i)
    (hD : D = 1 - κ * ∑ i, w i / (D - r i))
    (hc : κ * ∑ i, |w i / (D - r i)| / (1 - r i) < 1) :
    ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ inventoryTransC κ D ab w r z = ζ • z) → ‖ζ‖ < 1 := by
  rintro ζ ⟨z, hz, hT⟩
  by_contra hζ'
  have hζ : 1 ≤ ‖ζ‖ := not_lt.mp hζ'
  have hDpos : 0 < D := lt_of_le_of_lt hab0 habD
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hDrC : ∀ j, (D : ℂ) - (r j : ℂ) ≠ 0 := fun j => by
    have := sub_ne_zero.mpr (hDr j)
    exact_mod_cast this
  -- distance from ζ to a real point of [0, 1)
  have hdist : ∀ c : ℝ, 0 ≤ c → c < 1 → 1 - c ≤ ‖ζ - (c : ℂ)‖ := fun c hc0 _ => by
    have h1 : ‖ζ‖ - ‖(c : ℂ)‖ ≤ ‖ζ - (c : ℂ)‖ := norm_sub_norm_le ζ (c : ℂ)
    have h2 : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc0]
    linarith
  have hζr : ∀ j, ζ - (r j : ℂ) ≠ 0 := fun j h => by
    have := hdist (r j) (hr0 j) (hr1 j)
    rw [h, norm_zero] at this
    linarith [hr1 j]
  have hζa : ζ - (ab : ℂ) ≠ 0 := fun h => by
    have := hdist ab hab0 hab1
    rw [h, norm_zero] at this
    linarith
  -- the eigen-equations
  set H := z none with hHdef
  set u : Fin K → ℂ := fun j => z (some j) with hudef
  set X : ℂ := (-(κ : ℂ) * ((ab : ℂ) * H - ∑ k, u k)
      + (κ : ℂ) * ∑ k, (r k : ℂ) * u k / ((D : ℂ) - (r k : ℂ))) / (D : ℂ) with hXdef
  have hH : (ab : ℂ) * H - ∑ j, u j = ζ * H := by
    have := congrFun hT none
    simpa [inventoryTransC] using this
  have hu : ∀ j, (r j : ℂ) * u j + (w j : ℂ) * X = ζ * u j := fun j => congrFun hT (some j)
  have hu' : ∀ j, u j = (w j : ℂ) * X / (ζ - (r j : ℂ)) := fun j => by
    rw [eq_div_iff (hζr j)]
    linear_combination -(hu j)
  -- the price is not zero on an eigenvector
  have hX0 : X ≠ 0 := by
    intro hX
    have hu0 : ∀ j, u j = 0 := fun j => by rw [hu' j, hX]; simp
    have hH0 : H = 0 := by
      have h1 : (ζ - (ab : ℂ)) * H = 0 := by
        have : ∑ j, u j = 0 := Finset.sum_eq_zero (fun j _ => hu0 j)
        rw [this] at hH
        linear_combination -hH
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hζa
      · exact h
    apply hz
    funext i
    cases i with
    | none => exact hH0
    | some j => exact hu0 j
  -- D X and (ζ - ā) H in terms of X
  have hDX : (D : ℂ) * X = -(κ : ℂ) * (ζ * H) + (κ : ℂ) * ∑ k, (r k : ℂ) * u k / ((D : ℂ) - (r k : ℂ)) := by
    rw [hXdef, hH]
    field_simp
  have hsumu : ∑ j, u j = X * ∑ j, (w j : ℂ) / (ζ - (r j : ℂ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [hu' j]; ring)
  have hHX : (ζ - (ab : ℂ)) * H = -(X * ∑ j, (w j : ℂ) / (ζ - (r j : ℂ))) := by
    rw [← hsumu]
    linear_combination -hH
  have hsumru : ∑ k, (r k : ℂ) * u k / ((D : ℂ) - (r k : ℂ))
      = X * ∑ k, (r k : ℂ) * (w k : ℂ) / (((D : ℂ) - (r k : ℂ)) * (ζ - (r k : ℂ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hu' k]
    have := hDrC k
    have := hζr k
    field_simp
  -- the characteristic equation in reduced form
  set g : Fin K → ℂ := fun j => (w j : ℂ) / ((D : ℂ) - (r j : ℂ)) with hgdef
  have hterm : ∀ j, ζ * ((w j : ℂ) / (ζ - (r j : ℂ)))
      + (ζ - (ab : ℂ)) * ((r j : ℂ) * (w j : ℂ) / (((D : ℂ) - (r j : ℂ)) * (ζ - (r j : ℂ))))
      = (ab : ℂ) * g j + ((D : ℂ) - (ab : ℂ)) * ζ * (g j / (ζ - (r j : ℂ))) := fun j => by
    have h1 := hDrC j
    have h2 := hζr j
    simp only [hgdef]
    field_simp
    ring
  have hchar0 : (D : ℂ) * (ζ - (ab : ℂ)) * X
      = (κ : ℂ) * X * ∑ j, ((ab : ℂ) * g j + ((D : ℂ) - (ab : ℂ)) * ζ * (g j / (ζ - (r j : ℂ)))) := by
    have e1 : (D : ℂ) * (ζ - (ab : ℂ)) * X = (ζ - (ab : ℂ)) * ((D : ℂ) * X) := by ring
    rw [e1, hDX, hsumru]
    have e2 : (ζ - (ab : ℂ)) * (-(κ : ℂ) * (ζ * H)
        + (κ : ℂ) * (X * ∑ k, (r k : ℂ) * (w k : ℂ) / (((D : ℂ) - (r k : ℂ)) * (ζ - (r k : ℂ)))))
        = -(κ : ℂ) * ζ * ((ζ - (ab : ℂ)) * H)
          + (κ : ℂ) * X * ((ζ - (ab : ℂ))
            * ∑ k, (r k : ℂ) * (w k : ℂ) / (((D : ℂ) - (r k : ℂ)) * (ζ - (r k : ℂ)))) := by ring
    rw [e2, hHX]
    have e3 : -(κ : ℂ) * ζ * -(X * ∑ j, (w j : ℂ) / (ζ - (r j : ℂ)))
        + (κ : ℂ) * X * ((ζ - (ab : ℂ))
          * ∑ k, (r k : ℂ) * (w k : ℂ) / (((D : ℂ) - (r k : ℂ)) * (ζ - (r k : ℂ))))
        = (κ : ℂ) * X * (ζ * ∑ j, (w j : ℂ) / (ζ - (r j : ℂ))
          + (ζ - (ab : ℂ)) * ∑ k, (r k : ℂ) * (w k : ℂ) / (((D : ℂ) - (r k : ℂ)) * (ζ - (r k : ℂ)))) := by ring
    rw [e3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => hterm j)
  have hsumg : (κ : ℂ) * ∑ j, g j = 1 - (D : ℂ) := by
    have hreal : κ * ∑ i, w i / (D - r i) = 1 - D := by linarith
    have hcast : ((κ * ∑ i, w i / (D - r i) : ℝ) : ℂ) = (κ : ℂ) * ∑ j, g j := by
      push_cast
      rfl
    rw [← hcast, hreal]
    push_cast
    rfl
  have hchar : (D : ℂ) * ζ - (ab : ℂ)
      = ((D : ℂ) - (ab : ℂ)) * ζ * ((κ : ℂ) * ∑ j, g j / (ζ - (r j : ℂ))) := by
    have h1 : (D : ℂ) * (ζ - (ab : ℂ))
        = (κ : ℂ) * ∑ j, ((ab : ℂ) * g j + ((D : ℂ) - (ab : ℂ)) * ζ * (g j / (ζ - (r j : ℂ)))) := by
      have h2 : ((D : ℂ) * (ζ - (ab : ℂ))) * X
          = ((κ : ℂ) * ∑ j, ((ab : ℂ) * g j + ((D : ℂ) - (ab : ℂ)) * ζ * (g j / (ζ - (r j : ℂ))))) * X := by
        rw [hchar0]; ring
      exact mul_right_cancel₀ hX0 h2
    have h3 : ∑ j, ((ab : ℂ) * g j + ((D : ℂ) - (ab : ℂ)) * ζ * (g j / (ζ - (r j : ℂ))))
        = (ab : ℂ) * ∑ j, g j + ((D : ℂ) - (ab : ℂ)) * ζ * ∑ j, g j / (ζ - (r j : ℂ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h3] at h1
    linear_combination h1 + (ab : ℂ) * hsumg
  -- norms
  have hnorm_sum : ‖∑ j, g j / (ζ - (r j : ℂ))‖ ≤ ∑ j, |w j / (D - r j)| / (1 - r j) := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j _ => ?_))
    rw [norm_div]
    have hgn : ‖g j‖ = |w j / (D - r j)| := by
      have : g j = ((w j / (D - r j) : ℝ) : ℂ) := by simp only [hgdef]; push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    rw [hgn]
    have hpos : 0 < 1 - r j := by linarith [hr1 j]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hpos (hdist (r j) (hr0 j) (hr1 j))
  have hDa : 0 < D - ab := by linarith
  have hlhs : D * ‖ζ‖ - ab ≤ ‖(D : ℂ) * ζ - (ab : ℂ)‖ := by
    have h1 : ‖(D : ℂ) * ζ‖ - ‖(ab : ℂ)‖ ≤ ‖(D : ℂ) * ζ - (ab : ℂ)‖ := norm_sub_norm_le _ _
    have h2 : ‖(D : ℂ) * ζ‖ = D * ‖ζ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hDpos.le]
    have h3 : ‖(ab : ℂ)‖ = ab := by rw [Complex.norm_real, Real.norm_of_nonneg hab0]
    linarith
  have hrhs : ‖((D : ℂ) - (ab : ℂ)) * ζ * ((κ : ℂ) * ∑ j, g j / (ζ - (r j : ℂ)))‖
      ≤ (D - ab) * ‖ζ‖ * (κ * ∑ j, |w j / (D - r j)| / (1 - r j)) := by
    rw [norm_mul, norm_mul, norm_mul]
    have h1 : ‖(D : ℂ) - (ab : ℂ)‖ = D - ab := by
      have : (D : ℂ) - (ab : ℂ) = ((D - ab : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg hDa.le]
    have h2 : ‖(κ : ℂ)‖ = κ := by rw [Complex.norm_real, Real.norm_of_nonneg hκ.le]
    rw [h1, h2]
    have hnn : 0 ≤ (D - ab) * ‖ζ‖ := mul_nonneg hDa.le (norm_nonneg ζ)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_sum hκ.le) hnn
  have hζpos : 0 < ‖ζ‖ := lt_of_lt_of_le one_pos hζ
  have hstrict : (D - ab) * ‖ζ‖ * (κ * ∑ j, |w j / (D - r j)| / (1 - r j)) < (D - ab) * ‖ζ‖ := by
    have hpos : 0 < (D - ab) * ‖ζ‖ := mul_pos hDa hζpos
    calc (D - ab) * ‖ζ‖ * (κ * ∑ j, |w j / (D - r j)| / (1 - r j))
        < (D - ab) * ‖ζ‖ * 1 := mul_lt_mul_of_pos_left hc hpos
      _ = (D - ab) * ‖ζ‖ := mul_one _
  have hfinal : D * ‖ζ‖ - ab < (D - ab) * ‖ζ‖ := by
    calc D * ‖ζ‖ - ab ≤ ‖(D : ℂ) * ζ - (ab : ℂ)‖ := hlhs
      _ = ‖((D : ℂ) - (ab : ℂ)) * ζ * ((κ : ℂ) * ∑ j, g j / (ζ - (r j : ℂ)))‖ := by rw [hchar]
      _ ≤ (D - ab) * ‖ζ‖ * (κ * ∑ j, |w j / (D - r j)| / (1 - r j)) := hrhs
      _ < (D - ab) * ‖ζ‖ := hstrict
  nlinarith [mul_le_mul_of_nonneg_left hζ hab0]

/-- **Theorem 5.1, the stability clause for positive populations.** With positive weights and every memory rate in
`[0, D)`, every solution of `D = 1 - κ S_M(D)` with `κ > 0` and `0 ≤ ā < D` has Schur-stable state dynamics: every
eigenvalue of the transition lies in the open unit disk. -/
theorem inventory_equilibrium_schur_stable {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ)
    (hκ : 0 < κ) (hab0 : 0 ≤ ab) (habD : ab < D)
    (hr0 : ∀ i, 0 ≤ r i) (hrD : ∀ i, r i < D) (hw : ∀ i, 0 < w i)
    (hD : D = 1 - κ * ∑ i, w i / (D - r i)) :
    ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ inventoryTransC κ D ab w r z = ζ • z) → ‖ζ‖ < 1 := by
  have hg : ∀ i, 0 < w i / (D - r i) := fun i => div_pos (hw i) (by linarith [hrD i])
  have hsum0 : 0 ≤ ∑ i, w i / (D - r i) := Finset.sum_nonneg (fun i _ => (hg i).le)
  have hD1 : D ≤ 1 := by nlinarith [mul_nonneg hκ.le hsum0]
  have hr1 : ∀ i, r i < 1 := fun i => lt_of_lt_of_le (hrD i) hD1
  have hab1 : ab < 1 := lt_of_lt_of_le habD hD1
  have habs : ∀ i, |w i / (D - r i)| = w i / (D - r i) := fun i => abs_of_pos (hg i)
  have hc : κ * ∑ i, |w i / (D - r i)| / (1 - r i) < 1 := by
    simp only [habs]
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      simp
    · have hpos : 0 < ∑ i, w i / (D - r i) :=
        Finset.sum_pos (fun i _ => hg i) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      have hDlt : D < 1 := by nlinarith [mul_pos hκ hpos]
      exact CurrentMM.p1_eq_stability_K κ D r (fun i => w i / (D - r i)) hκ hDlt hrD hg (by linarith)
  exact inventory_schur_stable_of_abs κ D ab w r hκ hab0 habD hab1 hr0 hr1 (fun i => (hrD i).ne') hD hc

/-- The same from the first two equations of the system of Theorem 5.1(i): `κ (D - ā) = A V D` with `A, V, D > 0`
gives `ā < D`. -/
theorem inventory_equilibrium_schur_stable_of_system {K : ℕ} (κ D ab A V : ℝ) (w r : Fin K → ℝ)
    (hκ : 0 < κ) (hA : 0 < A) (hV : 0 < V) (hD0 : 0 < D) (hab0 : 0 ≤ ab)
    (hr0 : ∀ i, 0 ≤ r i) (hrD : ∀ i, r i < D) (hw : ∀ i, 0 < w i)
    (hD : D = 1 - κ * ∑ i, w i / (D - r i)) (hfoc : κ * (D - ab) = A * V * D) :
    ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ inventoryTransC κ D ab w r z = ζ • z) → ‖ζ‖ < 1 := by
  have hpos : 0 < κ * (D - ab) := by rw [hfoc]; exact mul_pos (mul_pos hA hV) hD0
  have habD : ab < D := by
    by_contra h
    have : D - ab ≤ 0 := by linarith [not_lt.mp h]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hκ.le this]
  exact inventory_equilibrium_schur_stable κ D ab w r hκ hab0 habD hr0 hrD hw hD

/-- The hypotheses are satisfiable: one group with rate `0` and weight `1/4`, `κ = 1`, `D = 1/2`, `ā = 1/4`. -/
theorem inventory_schur_stable_example :
    ∀ ζ : ℂ, (∃ z : Option (Fin 1) → ℂ, z ≠ 0 ∧
      inventoryTransC 1 (1 / 2) (1 / 4) (fun _ => (1 / 4 : ℝ)) (fun _ => (0 : ℝ)) z = ζ • z) → ‖ζ‖ < 1 :=
  inventory_equilibrium_schur_stable 1 (1 / 2) (1 / 4) (fun _ => (1 / 4 : ℝ)) (fun _ => (0 : ℝ))
    one_pos (by norm_num) (by norm_num) (fun _ => le_refl _) (fun _ => by norm_num) (fun _ => by norm_num)
    (by norm_num)

end Paper1Revision59
