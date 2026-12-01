import Mathlib

/-!
# Paper 1, Revision 36c: counting lemmas for the Weierstrass `℘` function

Mathlib provides `℘` for a period pair `L`, its periodicity, evenness, analyticity off the lattice and the
differential equation `℘'² = 4℘³ - g₂℘ - g₃`. This file adds, for an arbitrary period pair:

* `deriv_derivWeierstrassP`: `℘'' = 6℘² - g₂/2` off the lattice;
* `ode_unique`: local uniqueness for analytic solutions of `y'' = 6y² - c` with the same value and slope;
* `sub_mem_lattice_of_eq`: `(℘, ℘')` separates points of `ℂ / Λ`;
* `eq_or_neg_of_weierstrassP_eq`: `℘ v₁ = ℘ v₂ → v₁ ≡ ± v₂ (mod Λ)` (℘ has degree two);
* the half-period values `e₁, e₂, e₃` are pairwise distinct, `e₁ + e₂ + e₃ = 0`, and
  `℘'² = 4(℘ - e₁)(℘ - e₂)(℘ - e₃)`;
* `weierstrassP_add_half`: the half-period formula `℘(v + ω₁/2) = e₁ + (e₁ - e₂)(e₁ - e₃)/(℘ v - e₁)`.

The proofs use only the identity theorem and an elementary order-of-vanishing argument; no residue calculus.
-/

namespace Paper1Revision36

open Complex Set Filter Topology PeriodPair

section general

variable (L : PeriodPair)

theorem countable_lattice : (L.lattice : Set ℂ).Countable := by
  have : (L.lattice : Set ℂ) ⊆ range (fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + (p.2 : ℂ) * L.ω₂) := by
    intro x hx
    obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.1 hx
    exact ⟨(m, n), h⟩
  exact (countable_range _).mono this

theorem isOpen_compl_lattice : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl

/-- Complements of countable sets in `ℂ` are preconnected. -/
theorem isPreconnected_compl_of_countable {s : Set ℂ} (hs : s.Countable) : IsPreconnected sᶜ :=
  (hs.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected

theorem analyticAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) : AnalyticAt ℂ L.weierstrassP z :=
  L.analyticOnNhd_weierstrassP z hz

theorem analyticAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ L.derivWeierstrassP z :=
  L.analyticOnNhd_derivWeierstrassP z hz

theorem hasDerivAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  have := ((analyticAt_weierstrassP L) hz).differentiableAt.hasDerivAt
  rwa [L.deriv_weierstrassP] at this

/-- `℘` has no finite limit at a pole: it is not eventually equal (on a punctured neighbourhood of `a`)
to a translate-function continuous at `a`, when `a + c` is a lattice point. -/
theorem not_eventuallyEq_continuous {a c : ℂ} (hl : a + c ∈ L.lattice) {f : ℂ → ℂ}
    (hf : ContinuousAt f a) (h : ∀ᶠ z in 𝓝[≠] a, L.weierstrassP (z + c) = f z) : False := by
  set l : L.lattice := ⟨a + c, hl⟩
  have hE : ContinuousAt (fun z => L.weierstrassPExcept (a + c) (z + c)) a := by
    have := (L.analyticAt_weierstrassPExcept (a + c)).continuousAt
    exact this.comp (f := fun z => z + c) (by fun_prop)
  -- `1/(z-a)² = f z - E(z+c) + 1/(a+c)²` near `a`
  have hdecomp : ∀ z : ℂ, L.weierstrassP (z + c) =
      L.weierstrassPExcept (a + c) (z + c) + (1 / (z - a) ^ 2 - 1 / (a + c) ^ 2) := by
    intro z
    rw [← L.weierstrassPExcept_add l]
    simp [l, add_sub_add_right_eq_sub]
  have hcont : ContinuousAt (fun z => f z - L.weierstrassPExcept (a + c) (z + c) + 1 / (a + c) ^ 2) a :=
    (hf.sub hE).add continuousAt_const
  have hlim : Tendsto (fun z => f z - L.weierstrassPExcept (a + c) (z + c) + 1 / (a + c) ^ 2)
      (𝓝[≠] a) (𝓝 (f a - L.weierstrassPExcept (a + c) (a + c) + 1 / (a + c) ^ 2)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hEq : ∀ᶠ z in 𝓝[≠] a,
      f z - L.weierstrassPExcept (a + c) (z + c) + 1 / (a + c) ^ 2 = 1 / (z - a) ^ 2 := by
    filter_upwards [h] with z hz
    rw [← hz, hdecomp]; ring
  have hlim2 := (hlim.congr' hEq).norm
  have hinf : Tendsto (fun z : ℂ => ‖1 / (z - a) ^ 2‖) (𝓝[≠] a) atTop := by
    have h1 : Tendsto (fun z : ℂ => z - a) (𝓝[≠] a) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun z : ℂ => z - a) (𝓝 a) (𝓝 (a - a)) :=
          (continuous_id.sub continuous_const).tendsto a
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact sub_ne_zero.2 hz
    have h2 := (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).comp h1
    have h3 : Tendsto (fun z : ℂ => ‖(z - a)⁻¹‖ ^ 2) (𝓝[≠] a) atTop :=
      (tendsto_pow_atTop (by norm_num)).comp h2
    refine h3.congr fun z => ?_
    simp [norm_inv, norm_pow, inv_pow]
  exact not_tendsto_atTop_of_tendsto_nhds hlim2 hinf

/-- `℘` is not constant on any punctured neighbourhood of `0`. -/
theorem not_eventually_const (c : ℂ) : ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.weierstrassP z = c := by
  intro h
  exact not_eventuallyEq_continuous L (a := 0) (c := 0) (by simp) (f := fun _ => c)
    continuousAt_const (h.mono fun z hz => by simpa using hz)

/-- `℘'' = 6℘² - g₂/2` off the lattice. -/
theorem deriv_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  set U : Set ℂ := (L.lattice : Set ℂ)ᶜ with hU
  have hUo : IsOpen U := (isOpen_compl_lattice L)
  have hUc : IsPreconnected U := isPreconnected_compl_of_countable (countable_lattice L)
  -- product identity on `U`
  have hprod : ∀ w ∈ U, L.derivWeierstrassP w *
      (2 * deriv L.derivWeierstrassP w - (12 * L.weierstrassP w ^ 2 - L.g₂)) = 0 := by
    intro w hw
    have hP := (hasDerivAt_weierstrassP L) hw
    have hP' := ((analyticAt_derivWeierstrassP L) hw).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun x => L.derivWeierstrassP x ^ 2)
        (2 * L.derivWeierstrassP w * deriv L.derivWeierstrassP w) w := by
      simpa using hP'.fun_pow 2
    have h2 : HasDerivAt (fun x => 4 * L.weierstrassP x ^ 3 - L.g₂ * L.weierstrassP x - L.g₃)
        ((12 * L.weierstrassP w ^ 2 - L.g₂) * L.derivWeierstrassP w) w := by
      have := ((hP.fun_pow 3).const_mul 4).sub (hP.const_mul L.g₂) |>.sub_const L.g₃
      convert this using 1
      push_cast; ring
    have heq : (fun x => L.derivWeierstrassP x ^ 2) =ᶠ[𝓝 w]
        (fun x => 4 * L.weierstrassP x ^ 3 - L.g₂ * L.weierstrassP x - L.g₃) := by
      filter_upwards [hUo.mem_nhds hw] with x hx
      exact L.derivWeierstrassP_sq x hx
    have := h1.unique (h2.congr_of_eventuallyEq heq)
    linear_combination this
  set k : ℂ → ℂ := fun w => 2 * deriv L.derivWeierstrassP w - (12 * L.weierstrassP w ^ 2 - L.g₂)
  have hk : AnalyticOnNhd ℂ k U := by
    intro w hw
    have h1 : AnalyticAt ℂ (deriv L.derivWeierstrassP) w :=
      (L.analyticOnNhd_derivWeierstrassP.deriv) w hw
    have h2 := (analyticAt_weierstrassP L) hw
    exact (analyticAt_const.mul h1).sub ((analyticAt_const.mul (h2.fun_pow 2)).sub analyticAt_const)
  by_contra hne
  have hkz : k z ≠ 0 := by
    intro h0; apply hne
    have : 2 * deriv L.derivWeierstrassP z - (12 * L.weierstrassP z ^ 2 - L.g₂) = 0 := h0
    linear_combination this / 2
  -- then `℘' = 0` near `z`, hence on `U`, hence `℘` is constant on `U`: contradiction
  have hev : ∀ᶠ w in 𝓝 z, L.derivWeierstrassP w = 0 := by
    filter_upwards [(hk z hz).continuousAt.eventually_ne hkz, hUo.mem_nhds hz] with w hw hwU
    exact (mul_eq_zero.1 (hprod w hwU)).resolve_right hw
  have hzero : EqOn L.derivWeierstrassP 0 U :=
    (L.analyticOnNhd_derivWeierstrassP.mono (le_refl _)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hUc hz hev
  have hconst : ∀ w ∈ U, L.weierstrassP w = L.weierstrassP z := by
    intro w hw
    have hd : DifferentiableOn ℂ L.weierstrassP U := L.differentiableOn_weierstrassP
    exact hUo.is_const_of_deriv_eq_zero hUc hd (fun x hx => by
      rw [L.deriv_weierstrassP]; exact hzero hx) hw hz
  apply (not_eventually_const L) (L.weierstrassP z)
  filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
    self_mem_nhdsWithin] with w hw hw0
  apply hconst
  intro hwl
  exact hw ⟨hwl, hw0⟩

end general

section ode

/-- **Local uniqueness** for `y'' = 6 y² - c`: two analytic solutions with the same value and slope at `p`
agree near `p`. -/
theorem ode_unique {c : ℂ} {y₁ y₂ : ℂ → ℂ} {p : ℂ} (h₁ : AnalyticAt ℂ y₁ p) (h₂ : AnalyticAt ℂ y₂ p)
    (e₁ : ∀ᶠ z in 𝓝 p, deriv (deriv y₁) z = 6 * y₁ z ^ 2 - c)
    (e₂ : ∀ᶠ z in 𝓝 p, deriv (deriv y₂) z = 6 * y₂ z ^ 2 - c)
    (h0 : y₁ p = y₂ p) (h1 : deriv y₁ p = deriv y₂ p) : y₁ =ᶠ[𝓝 p] y₂ := by
  set D := fun z => y₁ z - y₂ z with hDdef
  have hD : AnalyticAt ℂ D p := h₁.sub h₂
  by_contra hne
  have hne' : ¬ ∀ᶠ z in 𝓝 p, D z = 0 := by
    intro h; apply hne
    filter_upwards [h] with z hz
    exact sub_eq_zero.1 hz
  obtain ⟨n, g, hg, hgp, hDg⟩ := (hD.exists_eventuallyEq_pow_smul_nonzero_iff).2 hne'
  simp only [smul_eq_mul] at hDg
  have hDg' : D =ᶠ[𝓝 p] fun z => (z - p) ^ n * g z := hDg
  -- eventual analyticity of the data
  have hy₁ := h₁.eventually_analyticAt
  have hy₂ := h₂.eventually_analyticAt
  have hgev := hg.eventually_analyticAt
  -- first derivative of `D`
  have hD1 : ∀ᶠ z in 𝓝 p, deriv D z = deriv y₁ z - deriv y₂ z := by
    filter_upwards [hy₁, hy₂] with z hz1 hz2
    exact deriv_fun_sub hz1.differentiableAt hz2.differentiableAt
  have hD2 : ∀ᶠ z in 𝓝 p, deriv (deriv D) z = 6 * (y₁ z + y₂ z) * D z := by
    have hev : deriv D =ᶠ[𝓝 p] fun z => deriv y₁ z - deriv y₂ z := hD1
    have hev2 := hev.deriv
    have hy₁' := h₁.deriv.eventually_analyticAt
    have hy₂' := h₂.deriv.eventually_analyticAt
    filter_upwards [hev2, hy₁', hy₂', e₁, e₂] with z hz hz1 hz2 hz3 hz4
    rw [hz, deriv_fun_sub hz1.differentiableAt hz2.differentiableAt, hz3, hz4]
    simp only [hDdef]; ring
  rcases n with _ | _ | m
  · -- `n = 0`
    have := hDg.self_of_nhds
    simp only [pow_zero, one_mul] at this
    exact hgp (by rw [← this]; simp [hDdef, h0])
  · -- `n = 1`
    have hderiv : deriv D p = g p := by
      have h := hDg'.deriv_eq
      rw [h]
      have : HasDerivAt (fun z => (z - p) ^ (0 + 1) * g z) (1 * g p + (p - p) ^ 1 * deriv g p) p := by
        have h1 : HasDerivAt (fun z : ℂ => (z - p) ^ (0 + 1)) 1 p := by
          simpa using (hasDerivAt_id p).sub_const p
        exact h1.mul hg.differentiableAt.hasDerivAt
      rw [this.deriv]; simp
    apply hgp
    rw [← hderiv, hD1.self_of_nhds, h1, sub_self]
  · -- `n = m + 2`
    set g' := deriv g
    set g'' := deriv (deriv g)
    have hd1 : deriv D =ᶠ[𝓝 p] fun z =>
        ((m + 2 : ℕ) : ℂ) * (z - p) ^ (m + 1) * g z + (z - p) ^ (m + 2) * g' z := by
      filter_upwards [hDg'.deriv, hgev] with z hz hgz
      rw [hz]
      have h1 : HasDerivAt (fun z : ℂ => (z - p) ^ (m + 2))
          (((m + 2 : ℕ) : ℂ) * (z - p) ^ (m + 1)) z := by
        simpa using ((hasDerivAt_id z).sub_const p).fun_pow (m + 2)
      exact (h1.mul hgz.differentiableAt.hasDerivAt).deriv
    have hg'ev := hg.deriv.eventually_analyticAt
    have hd2 : ∀ᶠ z in 𝓝 p, deriv (deriv D) z =
        ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * (z - p) ^ m * g z
        + 2 * ((m + 2 : ℕ) : ℂ) * (z - p) ^ (m + 1) * g' z + (z - p) ^ (m + 2) * g'' z := by
      filter_upwards [hd1.deriv, hgev, hg'ev] with z hz hgz hg'z
      rw [hz]
      have h1 : HasDerivAt (fun z : ℂ => (z - p) ^ (m + 2))
          (((m + 2 : ℕ) : ℂ) * (z - p) ^ (m + 1)) z := by
        simpa using ((hasDerivAt_id z).sub_const p).fun_pow (m + 2)
      have h2 : HasDerivAt (fun z : ℂ => (z - p) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (z - p) ^ m) z := by
        simpa using ((hasDerivAt_id z).sub_const p).fun_pow (m + 1)
      have hG := hgz.differentiableAt.hasDerivAt
      have hG' := hg'z.differentiableAt.hasDerivAt
      have := ((h2.const_mul ((m + 2 : ℕ) : ℂ)).fun_mul hG).fun_add (h1.fun_mul hG')
      rw [this.deriv]
      ring
    -- the bracket vanishes on a punctured neighbourhood
    set B : ℂ → ℂ := fun z => ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * g z
        + 2 * ((m + 2 : ℕ) : ℂ) * (z - p) * g' z + (z - p) ^ 2 * g'' z
        - 6 * (y₁ z + y₂ z) * (z - p) ^ 2 * g z with hB
    have hBev : ∀ᶠ z in 𝓝[≠] p, B z = 0 := by
      filter_upwards [nhdsWithin_le_nhds hd2, nhdsWithin_le_nhds hD2, nhdsWithin_le_nhds hDg,
        self_mem_nhdsWithin] with z hz1 hz2 hz3 hzp
      have hzp' : (z - p) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hzp)
      apply mul_left_cancel₀ hzp'
      rw [mul_zero]
      have := hz1.symm.trans (hz2.trans (by rw [hz3]))
      simp only [hB]
      linear_combination this
    have hBc : ContinuousAt B p := by
      have := h₁.continuousAt; have := h₂.continuousAt
      have := hg.continuousAt; have := hg.deriv.continuousAt; have := hg.deriv.deriv.continuousAt
      simp only [hB]
      fun_prop
    have hBp : B p = 0 := by
      have hlim := hBc.tendsto.mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hBev.mono fun z hz => hz.symm))
    simp only [hB, sub_self, zero_mul, mul_zero, add_zero, sub_zero, zero_pow two_ne_zero] at hBp
    have h1 : ((m + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
    have h2 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    exact hgp ((mul_eq_zero.1 hBp).resolve_left (mul_ne_zero h1 h2))

end ode

section counting

variable (L : PeriodPair)

theorem deriv_weierstrassP_comp_add (v : ℂ) :
    deriv (fun z => L.weierstrassP (z + v)) = fun z => L.derivWeierstrassP (z + v) := by
  funext z; rw [deriv_comp_add_const, L.deriv_weierstrassP]

theorem analyticAt_weierstrassP_comp_add {v z : ℂ} (hv : z + v ∉ L.lattice) :
    AnalyticAt ℂ (fun z => L.weierstrassP (z + v)) z :=
  (analyticAt_weierstrassP L hv).comp (f := fun z => z + v) (analyticAt_id.add analyticAt_const)

theorem ode_weierstrassP_comp_add {v z₀ : ℂ} (hv : z₀ + v ∉ L.lattice) :
    ∀ᶠ z in 𝓝 z₀, deriv (deriv (fun z => L.weierstrassP (z + v))) z =
      6 * L.weierstrassP (z + v) ^ 2 - L.g₂ / 2 := by
  have hopen : IsOpen {z : ℂ | z + v ∉ L.lattice} :=
    (isOpen_compl_lattice L).preimage (continuous_id.add continuous_const : Continuous fun z : ℂ => z + v)
  filter_upwards [hopen.mem_nhds hv] with z hz
  rw [deriv_weierstrassP_comp_add, deriv_comp_add_const]
  exact deriv_derivWeierstrassP L hz

theorem countable_translate (v : ℂ) : {z : ℂ | z + v ∈ L.lattice}.Countable := by
  have : {z : ℂ | z + v ∈ L.lattice} = (fun l => l - v) '' (L.lattice : Set ℂ) := by
    ext z; constructor
    · intro h; exact ⟨z + v, h, by ring⟩
    · rintro ⟨l, hl, rfl⟩; simpa using hl
  rw [this]; exact (countable_lattice L).image _

/-- **`(℘, ℘')` separates points of `ℂ/Λ`.** -/
theorem sub_mem_lattice_of_eq {v₁ v₂ : ℂ} (h₁ : v₁ ∉ L.lattice) (h₂ : v₂ ∉ L.lattice)
    (hp : L.weierstrassP v₁ = L.weierstrassP v₂)
    (hd : L.derivWeierstrassP v₁ = L.derivWeierstrassP v₂) : v₁ - v₂ ∈ L.lattice := by
  set y₁ := fun z => L.weierstrassP (z + v₁) with hy₁
  set y₂ := fun z => L.weierstrassP (z + v₂) with hy₂
  have h₁' : (0 : ℂ) + v₁ ∉ L.lattice := by simpa using h₁
  have h₂' : (0 : ℂ) + v₂ ∉ L.lattice := by simpa using h₂
  have hloc : y₁ =ᶠ[𝓝 0] y₂ := by
    apply ode_unique (analyticAt_weierstrassP_comp_add L h₁') (analyticAt_weierstrassP_comp_add L h₂')
      (ode_weierstrassP_comp_add L h₁') (ode_weierstrassP_comp_add L h₂')
    · simpa [hy₁, hy₂] using hp
    · rw [deriv_weierstrassP_comp_add, deriv_weierstrassP_comp_add]; simpa using hd
  set U : Set ℂ := {z | z + v₁ ∉ L.lattice ∧ z + v₂ ∉ L.lattice} with hU
  have hUeq : U = ({z : ℂ | z + v₁ ∈ L.lattice} ∪ {z : ℂ | z + v₂ ∈ L.lattice})ᶜ := by
    ext z; simp [hU]
  have hUc : IsPreconnected U := by
    rw [hUeq]
    exact isPreconnected_compl_of_countable ((countable_translate L v₁).union (countable_translate L v₂))
  have hA₁ : AnalyticOnNhd ℂ y₁ U := fun z hz => analyticAt_weierstrassP_comp_add L hz.1
  have hA₂ : AnalyticOnNhd ℂ y₂ U := fun z hz => analyticAt_weierstrassP_comp_add L hz.2
  have hEq := hA₁.eqOn_of_preconnected_of_eventuallyEq hA₂ hUc ⟨h₁', h₂'⟩ hloc
  by_contra hv
  have hv' : -v₁ + v₂ ∉ L.lattice := by
    intro h; apply hv
    have := neg_mem h
    simpa [sub_eq_add_neg, add_comm] using this
  have hcont : ContinuousAt y₂ (-v₁) := (analyticAt_weierstrassP_comp_add L hv').continuousAt
  refine not_eventuallyEq_continuous L (a := -v₁) (c := v₁) (by simp) hcont ?_
  have hn1 : ∀ᶠ z in 𝓝[≠] (-v₁), z + v₁ ∉ L.lattice := by
    have hc : Tendsto (fun z : ℂ => z + v₁) (𝓝 (-v₁)) (𝓝 0) := by
      have := Continuous.tendsto (f := fun z : ℂ => z + v₁) (by fun_prop) (-v₁)
      simpa using this
    filter_upwards [nhdsWithin_le_nhds (hc.eventually_mem (L.compl_lattice_sdiff_singleton_mem_nhds 0)),
      self_mem_nhdsWithin] with z hz hz0
    intro hl
    apply hz
    refine ⟨hl, ?_⟩
    intro h0
    apply hz0
    simp only [mem_singleton_iff] at h0
    show z = -v₁
    linear_combination h0
  have hn2 : ∀ᶠ z in 𝓝 (-v₁), z + v₂ ∉ L.lattice :=
    ((isOpen_compl_lattice L).preimage (continuous_id.add continuous_const : Continuous fun z : ℂ => z + v₂)).mem_nhds hv'
  filter_upwards [hn1, nhdsWithin_le_nhds hn2] with z hz1 hz2
  exact hEq ⟨hz1, hz2⟩

/-- **`℘` has degree two:** equal values force `v₁ ≡ ± v₂ (mod Λ)`. -/
theorem eq_or_neg_of_weierstrassP_eq {v₁ v₂ : ℂ} (h₁ : v₁ ∉ L.lattice) (h₂ : v₂ ∉ L.lattice)
    (hp : L.weierstrassP v₁ = L.weierstrassP v₂) :
    v₁ - v₂ ∈ L.lattice ∨ v₁ + v₂ ∈ L.lattice := by
  have hsq : L.derivWeierstrassP v₁ ^ 2 = L.derivWeierstrassP v₂ ^ 2 := by
    rw [L.derivWeierstrassP_sq v₁ h₁, L.derivWeierstrassP_sq v₂ h₂, hp]
  have : (L.derivWeierstrassP v₁ - L.derivWeierstrassP v₂) *
      (L.derivWeierstrassP v₁ + L.derivWeierstrassP v₂) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_mem_lattice_of_eq L h₁ h₂ hp (sub_eq_zero.1 h))
  · right
    have hn : -v₂ ∉ L.lattice := fun h' => h₂ (by simpa using neg_mem h')
    have := sub_mem_lattice_of_eq L h₁ hn (by rw [L.weierstrassP_neg, hp])
      (by rw [L.derivWeierstrassP_neg]; linear_combination h)
    simpa using this

/-- `℘'` vanishes at half periods. -/
theorem derivWeierstrassP_half {h : ℂ} (h2 : 2 * h ∈ L.lattice) : L.derivWeierstrassP h = 0 := by
  have h1 : L.derivWeierstrassP h = L.derivWeierstrassP (h - 2 * h) :=
    (L.derivWeierstrassP_sub_coe h ⟨2 * h, h2⟩).symm
  rw [show h - 2 * h = -h by ring, L.derivWeierstrassP_neg] at h1
  linear_combination h1 / 2

theorem rat_combo_notMem {α β : ℚ} (h : α.den ≠ 1 ∨ β.den ≠ 1) :
    (α : ℂ) * L.ω₁ + (β : ℂ) * L.ω₂ ∉ L.lattice := by
  rw [PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice]
  tauto

/-- The three half periods. -/
noncomputable def hp₁ : ℂ := L.ω₁ / 2
noncomputable def hp₂ : ℂ := L.ω₂ / 2
noncomputable def hp₃ : ℂ := (L.ω₁ + L.ω₂) / 2

/-- The half-period values `e₁, e₂, e₃`. -/
noncomputable def e₁ : ℂ := L.weierstrassP (hp₁ L)
noncomputable def e₂ : ℂ := L.weierstrassP (hp₂ L)
noncomputable def e₃ : ℂ := L.weierstrassP (hp₃ L)

theorem hp₁_eq : hp₁ L = ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ := by
  simp [hp₁]; ring
theorem hp₂_eq : hp₂ L = ((0 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ := by
  simp [hp₂]; ring
theorem hp₃_eq : hp₃ L = ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ := by
  simp [hp₃]; ring

theorem hp₁_notMem : hp₁ L ∉ L.lattice := by
  rw [hp₁_eq]; exact rat_combo_notMem L (Or.inl (by norm_num))
theorem hp₂_notMem : hp₂ L ∉ L.lattice := by
  rw [hp₂_eq]; exact rat_combo_notMem L (Or.inr (by norm_num))
theorem hp₃_notMem : hp₃ L ∉ L.lattice := by
  rw [hp₃_eq]; exact rat_combo_notMem L (Or.inl (by norm_num))

theorem two_hp₁_mem : 2 * hp₁ L ∈ L.lattice := by
  rw [hp₁, mul_div_cancel₀ _ two_ne_zero]; exact L.ω₁_mem_lattice
theorem two_hp₂_mem : 2 * hp₂ L ∈ L.lattice := by
  rw [hp₂, mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice
theorem two_hp₃_mem : 2 * hp₃ L ∈ L.lattice := by
  rw [hp₃, mul_div_cancel₀ _ two_ne_zero]; exact add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice

theorem hp₁_add_hp₂ : hp₁ L + hp₂ L = hp₃ L := by simp [hp₁, hp₂, hp₃]; ring

theorem e₁_ne_e₂ : e₁ L ≠ e₂ L := by
  intro h
  rcases eq_or_neg_of_weierstrassP_eq L (hp₁_notMem L) (hp₂_notMem L) h with h' | h'
  · apply rat_combo_notMem L (α := 1 / 2) (β := -1 / 2) (Or.inl (by norm_num))
    convert h' using 1; simp [hp₁, hp₂]; ring
  · apply rat_combo_notMem L (α := 1 / 2) (β := 1 / 2) (Or.inl (by norm_num))
    convert h' using 1; simp [hp₁, hp₂]; ring

theorem e₁_ne_e₃ : e₁ L ≠ e₃ L := by
  intro h
  rcases eq_or_neg_of_weierstrassP_eq L (hp₁_notMem L) (hp₃_notMem L) h with h' | h'
  · apply rat_combo_notMem L (α := 0) (β := -1 / 2) (Or.inr (by norm_num))
    convert h' using 1; simp [hp₁, hp₃]; ring
  · apply rat_combo_notMem L (α := 1) (β := 1 / 2) (Or.inr (by norm_num))
    convert h' using 1; simp [hp₁, hp₃]; ring

theorem e₂_ne_e₃ : e₂ L ≠ e₃ L := by
  intro h
  rcases eq_or_neg_of_weierstrassP_eq L (hp₂_notMem L) (hp₃_notMem L) h with h' | h'
  · apply rat_combo_notMem L (α := -1 / 2) (β := 0) (Or.inl (by norm_num))
    convert h' using 1; simp [hp₂, hp₃]; ring
  · apply rat_combo_notMem L (α := 1 / 2) (β := 1) (Or.inl (by norm_num))
    convert h' using 1; simp [hp₂, hp₃]; ring

theorem cubic_e (e : ℂ) {h : ℂ} (hh : h ∉ L.lattice) (h2 : 2 * h ∈ L.lattice)
    (he : e = L.weierstrassP h) : 4 * e ^ 3 - L.g₂ * e - L.g₃ = 0 := by
  rw [he, ← L.derivWeierstrassP_sq h hh, derivWeierstrassP_half L h2]; ring

theorem e_sum : e₁ L + e₂ L + e₃ L = 0 := by
  have c1 := cubic_e L (e₁ L) (hp₁_notMem L) (two_hp₁_mem L) rfl
  have c2 := cubic_e L (e₂ L) (hp₂_notMem L) (two_hp₂_mem L) rfl
  have c3 := cubic_e L (e₃ L) (hp₃_notMem L) (two_hp₃_mem L) rfl
  have d12 := sub_ne_zero.2 (e₁_ne_e₂ L)
  have d13 := sub_ne_zero.2 (e₁_ne_e₃ L)
  have d23 := sub_ne_zero.2 (e₂_ne_e₃ L)
  have a12 : 4 * (e₁ L ^ 2 + e₁ L * e₂ L + e₂ L ^ 2) - L.g₂ = 0 := by
    apply mul_left_cancel₀ d12; linear_combination c1 - c2
  have a13 : 4 * (e₁ L ^ 2 + e₁ L * e₃ L + e₃ L ^ 2) - L.g₂ = 0 := by
    apply mul_left_cancel₀ d13; linear_combination c1 - c3
  apply mul_left_cancel₀ d23
  linear_combination (a12 - a13) / 4

theorem g₂_eq : L.g₂ = -4 * (e₁ L * e₂ L + e₁ L * e₃ L + e₂ L * e₃ L) := by
  have c1 := cubic_e L (e₁ L) (hp₁_notMem L) (two_hp₁_mem L) rfl
  have c2 := cubic_e L (e₂ L) (hp₂_notMem L) (two_hp₂_mem L) rfl
  have d12 := sub_ne_zero.2 (e₁_ne_e₂ L)
  have a12 : 4 * (e₁ L ^ 2 + e₁ L * e₂ L + e₂ L ^ 2) - L.g₂ = 0 := by
    apply mul_left_cancel₀ d12; linear_combination c1 - c2
  have hs := e_sum L
  have : e₃ L = -e₁ L - e₂ L := by linear_combination hs
  rw [this]; linear_combination -a12

theorem g₃_eq : L.g₃ = 4 * e₁ L * e₂ L * e₃ L := by
  have c1 := cubic_e L (e₁ L) (hp₁_notMem L) (two_hp₁_mem L) rfl
  have hs := e_sum L
  have hg := g₂_eq L
  have : e₃ L = -e₁ L - e₂ L := by linear_combination hs
  rw [this] at hg ⊢
  linear_combination -c1 - e₁ L * hg

/-- `℘'² = 4 (℘ - e₁)(℘ - e₂)(℘ - e₃)`. -/
theorem derivWeierstrassP_sq_factor {z : ℂ} (hz : z ∉ L.lattice) :
    L.derivWeierstrassP z ^ 2 =
      4 * (L.weierstrassP z - e₁ L) * (L.weierstrassP z - e₂ L) * (L.weierstrassP z - e₃ L) := by
  rw [L.derivWeierstrassP_sq z hz, g₂_eq L, g₃_eq L]
  have hs := e_sum L
  have : e₃ L = -e₁ L - e₂ L := by linear_combination hs
  rw [this]; ring

/-- `℘ v = e₁` only at `v ≡ ω₁/2`. -/
theorem add_hp₁_mem_of_eq_e₁ {v : ℂ} (hv : v ∉ L.lattice) (h : L.weierstrassP v = e₁ L) :
    v + hp₁ L ∈ L.lattice := by
  rcases eq_or_neg_of_weierstrassP_eq L hv (hp₁_notMem L) h with h' | h'
  · have := add_mem h' (two_hp₁_mem L)
    convert this using 1; ring
  · exact h'

end counting

section halfperiod

variable (L : PeriodPair)

theorem hpi_algebra (P Q E1 E2 E3 g : ℂ) (hX : P - E1 ≠ 0) (hs : E1 + E2 + E3 = 0)
    (hg : g = -4 * (E1 * E2 + E1 * E3 + E2 * E3))
    (hQ : Q ^ 2 = 4 * (P - E1) * (P - E2) * (P - E3)) :
    ((-((E1 - E2) * (E1 - E3)) * (6 * P ^ 2 - g / 2)) * (P - E1) ^ 2 -
        (-((E1 - E2) * (E1 - E3)) * Q) * (2 * (P - E1) * Q)) / ((P - E1) ^ 2) ^ 2 =
      6 * (E1 + (E1 - E2) * (E1 - E3) / (P - E1)) ^ 2 - g / 2 := by
  have h3 : E3 = -E1 - E2 := by linear_combination hs
  subst h3 hg
  field_simp
  linear_combination (4 * (E1 - E2) * (2 * E1 + E2)) * hQ

/-- The open set where `℘` is finite and different from `e₁`. -/
theorem isOpen_ne_e₁ : IsOpen {z : ℂ | z ∉ L.lattice ∧ L.weierstrassP z ≠ e₁ L} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hc := (analyticAt_weierstrassP L hz.1).continuousAt
  filter_upwards [(isOpen_compl_lattice L).mem_nhds hz.1, hc.eventually_ne hz.2] with w hw1 hw2
  exact ⟨hw1, hw2⟩

theorem hasDerivAt_hpiRHS {z : ℂ} (hz : z ∉ L.lattice) (hne : L.weierstrassP z ≠ e₁ L) :
    HasDerivAt (fun z => e₁ L + (e₁ L - e₂ L) * (e₁ L - e₃ L) / (L.weierstrassP z - e₁ L))
      (-((e₁ L - e₂ L) * (e₁ L - e₃ L)) * L.derivWeierstrassP z / (L.weierstrassP z - e₁ L) ^ 2) z := by
  have hd : HasDerivAt (fun z => L.weierstrassP z - e₁ L) (L.derivWeierstrassP z) z :=
    (hasDerivAt_weierstrassP L hz).sub_const _
  have := ((hasDerivAt_const z ((e₁ L - e₂ L) * (e₁ L - e₃ L))).div hd (sub_ne_zero.2 hne)).const_add
    (e₁ L)
  convert this using 1
  ring

/-- **Half-period formula** `℘(v + ω₁/2) = e₁ + (e₁ - e₂)(e₁ - e₃)/(℘ v - e₁)`. -/
theorem weierstrassP_add_hp₁ {v : ℂ} (hv : v ∉ L.lattice) (hv' : v + hp₁ L ∉ L.lattice) :
    L.weierstrassP (v + hp₁ L) =
      e₁ L + (e₁ L - e₂ L) * (e₁ L - e₃ L) / (L.weierstrassP v - e₁ L) := by
  set C := (e₁ L - e₂ L) * (e₁ L - e₃ L) with hC
  set y₁ := fun z => L.weierstrassP (z + hp₁ L) with hy₁
  set y₂ := fun z => e₁ L + C / (L.weierstrassP z - e₁ L) with hy₂
  set V : Set ℂ := {z : ℂ | z ∉ L.lattice ∧ L.weierstrassP z ≠ e₁ L} with hV
  have hVo : IsOpen V := isOpen_ne_e₁ L
  have hA₂ : ∀ z ∈ V, AnalyticAt ℂ y₂ z := by
    intro z hz
    exact analyticAt_const.add (analyticAt_const.div
      ((analyticAt_weierstrassP L hz.1).sub analyticAt_const) (sub_ne_zero.2 hz.2))
  have hderiv₂ : ∀ z ∈ V, deriv y₂ =ᶠ[𝓝 z]
      fun w => -C * L.derivWeierstrassP w / (L.weierstrassP w - e₁ L) ^ 2 := by
    intro z hz
    filter_upwards [hVo.mem_nhds hz] with w hw
    exact (hasDerivAt_hpiRHS L hw.1 hw.2).deriv
  have hode₂ : ∀ z ∈ V, deriv (deriv y₂) z = 6 * y₂ z ^ 2 - L.g₂ / 2 := by
    intro z hz
    rw [(hderiv₂ z hz).deriv_eq]
    have hP := hasDerivAt_weierstrassP L hz.1
    have hP' := (analyticAt_derivWeierstrassP L hz.1).differentiableAt.hasDerivAt
    have hden : HasDerivAt (fun w => (L.weierstrassP w - e₁ L) ^ 2)
        (2 * (L.weierstrassP z - e₁ L) * L.derivWeierstrassP z) z := by
      have := (hP.sub_const (e₁ L)).fun_pow 2
      convert this using 1; push_cast; ring
    have hX : L.weierstrassP z - e₁ L ≠ 0 := sub_ne_zero.2 hz.2
    have := (hP'.const_mul (-C)).fun_div hden (pow_ne_zero 2 hX)
    rw [this.deriv, deriv_derivWeierstrassP L hz.1]
    exact hpi_algebra _ _ _ _ _ _ hX (e_sum L) (g₂_eq L) (derivWeierstrassP_sq_factor L hz.1)
  -- local agreement at `ω₂/2`
  have hp₂V : hp₂ L ∈ V := ⟨hp₂_notMem L, fun h => e₁_ne_e₂ L (by rw [← h]; rfl)⟩
  have hsum : hp₂ L + hp₁ L = hp₃ L := by rw [add_comm]; exact hp₁_add_hp₂ L
  have hloc : y₁ =ᶠ[𝓝 (hp₂ L)] y₂ := by
    have h3 : hp₂ L + hp₁ L ∉ L.lattice := by rw [hsum]; exact hp₃_notMem L
    apply ode_unique (analyticAt_weierstrassP_comp_add L h3) (hA₂ _ hp₂V)
      (ode_weierstrassP_comp_add L h3)
    · filter_upwards [hVo.mem_nhds hp₂V] with z hz
      exact hode₂ z hz
    · simp only [hy₂, hsum]
      have d := sub_ne_zero.2 (e₁_ne_e₂ L).symm
      change e₃ L = e₁ L + C / (e₂ L - e₁ L)
      rw [hC]; field_simp; ring
    · rw [deriv_weierstrassP_comp_add, (hderiv₂ _ hp₂V).self_of_nhds]
      simp only [hsum, derivWeierstrassP_half L (two_hp₃_mem L), derivWeierstrassP_half L (two_hp₂_mem L)]
      simp
  -- global agreement
  set U : Set ℂ := {z | z ∈ V ∧ z + hp₁ L ∉ L.lattice} with hU
  have hUo : IsOpen U := hVo.inter ((isOpen_compl_lattice L).preimage
    (continuous_id.add continuous_const : Continuous fun z : ℂ => z + hp₁ L))
  have hS : ({z : ℂ | z ∈ L.lattice} ∪ {z | z + hp₁ L ∈ L.lattice}).Countable :=
    (countable_lattice L).union (countable_translate L _)
  have hUeq : U = ({z : ℂ | z ∈ L.lattice} ∪ {z | z + hp₁ L ∈ L.lattice})ᶜ := by
    ext z
    simp only [hU, hV, Set.mem_ofPred_eq, mem_compl_iff, mem_union, not_or]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun h => h2 (add_hp₁_mem_of_eq_e₁ L h1 h)⟩, h2⟩
  have hUc : IsPreconnected U := by rw [hUeq]; exact isPreconnected_compl_of_countable hS
  have hA₁U : AnalyticOnNhd ℂ y₁ U := fun z hz => analyticAt_weierstrassP_comp_add L hz.2
  have hA₂U : AnalyticOnNhd ℂ y₂ U := fun z hz => hA₂ z hz.1
  have hp₂U : hp₂ L ∈ U := ⟨hp₂V, by rw [hsum]; exact hp₃_notMem L⟩
  have hEq := hA₁U.eqOn_of_preconnected_of_eventuallyEq hA₂U hUc hp₂U hloc
  have hvU : v ∈ U := ⟨⟨hv, fun h => hv' (add_hp₁_mem_of_eq_e₁ L hv h)⟩, hv'⟩
  exact hEq hvU

/-- `(℘(v + ω₁/2) - e₁)(℘ v - e₁) = (e₁ - e₂)(e₁ - e₃)`. -/
theorem hpi_product {v : ℂ} (hv : v ∉ L.lattice) (hv' : v + hp₁ L ∉ L.lattice) :
    (L.weierstrassP (v + hp₁ L) - e₁ L) * (L.weierstrassP v - e₁ L) =
      (e₁ L - e₂ L) * (e₁ L - e₃ L) := by
  have hne : L.weierstrassP v - e₁ L ≠ 0 :=
    sub_ne_zero.2 fun h => hv' (add_hp₁_mem_of_eq_e₁ L hv h)
  rw [weierstrassP_add_hp₁ L hv hv']
  field_simp
  ring

end halfperiod

end Paper1Revision36
