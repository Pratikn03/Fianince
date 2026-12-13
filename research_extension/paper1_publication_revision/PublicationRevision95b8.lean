import PublicationRevision91

/-!
# Paper 1, Revision 95b8: hiding caps targeting (Online Supplement Proposition `prop:hiding`, S5.6)

The market is the one of Theorem S2.1 (`thm:eqinv`), with any finite population of linear traders (Revision 91);
exponential memory groups are a special case. The supervisor sees the prices at dates `t ≤ T` and its own probes, has a
private random seed, and targets with some probability that may be any function of these.

* `targetProb`: the probability of targeting. `supp_S5_6_i`: equal kernels give equal probabilities, for all probes,
  record lengths and decision rules, on one probability space; `supp_S5_6_i_law`: the same for two populations observed
  on different probability spaces; `supp_S5_6_i_adaptive`: the same when the probes react to past prices.
* `supp_S5_6_ii`, `supp_S5_6_iii`: the group's choice. `supp_S5_6`: the three parts for one market.
-/

open Finset Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace Paper1Revision95B

open Paper1Revision91 CurrentMM

variable {Ω E RI RD U : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace RI] [MeasurableSpace RD]
  [MeasurableSpace U]

omit [MeasurableSpace E] [MeasurableSpace RI] [MeasurableSpace RD] [MeasurableSpace U] in
/-- The probability that the supervisor targets the group: `δ` is the conditional probability of targeting given the
prices at dates `t ≤ T`, the probes and the supervisor's seed. A rule that does not randomize has values in `{0, 1}`.
-/
noncomputable def targetProb (μ : Measure Ω) (π : Primitives Ω E RI RD) (A : Ω → Paths) (T : ℕ)
    (δ : (Fin (T+1) → ℝ) → (ℕ → ℝ) → U → ℝ) (seed : Ω → U) : ℝ :=
  ∫ ω, δ (fun j => (A ω).price j) (π.probe ω) (seed ω) ∂μ

omit [MeasurableSpace E] [MeasurableSpace RI] [MeasurableSpace RD] [MeasurableSpace U] in
/-- **S5.6(i).** Two populations of linear traders whose total kernels agree at lags `m < T`, in the same market
(primitives, probes, signal rule, insider and dealer rules): whatever the probes, the record length `T` and the
decision rule, the supervisor targets the group with the same probability. -/
theorem supp_S5_6_i (μ : Measure Ω) (π : Primitives Ω E RI RD) (S : SignalRule E) (X : InsiderRule E RI)
    (P : DealerRule E RD) (T : ℕ) {J J' : ℕ} (k : Fin J → ℕ → ℝ) (k' : Fin J' → ℕ → ℝ)
    (hk : ∀ m < T, ∑ j, k j m = ∑ j, k' j m) (A B : Ω → Paths) (hA : ∀ ω, LinearMarket k π X P S ω (A ω))
    (hB : ∀ ω, LinearMarket k' π X P S ω (B ω)) (δ : (Fin (T+1) → ℝ) → (ℕ → ℝ) → U → ℝ) (seed : Ω → U) :
    targetProb μ π A T δ seed = targetProb μ π B T δ seed := by
  unfold targetProb
  congr 1
  funext ω
  have h := coupling T hk π X P S ω ((linearMarket_iff_kernelMarket k π X P S ω _).1 (hA ω))
    ((linearMarket_iff_kernelMarket k' π X P S ω _).1 (hB ω))
  have e : (fun j : Fin (T+1) => (A ω).price j) = fun j : Fin (T+1) => (B ω).price j :=
    funext fun j => (h j (Nat.lt_succ_iff.mp j.2)).1
  rw [e]

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace RI] [MeasurableSpace RD] [MeasurableSpace U] in
/-- The primitives with the probe trades replaced. -/
def withProbe (π : Primitives Ω E RI RD) (q : Ω → ℕ → ℝ) : Primitives Ω E RI RD := { π with probe := q }

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace RI] [MeasurableSpace RD] in
/-- **Coupling with adaptive probes.** The probe at date `t` is a function `β` of the prices at dates before `t` and of
a number `z`. Kernels that agree at lags `m < T` give the same prices at every date `t ≤ T`. -/
theorem coupling_adaptive (T : ℕ) {k k' : ℕ → ℝ} (hk : ∀ m < T, k m = k' m) (π : Primitives Ω E RI RD)
    (S : SignalRule E)
    (X : InsiderRule E RI) (P : DealerRule E RD) (β : (t : ℕ) → (Fin t → ℝ) → ℝ) (ω : Ω) {A B : Paths}
    (hA : KernelMarket k (withProbe π fun _ t => β t fun j => A.price j) X P S ω A)
    (hB : KernelMarket k' (withProbe π fun _ t => β t fun j => B.price j) X P S ω B) : ∀ t ≤ T, A.price t =
    B.price t := by
  have key : ∀ t ≤ T, A.price t = B.price t ∧ A.order t = B.order t ∧ A.signal t = B.signal t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      have hist : histOf π ω A t = histOf π ω B t := by
        funext j
        have h := ih j j.2 (j.2.le.trans ht)
        simp only [histOf, h.1, h.2.1, h.2.2]
      have hpr : (fun j : Fin t => A.price j) = fun j : Fin t => B.price j :=
        funext fun j => (ih j j.2 (j.2.le.trans ht)).1
      have hf : A.flow t = B.flow t := by
        rw [hA.2, hB.2]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        rw [hk m (hm.trans_le ht), (ih (t - 1 - m) (by omega) (by omega)).2.2]
      have ea := hA.1.insider t
      have eb := hB.1.insider t
      have hx : A.trade t = B.trade t := by
        rw [ea, eb]; exact congrArg (fun h => X t (π.value ω) h (π.seedI ω)) hist
      have oa : A.order t = A.trade t + π.noise ω t + (β t fun j => A.price j) + A.flow t := hA.1.order t
      have ob : B.order t = B.trade t + π.noise ω t + (β t fun j => B.price j) + B.flow t := hB.1.order t
      have ho : A.order t = B.order t := by rw [oa, ob, hx, hf, hpr]
      have pa : A.price t = P t (histOf π ω A t) (A.order t) (π.seedD ω) := hA.1.dealer t
      have pb : B.price t = P t (histOf π ω B t) (B.order t) (π.seedD ω) := hB.1.dealer t
      have hp : A.price t = B.price t := by rw [pa, pb, hist, ho]
      refine ⟨hp, ho, ?_⟩
      rw [hA.1.signal, hB.1.signal]
      congr 1
      funext j
      rcases Nat.lt_or_ge j.1 t with h | h
      · exact (ih j h (h.le.trans ht)).1
      · rw [show j.1 = t by omega]; exact hp
  exact fun t ht => (key t ht).1

omit [MeasurableSpace E] [MeasurableSpace RI] [MeasurableSpace RD] [MeasurableSpace U] in
/-- **S5.6(i), adaptive probes.** The supervisor's probe at date `t` is any function `β` of the prices it has seen
before `t` and of its private seed; the decision `δ` is any function of the prices at dates `t ≤ T` and of the seed
(which determine the probes). Two populations whose total kernels agree at lags `m < T` are targeted with the same
probability. -/
theorem supp_S5_6_i_adaptive (μ : Measure Ω) (π : Primitives Ω E RI RD) (S : SignalRule E) (X : InsiderRule E RI)
    (P : DealerRule E RD) (T : ℕ) {J J' : ℕ} (k : Fin J → ℕ → ℝ) (k' : Fin J' → ℕ → ℝ)
    (hk : ∀ m < T, ∑ j, k j m = ∑ j, k' j m) (β : (t : ℕ) → (Fin t → ℝ) → U → ℝ) (seed : Ω → U) (A B : Ω → Paths)
    (hA : ∀ ω, LinearMarket k (withProbe π fun ω t => β t (fun j => (A ω).price j) (seed ω)) X P S ω (A ω))
    (hB : ∀ ω, LinearMarket k' (withProbe π fun ω t => β t (fun j => (B ω).price j) (seed ω)) X P S ω (B ω))
    (δ : (Fin (T+1) → ℝ) → U → ℝ) :
    ∫ ω, δ (fun j => (A ω).price j) (seed ω) ∂μ = ∫ ω, δ (fun j => (B ω).price j) (seed ω) ∂μ := by
  congr 1
  funext ω
  have h1 := (linearMarket_iff_kernelMarket k _ X P S ω _).1 (hA ω)
  have h2 := (linearMarket_iff_kernelMarket k' _ X P S ω _).1 (hB ω)
  have h := coupling_adaptive (A := A ω) (B := B ω) T hk π S X P (fun t p => β t p (seed ω)) ω
    ⟨⟨h1.1.insider, h1.1.order, h1.1.dealer, h1.1.signal⟩, h1.2⟩
        ⟨⟨h2.1.insider, h2.1.order, h2.1.dealer, h2.1.signal⟩, h2.2⟩
  have e : (fun j : Fin (T+1) => (A ω).price j) = fun j : Fin (T+1) => (B ω).price j :=
    funext fun j => h j (Nat.lt_succ_iff.mp j.2)
  rw [e]

/-- **S5.6(i), two probability spaces.** The primitives and the supervisor's seed have the same joint law for the two
populations; the rules and the decision are measurable. -/
theorem supp_S5_6_i_law {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω) (μ' : Measure Ω') {π : Primitives Ω E RI RD}
    (hπ : π.Meas) {π' : Primitives Ω' E RI RD} (hπ' : π'.Meas) {S : SignalRule E} {X : InsiderRule E RI}
    {P : DealerRule E RD} (hR : MeasRules X P S) (T : ℕ) {J J' : ℕ} (k : Fin J → ℕ → ℝ) (k' : Fin J' → ℕ → ℝ)
    (hk : ∀ m < T, ∑ j, k j m = ∑ j, k' j m) (A : Ω → Paths) (B : Ω' → Paths)
    (hA : ∀ ω, LinearMarket k π X P S ω (A ω)) (hB : ∀ ω, LinearMarket k' π' X P S ω (B ω))
    (δ : (Fin (T+1) → ℝ) → (ℕ → ℝ) → U → ℝ) (hδ : Measurable fun z : (Fin (T+1) → ℝ) × (ℕ → ℝ) × U => δ z.1 z.2.1 z.2.2)
    (seed : Ω → U) (hs : Measurable seed) (seed' : Ω' → U) (hs' : Measurable seed')
    (hlaw : μ.map (fun ω => (π.all ω, seed ω)) = μ'.map fun ω => (π'.all ω, seed' ω)) :
    targetProb μ π A T δ seed = targetProb μ' π' B T δ seed' := by
  -- the price path as a function of the primitives
  let g : PrimValues E RI RD × U → ℝ := fun z =>
    δ (fun j => (runPaths (linPopKernel k) canon X P S z.1).price j) (canon.probe z.1) z.2
  have hprice : Measurable fun a : PrimValues E RI RD => fun j : Fin (T+1) =>
      (runPaths (linPopKernel k) canon X P S a).price j := by
    have h1 := obsAll_measurable (canon_meas (E := E) (RI := RI) (RD := RD)) hR
      (fun a => runPaths_market (linPopKernel k) canon X P S a)
    refine Measurable.of_eval fun j => ?_
    have h2 := measurable_fst.comp ((measurable_pi_apply j.1).comp h1)
    exact h2
  have hg : Measurable g :=
    hδ.comp ((hprice.comp measurable_fst).prodMk (((canon_meas (E := E) (RI := RI) (RD := RD)).probe.comp
      measurable_fst).prodMk measurable_snd))
  have e1 : targetProb μ π A T δ seed = ∫ z, g z ∂μ.map (fun ω => (π.all ω, seed ω)) := by
    rw [integral_map (hπ.all.prodMk hs).aemeasurable hg.aestronglyMeasurable]
    unfold targetProb
    congr 1; funext ω
    have h1 := (kernelMarket_iff (linPopKernel k) π X P S ω (A ω)).1
        ((linearMarket_iff_kernelMarket k π X P S ω _).1 (hA ω))
    simp only [g]
    rw [h1, runPaths_canon]; rfl
  have e2 : targetProb μ' π' B T δ seed' = ∫ z, g z ∂μ'.map (fun ω => (π'.all ω, seed' ω)) := by
    rw [integral_map (hπ'.all.prodMk hs').aemeasurable hg.aestronglyMeasurable]
    unfold targetProb
    congr 1; funext ω
    have h1 := (kernelMarket_iff (linPopKernel k') π' X P S ω (B ω)).1
      ((linearMarket_iff_kernelMarket k' π' X P S ω _).1 (hB ω))
    have h2 := coupling T (fun m hm => (hk m hm).symm) canon X P S (π'.all ω)
        (runPaths_market (linPopKernel k') canon X P S _)
      (runPaths_market (linPopKernel k) canon X P S _)
    simp only [g]
    have h3 : (fun j : Fin (T+1) => (B ω).price j) =
        fun j : Fin (T+1) => (runPaths (linPopKernel k) canon X P S (π'.all ω)).price j := by
      funext j
      rw [h1, runPaths_canon]
      exact (h2 j (Nat.lt_succ_iff.mp j.2)).1
    rw [h3]; rfl
  rw [e1, e2, hlaw]

section Choice

variable {R : Type*}

/-- **S5.6(ii).** Rules `ρ` with private cost `C ρ ≥ 0` and targeting probability `p ρ`; being targeted costs `L > 0`
(the paper's `P`). If `ρ*` minimizes the expected cost `C + L p` and `ρ₀` is available, then
`p(ρ*) ≤ p(ρ₀) + (C(ρ₀) - C(ρ*))/L ≤ p(ρ₀) + C(ρ₀)/L`. -/
theorem supp_S5_6_ii (C p : R → ℝ) (hC : ∀ ρ, 0 ≤ C ρ) (L : ℝ) (hL : 0 < L) (ρ₀ ρs : R)
    (hmin : ∀ ρ, C ρs+L*p ρs ≤ C ρ+L*p ρ) :
    p ρs ≤ p ρ₀+(C ρ₀-C ρs)/L ∧ p ρ₀+(C ρ₀-C ρs)/L ≤ p ρ₀+C ρ₀/L := by
  constructor
  · have h := hmin ρ₀
    have e : p ρ₀+(C ρ₀-C ρs)/L = (L*p ρ₀+(C ρ₀-C ρs))/L := by field_simp
    rw [e, le_div_iff₀ hL]
    linarith
  · have := div_le_div_of_nonneg_right (show C ρ₀-C ρs ≤ C ρ₀ by linarith [hC ρs]) hL.le
    linarith

/-- The group's two rules: `false` is the original rule, `true` is `ρ₀`. -/
def twoCost (C₀ : ℝ) : Bool → ℝ := fun b => if b then C₀ else 0

/-- Their targeting probabilities. -/
def twoProb (πT α : ℝ) : Bool → ℝ := fun b => if b then α else πT

/-- **S5.6(iii).** Two rules: the original one with cost zero and targeting probability `π_T` on a record of length
`T`, and `ρ₀` with cost `C₀` and targeting probability `α`. If `π_T > α + C₀/L`, then `ρ₀` is the only minimizer of the
expected cost. If `π_T → 1` and `L (1 - α) > C₀`, this holds for all large `T`, and the targeting probability is then
`α`. -/
theorem supp_S5_6_iii (L C₀ α : ℝ) (hL : 0 < L) :
    (∀ πT : ℝ, α+C₀/L < πT → ∀ b, (∀ b', twoCost C₀ b+L*twoProb πT α b ≤ twoCost C₀ b'+L*twoProb πT α b') ↔ b = true) ∧
    ∀ π : ℕ → ℝ, Tendsto π atTop (𝓝 1) → C₀ < L*(1-α) → ∀ᶠ T in atTop, α+C₀/L < π T ∧
      ∀ b, (∀ b', twoCost C₀ b+L*twoProb (π T) α b ≤ twoCost C₀ b'+L*twoProb (π T) α b') →
        b = true ∧ twoProb (π T) α b = α := by
  have key (πT : ℝ) (h : α+C₀/L < πT) (b : Bool) :
      (∀ b', twoCost C₀ b+L*twoProb πT α b ≤ twoCost C₀ b'+L*twoProb πT α b') ↔ b = true := by
    have h1 : C₀+L*α < L*πT := by
      have := mul_lt_mul_of_pos_left h hL
      rw [mul_add, mul_div_cancel₀ _ hL.ne'] at this
      linarith
    constructor
    · intro hb
      cases b
      · have := hb true
        simp only [twoCost, twoProb, Bool.false_eq_true, ite_false, ite_true, zero_add] at this
        linarith
      · rfl
    · rintro rfl b'
      cases b'
      · simp only [twoCost, twoProb, Bool.false_eq_true, ite_false, ite_true, zero_add]; linarith
      · exact le_rfl
  refine ⟨key, fun π hπ hC => ?_⟩
  have h1 : α+C₀/L < 1 := by
    have : C₀/L < 1-α := by rw [div_lt_iff₀ hL]; linarith
    linarith
  filter_upwards [hπ.eventually_const_lt h1] with T hT
  refine ⟨hT, fun b hb => ?_⟩
  have hb' := (key _ hT b).1 hb
  subst hb'
  exact ⟨rfl, rfl⟩

omit [MeasurableSpace E] [MeasurableSpace RI] [MeasurableSpace RD] [MeasurableSpace U] in
/-- **Proposition S5.6(i)-(ii) in one market.** The group's rule `ρ` fixes the population `pop ρ`. One available rule
`ρ₀` gives the population the kernel of a population `k'` that the supervisor targets with probability `α`. Then `ρ₀`
is targeted with probability `α`, and every cost-minimizing rule is targeted with probability at most `α + C(ρ₀)/L`. -/
theorem supp_S5_6 (μ : Measure Ω) (π : Primitives Ω E RI RD) (S : SignalRule E) (X : InsiderRule E RI)
    (P : DealerRule E RD) (T : ℕ) (J : R → ℕ) (pop : (ρ : R) → Fin (J ρ) → ℕ → ℝ) {J' : ℕ} (k' : Fin J' → ℕ → ℝ)
    (ρ₀ : R)
    (hk : ∀ m, ∑ j, pop ρ₀ j m = ∑ j, k' j m) (A : R → Ω → Paths) (B : Ω → Paths)
    (hA : ∀ ρ ω, LinearMarket (pop ρ) π X P S ω (A ρ ω)) (hB : ∀ ω, LinearMarket k' π X P S ω (B ω))
    (δ : (Fin (T+1) → ℝ) → (ℕ → ℝ) → U → ℝ) (seed : Ω → U) (α : ℝ) (hα : targetProb μ π B T δ seed = α)
    (C : R → ℝ) (hC : ∀ ρ, 0 ≤ C ρ) (L : ℝ) (hL : 0 < L) :
    targetProb μ π (A ρ₀) T δ seed = α ∧
      ∀ ρs, (∀ ρ, C ρs+L*targetProb μ π (A ρs) T δ seed ≤ C ρ+L*targetProb μ π (A ρ) T δ seed) →
        targetProb μ π (A ρs) T δ seed ≤ α+(C ρ₀-C ρs)/L ∧ α+(C ρ₀-C ρs)/L ≤ α+C ρ₀/L := by
  have h0 : targetProb μ π (A ρ₀) T δ seed = α := by
    rw [← hα]; exact supp_S5_6_i μ π S X P T (pop ρ₀) k' (fun m _ => hk m) (A ρ₀) B (hA ρ₀) hB δ seed
  refine ⟨h0, fun ρs hmin => ?_⟩
  have := supp_S5_6_ii C (fun ρ => targetProb μ π (A ρ) T δ seed) hC L hL ρ₀ ρs hmin
  rwa [h0] at this

end Choice

end Paper1Revision95B
