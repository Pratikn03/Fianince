import PublicationRevision91a
import PublicationRevision91b
import PublicationRevision91c
import PublicationRevision91d
import PublicationRevision91e

/-!
# Paper 1, Revision 91: general public signals and equality in law

One final statement for each printed result, assembled from files 91a-91e:

* `main_4_1` (Theorem 4.1, `n:suff`), `main_4_2` (Theorem 4.2, `n:ident`), `main_4_2_finite`;
* `supp_S2_1_item1` to `supp_S2_1_item4` and `supp_S2_1_i` to `supp_S2_1_iv` (Theorem S2.1, `thm:eqinv`), `supp_S2_1`;
* `supp_S2_2_i`, `supp_S2_2_ii`, `supp_S2_2_iii` (Proposition S2.2, `prop:anylinear`), `supp_S2_2`;
* `supp_S2_3_i`, `supp_S2_3_ii` (Theorem S2.3, `thm:merged`), `supp_S2_3`.

`Invariance` and `InvarianceAll` collect what "coincide" means: paths for every profile and realization, games that end
by `T`, and laws for random primitives. They are conclusions only; no hypothesis is hidden in them.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace Paper1Revision91

open CurrentMM

variable {Ω E RI RD : Type*}

/-! ## What coincides -/

/-- Two games agree in everything: payoffs, public histories, trades and inventories of every profile in every state,
Nash equilibria of expected payoffs for all laws of the state and all strategy sets, public information, conditional
expected payoffs given public information, and the solution set of every concept that is a function of the game. -/
def SameGame [MeasurableSpace Ω] [MeasurableSpace E] {T : ℕ} (G G' : GameForm Ω E RI RD T) : Prop :=
  (G.payI = G'.payI ∧ G.payD = G'.payD) ∧
  (G.history = G'.history ∧ G.trades = G'.trades ∧ G.inventory = G'.inventory) ∧
  (∀ (μ : Measure Ω) AI AD σ, IsNash μ AI AD G σ ↔ IsNash μ AI AD G' σ) ∧
  (∀ σ t (ht : t ≤ T + 1), G.publicInfo σ t ht = G'.publicInfo σ t ht) ∧
  (∀ (μ : Measure Ω) σ t (ht : t ≤ T + 1), μ[G.payI σ | G.publicInfo σ t ht] = μ[G'.payI σ | G'.publicInfo σ t ht] ∧
    μ[G.payD σ | G.publicInfo σ t ht] = μ[G'.payD σ | G'.publicInfo σ t ht]) ∧
  ∀ Sol : GameForm Ω E RI RD T → Set (Profile E RI RD), Sol G = Sol G'

variable [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace RI] [MeasurableSpace RD]

/-- Two markets `M`, `M'` (conditions on the paths, for given rules and state) and their games `G`, `G'` coincide
through date `T`:
1. for every strategy profile and every realization each market has exactly one solution, and the two solutions agree
   at every date `t ≤ T` in price, total order flow, insider trades, signal, aggregate flow, realized insider profit
   and dealer inventory;
2. for every end date `T₀ ≤ T` and all payoffs the games are the same;
3. if the primitives are random variables and the rules are measurable, the observables through `T` are measurable and
   their joint law with the primitives is the same in both markets, for every law `μ` of the state. -/
def Invariance (π : Primitives Ω E RI RD) (S : SignalRule E) (T : ℕ)
    (M M' : InsiderRule E RI → DealerRule E RD → Ω → Paths → Prop)
    (G G' : (T₀ : ℕ) → Payoff Ω E T₀ → Payoff Ω E T₀ → GameForm Ω E RI RD T₀) : Prop :=
  (∀ X P ω, (∃! A, M X P ω A) ∧ (∃! B, M' X P ω B) ∧
    ∀ A B, M X P ω A → M' X P ω B → AgreeUpTo T (π.value ω) A B) ∧
  (∀ T₀ ≤ T, ∀ uI uD, SameGame (G T₀ uI uD) (G' T₀ uI uD)) ∧
  (π.Meas → ∀ X P, MeasRules X P S → ∀ A B : Ω → Paths, (∀ ω, M X P ω (A ω)) → (∀ ω, M' X P ω (B ω)) →
    Measurable (fun ω => obsUpTo T (π.value ω) (A ω)) ∧ Measurable (fun ω => obsUpTo T (π.value ω) (B ω)) ∧
    ∀ μ : Measure Ω, μ.map (fun ω => (π.all ω, obsUpTo T (π.value ω) (A ω))) =
      μ.map (fun ω => (π.all ω, obsUpTo T (π.value ω) (B ω))))

/-- The two markets coincide at every horizon: `Invariance` for every `T`, equal paths at all dates, and equal laws of
the whole sequences of observables, with the product σ-algebra. -/
def InvarianceAll (π : Primitives Ω E RI RD) (S : SignalRule E)
    (M M' : InsiderRule E RI → DealerRule E RD → Ω → Paths → Prop)
    (G G' : (T₀ : ℕ) → Payoff Ω E T₀ → Payoff Ω E T₀ → GameForm Ω E RI RD T₀) : Prop :=
  (∀ T, Invariance π S T M M' G G') ∧
  (∀ X P ω A B, M X P ω A → M' X P ω B → A = B) ∧
  (π.Meas → ∀ X P, MeasRules X P S → ∀ A B : Ω → Paths, (∀ ω, M X P ω (A ω)) → (∀ ω, M' X P ω (B ω)) →
    Measurable (fun ω => obsAll (π.value ω) (A ω)) ∧ Measurable (fun ω => obsAll (π.value ω) (B ω)) ∧
    ∀ μ : Measure Ω, μ.map (fun ω => (π.all ω, obsAll (π.value ω) (A ω))) =
      μ.map (fun ω => (π.all ω, obsAll (π.value ω) (B ω))))

theorem kernel_invariance (π : Primitives Ω E RI RD) (S : SignalRule E) (T : ℕ) {k k' : ℕ → ℝ}
    (hk : ∀ m < T, k m = k' m) :
    Invariance π S T (fun X P ω A => KernelMarket k π X P S ω A) (fun X P ω A => KernelMarket k' π X P S ω A)
      (fun T₀ uI uD => kernelGame k π S T₀ uI uD) (fun T₀ uI uD => kernelGame k' π S T₀ uI uD) := by
  refine ⟨fun X P ω => ⟨⟨_, runPaths_market k π X P S ω, fun A hA => (kernelMarket_iff k π X P S ω A).1 hA⟩,
    ⟨_, runPaths_market k' π X P S ω, fun A hA => (kernelMarket_iff k' π X P S ω A).1 hA⟩,
    fun A B hA hB => coupling T hk π X P S ω hA hB⟩,
    fun T₀ hT uI uD => same_equilibria T hk π S T₀ hT uI uD, fun hπ X P hR A B hA hB => ⟨?_, ?_, fun μ => ?_⟩⟩
  · exact obsUpTo_measurable hπ hR hA T
  · exact obsUpTo_measurable hπ hR hB T
  · exact law_two_spaces T hk hπ hπ hR μ μ rfl hA hB

theorem kernel_invariance_all (π : Primitives Ω E RI RD) (S : SignalRule E) {k k' : ℕ → ℝ} (hk : ∀ m, k m = k' m) :
    InvarianceAll π S (fun X P ω A => KernelMarket k π X P S ω A) (fun X P ω A => KernelMarket k' π X P S ω A)
      (fun T₀ uI uD => kernelGame k π S T₀ uI uD) (fun T₀ uI uD => kernelGame k' π S T₀ uI uD) := by
  refine ⟨fun T => kernel_invariance π S T fun m _ => hk m, fun X P ω A B hA hB => ?_,
    fun hπ X P hR A B hA hB => ⟨obsAll_measurable hπ hR hA, obsAll_measurable hπ hR hB, fun μ => ?_⟩⟩
  · rw [(kernelMarket_iff k π X P S ω A).1 hA, (kernelMarket_iff k' π X P S ω B).1 hB, show k = k' from funext hk]
  · exact law_all_two_spaces hk hπ hπ hR μ μ rfl hA hB

/-- Feedback groups whose kernels agree at lags `m < T`. -/
theorem group_invariance (π : Primitives Ω E RI RD) (S : SignalRule E) (T : ℕ) {K K' : ℕ} (w r : Fin K → ℝ)
    (w' r' : Fin K' → ℝ) (hk : ∀ m < T, eqKernel w r m = eqKernel w' r' m) :
    Invariance π S T (fun X P ω A => GroupMarket w r π X P S ω A) (fun X P ω A => GroupMarket w' r' π X P S ω A)
      (groupGame w r π S) (groupGame w' r' π S) := by
  simp only [groupMarket_iff_kernelMarket]
  exact kernel_invariance π S T hk

theorem group_invariance_all (π : Primitives Ω E RI RD) (S : SignalRule E) {K K' : ℕ} (w r : Fin K → ℝ)
    (w' r' : Fin K' → ℝ) (hk : ∀ m, eqKernel w r m = eqKernel w' r' m) :
    InvarianceAll π S (fun X P ω A => GroupMarket w r π X P S ω A) (fun X P ω A => GroupMarket w' r' π X P S ω A)
      (groupGame w r π S) (groupGame w' r' π S) := by
  simp only [groupMarket_iff_kernelMarket]
  exact kernel_invariance_all π S hk

/-- Linear traders whose summed kernels agree at lags `m < T`. -/
theorem linear_invariance (π : Primitives Ω E RI RD) (S : SignalRule E) (T : ℕ) {J J' : ℕ} (k : Fin J → ℕ → ℝ)
    (k' : Fin J' → ℕ → ℝ) (hk : ∀ m < T, linPopKernel k m = linPopKernel k' m) :
    Invariance π S T (fun X P ω A => LinearMarket k π X P S ω A) (fun X P ω A => LinearMarket k' π X P S ω A)
      (linearGame k π S) (linearGame k' π S) := by
  simp only [linearMarket_iff_kernelMarket]
  exact kernel_invariance π S T hk

theorem linear_invariance_all (π : Primitives Ω E RI RD) (S : SignalRule E) {J J' : ℕ} (k : Fin J → ℕ → ℝ)
    (k' : Fin J' → ℕ → ℝ) (hk : ∀ m, linPopKernel k m = linPopKernel k' m) :
    InvarianceAll π S (fun X P ω A => LinearMarket k π X P S ω A) (fun X P ω A => LinearMarket k' π X P S ω A)
      (linearGame k π S) (linearGame k' π S) := by
  simp only [linearMarket_iff_kernelMarket]
  exact kernel_invariance_all π S hk

/-! ## Main Theorem 4.1 -/

/-- **Main Theorem 4.1 (the kernel is sufficient).** For any primitives (a random or fixed fundamental, exogenous public
variables, noise, probes, private seeds) and any public signal `S_t(p_0,…,p_t; F_0,…,F_t; e_0,…,e_t)`:
1. feedback groups with `k_m = k'_m` for `m < T` give markets and games that coincide through `T`;
2. with equal kernels at every lag they coincide at every horizon;
3, 4. the same for any finite populations of causal linear traders, with `k` the sum of the individual kernels;
5. the weight of the largest group is not invariant: two configurations with positive weights and rates in `(0,1)` have
   equal kernels at every lag and largest weights `2` and `1`. -/
theorem main_4_1 (π : Primitives Ω E RI RD) (S : SignalRule E) :
    (∀ (T : ℕ) {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ), (∀ m < T, eqKernel w r m = eqKernel w' r' m) →
      Invariance π S T (fun X P ω A => GroupMarket w r π X P S ω A) (fun X P ω A => GroupMarket w' r' π X P S ω A)
        (groupGame w r π S) (groupGame w' r' π S)) ∧
    (∀ {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ), (∀ m, eqKernel w r m = eqKernel w' r' m) →
      InvarianceAll π S (fun X P ω A => GroupMarket w r π X P S ω A) (fun X P ω A => GroupMarket w' r' π X P S ω A)
        (groupGame w r π S) (groupGame w' r' π S)) ∧
    (∀ (T : ℕ) {J J' : ℕ} (k : Fin J → ℕ → ℝ) (k' : Fin J' → ℕ → ℝ), (∀ m < T, ∑ j, k j m = ∑ j, k' j m) →
      Invariance π S T (fun X P ω A => LinearMarket k π X P S ω A) (fun X P ω A => LinearMarket k' π X P S ω A)
        (linearGame k π S) (linearGame k' π S)) ∧
    (∀ {J J' : ℕ} (k : Fin J → ℕ → ℝ) (k' : Fin J' → ℕ → ℝ), (∀ m, ∑ j, k j m = ∑ j, k' j m) →
      InvarianceAll π S (fun X P ω A => LinearMarket k π X P S ω A) (fun X P ω A => LinearMarket k' π X P S ω A)
        (linearGame k π S) (linearGame k' π S)) ∧
    ∃ (w r : Fin 1 → ℝ) (w' r' : Fin 2 → ℝ), (∀ i, 0 < w i ∧ r i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ i, 0 < w' i ∧ r' i ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ m, eqKernel w r m = eqKernel w' r' m) ∧
      largestWeight w = 2 ∧ largestWeight w' = 1 := by
  refine ⟨fun T _ _ w r w' r' h => group_invariance π S T w r w' r' h,
    fun w r w' r' h => group_invariance_all π S w r w' r' h, fun T _ _ k k' h => linear_invariance π S T k k' h,
    fun k k' h => linear_invariance_all π S k k' h, ![2], ![1 / 2], ![1, 1], ![1 / 2, 1 / 2], fun i => ?_, fun i => ?_,
    (largest_weight_not_invariant (1 / 2)).1, (largest_weight_not_invariant (1 / 2)).2.2⟩
  · fin_cases i; norm_num
  · fin_cases i <;> norm_num

/-! ## Main Theorem 4.2 -/

/-- **Main Theorem 4.2 (what prices identify).** In model (1) with known `a` and `κ ≠ 0`, `x_{-1} = 0`, zero initial
group states and no news, every economy has exactly one price response to each probe sequence, and two economies have
identical responses to every probe sequence if and only if their measures `M = ∑_i q_i η_i δ_{1-η_i}` coincide. -/
theorem main_4_2 (a κ : ℝ) (hκ : κ ≠ 0) {K K' : ℕ} (q η : Fin K → ℝ) (q' η' : Fin K' → ℝ) :
    (∀ v, (∃! x, IsResponse a κ q η v x) ∧ ∃! x, IsResponse a κ q' η' v x) ∧
    ((∀ v x x', IsResponse a κ q η v x → IsResponse a κ q' η' v x' → x = x') ↔
      econMeasure q η = econMeasure q' η') :=
  ⟨fun v => ⟨exists_unique_response a κ q η v, exists_unique_response a κ q' η' v⟩,
    responses_iff_measure a κ hκ q η q' η'⟩

/-- Theorem 4.2 on a finite horizon. Identical responses on dates `0,…,T` to every probe sequence mean equal kernels at
lags `m < T`; they imply equal measures when `T ≥ K + K'`, and need not when `T = 3` and `K = K' = 2`. -/
theorem main_4_2_finite (a κ : ℝ) (hκ : κ ≠ 0) :
    (∀ (T : ℕ) {K K' : ℕ} (q η : Fin K → ℝ) (q' η' : Fin K' → ℝ),
      ((∀ v x x', IsResponse a κ q η v x → IsResponse a κ q' η' v x' → ∀ t ≤ T, x t = x' t) ↔
        ∀ m < T, econKernel q η m = econKernel q' η' m) ∧
      (K + K' ≤ T → (∀ v x x', IsResponse a κ q η v x → IsResponse a κ q' η' v x' → ∀ t ≤ T, x t = x' t) →
        econMeasure q η = econMeasure q' η')) ∧
    ∃ q η q' η' : Fin 2 → ℝ, (∀ i, 0 < q i ∧ η i ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ i, 0 < q' i ∧ η' i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ v x x', IsResponse a κ q η v x → IsResponse a κ q' η' v x' → ∀ t ≤ 3, x t = x' t) ∧
      econMeasure q η ≠ econMeasure q' η' := by
  refine ⟨fun T _ _ q η q' η' => ⟨responses_iff_kernel a κ hκ T q η q' η', fun hT h =>
    long_record_identifies a κ hκ T hT q η q' η' h⟩, ?_⟩
  obtain ⟨q, η, q', η', h1, h2, h3, h4⟩ := short_record_does_not_identify
  exact ⟨q, η, q', η', h1, h2, h3 a κ, h4⟩

/-! ## Theorem S2.1, the four items that describe the market -/

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace RI] [MeasurableSpace RD] in
/-- The public history before `t` depends on the kernel, the value, the seeds and the primitives at dates before `t`. -/
theorem history_causal (k : ℕ → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI) (P : DealerRule E RD)
    (S : SignalRule E) (ω ω' : Ω) (hv : π.value ω = π.value ω') (hI : π.seedI ω = π.seedI ω')
    (hD : π.seedD ω = π.seedD ω') (t : ℕ) (h : ∀ j < t, π.fund ω j = π.fund ω' j ∧ π.exo ω j = π.exo ω' j ∧
      π.noise ω j = π.noise ω' j ∧ π.probe ω j = π.probe ω' j) :
    runHist k π X P S ω t = runHist k π X P S ω' t := by
  induction t with
  | zero => funext j; exact j.elim0
  | succ t ih =>
    have e := ih fun j hj => h j (hj.trans (Nat.lt_succ_self t))
    obtain ⟨h1, h2, h3, h4⟩ := h t (Nat.lt_succ_self t)
    have hF : (fun j : Fin (t + 1) => π.fund ω j) = fun j : Fin (t + 1) => π.fund ω' j := funext fun j => (h j j.2).1
    have he : (fun j : Fin (t + 1) => π.exo ω j) = fun j : Fin (t + 1) => π.exo ω' j := funext fun j => (h j j.2).2.1
    simp only [runHist, stepAt, e, hv, hI, hD, h1, h2, h3, h4, hF, he]

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace RI] [MeasurableSpace RD] in
/-- **S2.1, first item: the value and the noise trades.** For every realization of the primitives and all rules the
market equations have exactly one solution, and total order flow is `Y_t = X_t + z_t + f_t` when there is no probe. -/
theorem supp_S2_1_item1 {K : ℕ} (w r : Fin K → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI)
    (P : DealerRule E RD) (S : SignalRule E) (ω : Ω) :
    (∃! A, GroupMarket w r π X P S ω A) ∧ ∀ A, GroupMarket w r π X P S ω A → π.probe ω = 0 →
      ∀ t, A.order t = A.trade t + π.noise ω t + A.flow t := by
  refine ⟨⟨_, (groupMarket_iff w r π X P S ω _).2 rfl, fun A hA => (groupMarket_iff w r π X P S ω A).1 hA⟩,
    fun A hA hp t => ?_⟩
  rw [hA.1.order t, hp, Pi.zero_apply, add_zero]

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace RI] [MeasurableSpace RD] in
/-- **S2.1, second item: the insider.** Her trade is `X_t(v, H_{t-1})`. It is the same in two states with the same
value, seeds and primitives at dates before `t`. -/
theorem supp_S2_1_item2 {K : ℕ} (w r : Fin K → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI)
    (P : DealerRule E RD) (S : SignalRule E) (ω ω' : Ω) (A A' : Paths) (hA : GroupMarket w r π X P S ω A)
    (hA' : GroupMarket w r π X P S ω' A') (t : ℕ) :
    A.trade t = X t (π.value ω) (histOf π ω A t) (π.seedI ω) ∧
    (π.value ω = π.value ω' → π.seedI ω = π.seedI ω' → π.seedD ω = π.seedD ω' →
      (∀ j < t, π.fund ω j = π.fund ω' j ∧ π.exo ω j = π.exo ω' j ∧ π.noise ω j = π.noise ω' j ∧
        π.probe ω j = π.probe ω' j) → A.trade t = A'.trade t) := by
  refine ⟨hA.1.insider t, fun hv hI hD h => ?_⟩
  rw [hA.1.insider t, hA'.1.insider t, (groupMarket_iff w r π X P S ω A).1 hA,
    (groupMarket_iff w r π X P S ω' A').1 hA', ← runHist_eq, ← runHist_eq, hv, hI,
    history_causal _ π X P S ω ω' hv hI hD t h]

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace RI] [MeasurableSpace RD] in
/-- **S2.1, third item: the dealer.** The price is `P_t(H_{t-1}, Y_t)` with `Y_t = X_t + z_t + f_t` (plus the probe, if
any). -/
theorem supp_S2_1_item3 {K : ℕ} (w r : Fin K → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI)
    (P : DealerRule E RD) (S : SignalRule E) (ω : Ω) (A : Paths) (hA : GroupMarket w r π X P S ω A) (t : ℕ) :
    A.price t = P t (histOf π ω A t) (A.trade t + π.noise ω t + π.probe ω t + A.flow t) (π.seedD ω) := by
  rw [hA.1.dealer t, hA.1.order t]

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace RI] [MeasurableSpace RD] in
/-- **S2.1, fourth item: the feedback groups.** There is exactly one family of memory states with `ỹ_{i,0} = 0` and
`ỹ_{i,t+1} = r_i ỹ_{i,t} + s_t` along `s_t = S_t(p_0,…,p_t; F_0,…,F_t; e_0,…,e_t)`, and the flow is
`∑_i w_i ỹ_{i,t}`. -/
theorem supp_S2_1_item4 {K : ℕ} (w r : Fin K → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI)
    (P : DealerRule E RD) (S : SignalRule E) (ω : Ω) (A : Paths) (hA : GroupMarket w r π X P S ω A) :
    (∀ t, A.signal t = S t (fun j => A.price j) (fun j => π.fund ω j) (fun j => π.exo ω j)) ∧
    ∃! y : Fin K → ℕ → ℝ, GroupEqs w r A.signal A.flow y := by
  obtain ⟨y, hy⟩ := hA.2
  exact ⟨hA.1.signal, y, hy, fun y' hy' => funext fun i => funext fun t => by rw [hy.state, hy'.state]⟩

/-! ## Theorem S2.1, the four numbered parts -/

/-- **S2.1(i).** For memory states driven by any signal sequence, `f_t = ∑_{m<t} k_m s_{t-1-m}` with
`k_m = ∑_i w_i r_i^m = ∫ r^m dM(r)`. -/
theorem supp_S2_1_i {K : ℕ} (w r : Fin K → ℝ) (s f : ℕ → ℝ) (y : Fin K → ℕ → ℝ) (h : GroupEqs w r s f y) :
    (∀ t, f t = ∑ m ∈ range t, eqKernel w r m * s (t - 1 - m)) ∧ (∀ m, eqKernel w r m = ∑ i, w i * r i ^ m) ∧
      ∀ m, eqKernel w r m = ∫ᵛ ρ, ρ ^ m ∂•(mergedMeasure w r) :=
  ⟨(exists_groupEqs_iff w r s f).1 ⟨y, h⟩, fun _ => rfl, eqKernel_eq_integral w r⟩

omit [MeasurableSpace E] in
/-- **S2.1(ii).** In order: the equivalence on dates `t ≤ T`; the equivalence on an unbounded horizon with the merged
measures; for a fixed signal rule, the `if` direction along every path of prices, fundamentals and exogenous variables;
the `only if` direction for a rule that can produce an impulse; its failure for `S ≡ 0`, under which every
configuration has zero flow. -/
theorem supp_S2_1_ii :
    (∀ {K K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ),
      (∀ T, (∀ s : ℕ → ℝ, ∀ t ≤ T, eqAggFlow w r s t = eqAggFlow w' r' s t) ↔
        ∀ m < T, eqKernel w r m = eqKernel w' r' m) ∧
      ((∀ s : ℕ → ℝ, ∀ t, eqAggFlow w r s t = eqAggFlow w' r' s t) ↔ mergedMeasure w r = mergedMeasure w' r') ∧
      ∀ (T : ℕ) (S : SignalRule E),
        ((∀ m < T, eqKernel w r m = eqKernel w' r' m) → ∀ (p F : ℕ → ℝ) (e : ℕ → E), ∀ t ≤ T,
          eqAggFlow w r (signalAlong S p F e) t = eqAggFlow w' r' (signalAlong S p F e) t) ∧
        (CanImpulse S T → (∀ (p F : ℕ → ℝ) (e : ℕ → E), ∀ t ≤ T,
          eqAggFlow w r (signalAlong S p F e) t = eqAggFlow w' r' (signalAlong S p F e) t) →
          ∀ m < T, eqKernel w r m = eqKernel w' r' m)) ∧
    (∀ {K : ℕ} (w r : Fin K → ℝ) (p F : ℕ → ℝ) (e : ℕ → E) (t : ℕ),
      eqAggFlow w r (signalAlong (fun _ _ _ _ => 0) p F e) t = 0) ∧
    eqKernel ![1] ![1 / 2] 0 ≠ eqKernel ![2] ![1 / 2] 0 :=
  ⟨fun w r w' r' => ⟨flow_iff_kernel w r w' r', flow_iff_measure w r w' r', fun T S =>
    ⟨fun h => fixed_rule_if w r w' r' T h S, fun hS h => onlyIf_of_impulse w r w' r' T S hS h⟩⟩,
    fun w r => zero_rule_flow w r, (zero_rule_fails (E := E)).2⟩

/-- **S2.1(iii).** Equal kernels below `T` give the same paths, profits, inventories, games and laws through `T`. -/
theorem supp_S2_1_iii (π : Primitives Ω E RI RD) (S : SignalRule E) (T : ℕ) {K K' : ℕ} (w r : Fin K → ℝ)
    (w' r' : Fin K' → ℝ) (hk : ∀ m < T, eqKernel w r m = eqKernel w' r' m) :
    Invariance π S T (fun X P ω A => GroupMarket w r π X P S ω A) (fun X P ω A => GroupMarket w' r' π X P S ω A)
      (groupGame w r π S) (groupGame w' r' π S) := group_invariance π S T w r w' r' hk

/-- **S2.1(iv).** A Gauss pair and a Radau pair, with rates in `(0,1)`, agree on `k_0, k_1, k_2` and so coincide through
`T = 3`; their kernels differ at lag `3`, and their largest groups carry weights `1/2` and `3/4`. -/
theorem supp_S2_1_iv (π : Primitives Ω E RI RD) (S : SignalRule E) :
    ∃ r r' : Fin 2 → ℝ, (∀ i, r i ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ i, r' i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ m < 3, eqKernel ![1 / 2, 1 / 2] r m = eqKernel ![1 / 4, 3 / 4] r' m) ∧
      Invariance π S 3 (fun X P ω A => GroupMarket ![1 / 2, 1 / 2] r π X P S ω A)
        (fun X P ω A => GroupMarket ![1 / 4, 3 / 4] r' π X P S ω A)
        (groupGame ![1 / 2, 1 / 2] r π S) (groupGame ![1 / 4, 3 / 4] r' π S) ∧
      eqKernel ![1 / 2, 1 / 2] r 3 ≠ eqKernel ![1 / 4, 3 / 4] r' 3 ∧
      largestWeight ![(1 : ℝ) / 2, 1 / 2] = 1 / 2 ∧ largestWeight ![(1 : ℝ) / 4, 3 / 4] = 3 / 4 := by
  obtain ⟨σ, hσ, h1, h2⟩ := gauss_radau_rates
  obtain ⟨hk, h3, h4, h5⟩ := gauss_radau_pair (1 / 2) (1 / 4) σ hσ (by norm_num)
  exact ⟨_, _, h1, h2, hk, group_invariance π S 3 _ _ _ _ hk, h3, h4, h5⟩

/-- **Theorem S2.1**, all eight items: the conjunction of the statements `supp_S2_1_item1` to `supp_S2_1_item4` and
`supp_S2_1_i` to `supp_S2_1_iv`. -/
theorem supp_S2_1 (π : Primitives Ω E RI RD) (S : SignalRule E) :
    type_of% (@supp_S2_1_item1 Ω E RI RD) ∧ type_of% (@supp_S2_1_item2 Ω E RI RD) ∧
    type_of% (@supp_S2_1_item3 Ω E RI RD) ∧ type_of% (@supp_S2_1_item4 Ω E RI RD) ∧
    type_of% @supp_S2_1_i ∧ type_of% (@supp_S2_1_ii E) ∧
    type_of% (supp_S2_1_iii π S) ∧ type_of% (supp_S2_1_iv π S) :=
  ⟨@supp_S2_1_item1 Ω E RI RD, @supp_S2_1_item2 Ω E RI RD, @supp_S2_1_item3 Ω E RI RD, @supp_S2_1_item4 Ω E RI RD,
    @supp_S2_1_i, @supp_S2_1_ii E, supp_S2_1_iii π S, supp_S2_1_iv π S⟩

/-! ## Proposition S2.2 -/

/-- **S2.2(i).** Two finite populations of causal linear traders have the same aggregate flow on dates `t ≤ T` for every
signal sequence if and only if their summed kernels agree at lags `m < T`. -/
theorem supp_S2_2_i {J J' : ℕ} (k : Fin J → ℕ → ℝ) (k' : Fin J' → ℕ → ℝ) (T : ℕ) :
    (∀ s f f' g g', LinearEqs k s f g → LinearEqs k' s f' g' → ∀ t ≤ T, f t = f' t) ↔
      ∀ m < T, ∑ j, k j m = ∑ j, k' j m := by
  refine Iff.trans ⟨fun h s t ht => ?_, fun h s f f' g g' hf hf' t ht => ?_⟩ (p1_anylinear_iff k k' T)
  · exact h s (linPopFlow k s) (linPopFlow k' s) (fun j t => ∑ m ∈ range t, k j m * s (t - 1 - m))
      (fun j t => ∑ m ∈ range t, k' j m * s (t - 1 - m)) ⟨fun _ _ => rfl, fun _ => rfl⟩ ⟨fun _ _ => rfl, fun _ => rfl⟩
      t ht
  · rw [(exists_linearEqs_iff k s f).1 ⟨g, hf⟩ t, (exists_linearEqs_iff k' s f').1 ⟨g', hf'⟩ t,
      ← p1_anylinear_flow_kernel, ← p1_anylinear_flow_kernel]
    exact h s t ht

/-- **S2.2(ii).** Summed kernels that agree at lags `m < T` give the same paths, games and laws through `T`. -/
theorem supp_S2_2_ii (π : Primitives Ω E RI RD) (S : SignalRule E) (T : ℕ) {J J' : ℕ} (k : Fin J → ℕ → ℝ)
    (k' : Fin J' → ℕ → ℝ) (hk : ∀ m < T, ∑ j, k j m = ∑ j, k' j m) :
    Invariance π S T (fun X P ω A => LinearMarket k π X P S ω A) (fun X P ω A => LinearMarket k' π X P S ω A)
      (linearGame k π S) (linearGame k' π S) := linear_invariance π S T k k' hk

/-- **S2.2(iii).** Given a kernel `k` and measurable rules:
1. every choice of `J` individual kernels extends to a decomposition of `k` into `J + 1` individual kernels;
2. any two decompositions of `k`, of any sizes, coincide at every horizon;
3. all observables are one measurable function of the summed kernel and the primitives;
4. if the decomposition is random and independent of the primitives, the conditional law of all observables given the
   decomposition is a Markov kernel evaluated at its sum, the same for every size `J` and every law of the
   decomposition. -/
theorem supp_S2_2_iii (π : Primitives Ω E RI RD) (S : SignalRule E) :
    (∀ (k : ℕ → ℝ) {J : ℕ} (c : Fin J → ℕ → ℝ),
      ∃ d : Fin (J + 1) → ℕ → ℝ, (∀ j : Fin J, d j.castSucc = c j) ∧ ∀ m, ∑ j, d j m = k m) ∧
    (∀ (k : ℕ → ℝ) {J J' : ℕ} (d : Fin J → ℕ → ℝ) (d' : Fin J' → ℕ → ℝ), (∀ m, ∑ j, d j m = k m) →
      (∀ m, ∑ j, d' j m = k m) → InvarianceAll π S (fun X P ω A => LinearMarket d π X P S ω A)
        (fun X P ω A => LinearMarket d' π X P S ω A) (linearGame d π S) (linearGame d' π S)) ∧
    ∀ (X : InsiderRule E RI) (P : DealerRule E RD), MeasRules X P S →
      (∃ Φ : (ℕ → ℝ) × PrimValues E RI RD → ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ, Measurable Φ ∧
        ∀ {J : ℕ} (d : Fin J → ℕ → ℝ) (ω : Ω) (A : Paths), LinearMarket d π X P S ω A →
          obsAll (π.value ω) A = Φ (fun m => ∑ j, d j m, π.all ω)) ∧
      ∀ (μ : Measure Ω) [IsProbabilityMeasure μ], π.Meas →
        ∃ Λ : Kernel (ℕ → ℝ) (ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ), IsMarkovKernel Λ ∧
          ∀ {J : ℕ} (D : Ω → Fin J → ℕ → ℝ), Measurable D → IndepFun D π.all μ → ∀ A : Ω → Paths,
            (∀ ω, LinearMarket (D ω) π X P S ω (A ω)) → μ.map (fun ω => (D ω, obsAll (π.value ω) (A ω))) =
              (μ.map D) ⊗ₘ Λ.comap (fun d m => ∑ j, d j m) measurable_linPopKernel := by
  refine ⟨fun k _ c => decomposition_exists k c, fun k _ _ d d' hd hd' =>
    linear_invariance_all π S d d' fun m => (hd m).trans (hd' m).symm, fun X P hR =>
    ⟨⟨outcomeMap X P S, outcomeMap_measurable hR, fun d ω A hA => outcome_factor d π X P S ω A hA⟩,
      fun μ _ hπ => ⟨outcomeLaw hR (μ.map π.all), ?_, fun D hD hind A hA =>
        decomposition_uninformative hR hπ μ hD hind hA⟩⟩⟩
  exact Kernel.IsMarkovKernel.map _ (outcomeMap_measurable hR)

/-- **Proposition S2.2**: the conjunction of the statements `supp_S2_2_i`, `supp_S2_2_ii` and `supp_S2_2_iii`. -/
theorem supp_S2_2 (π : Primitives Ω E RI RD) (S : SignalRule E) :
    type_of% @supp_S2_2_i ∧ type_of% (supp_S2_2_ii π S) ∧ type_of% (supp_S2_2_iii π S) :=
  ⟨@supp_S2_2_i, supp_S2_2_ii π S, supp_S2_2_iii π S⟩

/-! ## Theorem S2.3 -/

/-- **S2.3(i).** Let `κ ≠ 0` and all `η ∈ (0,1]`.
1. Two economies have identical price responses to every probe sequence if and only if the merged weights
   `∑_{i : η_i = e} q_i e` agree at every `e ∈ (0,1]`, that is, if and only if the merged measures coincide.
2. With `a' = a + κ M({0})` and `N` the number of rates in `(0,1)` with nonzero merged mass, the minimal dimension of a
   linear system that returns the price response is `1 + N` if `a' ≠ 0` and `N` if `a' = 0`.
3. A group with `η = 1` and activity `q₀` gives the same responses as the anchor `a + κ q₀` without it. -/
theorem supp_S2_3_i (a κ : ℝ) (hκ : κ ≠ 0) {K K' : ℕ} (q η : Fin K → ℝ) (q' η' : Fin K' → ℝ)
    (hη : ∀ i, η i ∈ Set.Ioc (0 : ℝ) 1) (hη' : ∀ i, η' i ∈ Set.Ioc (0 : ℝ) 1) :
    ((∀ v x x', IsResponse a κ q η v x → IsResponse a κ q' η' v x' → x = x') ↔
      ∀ e ∈ Set.Ioc (0 : ℝ) 1, ∑ i ∈ univ.filter (fun i => η i = e), q i * e =
        ∑ j ∈ univ.filter (fun j => η' j = e), q' j * e) ∧
    ((∀ v x x', IsResponse a κ q η v x → IsResponse a κ q' η' v x' → x = x') ↔
      econMeasure q η = econMeasure q' η') ∧
    (a + κ * econMeasure q η {0} ≠ 0 → IsLeast (realizationDims a κ q η) (1 + (innerSupport q η).ncard)) ∧
    (a + κ * econMeasure q η {0} = 0 → IsLeast (realizationDims a κ q η) (innerSupport q η).ncard) ∧
    ∀ q₀ v x, IsResponse a κ (Fin.cons q₀ q : Fin (K + 1) → ℝ) (Fin.cons 1 η : Fin (K + 1) → ℝ) v x ↔
      IsResponse (a + κ * q₀) κ q η v x :=
  ⟨(responses_iff_measure a κ hκ q η q' η').trans (eq_merged_iff q η q' η' hη hη').symm,
    responses_iff_measure a κ hκ q η q' η', (minimal_dimension a κ hκ q η hη).1, (minimal_dimension a κ hκ q η hη).2,
    fun q₀ v x => anchor_merge a κ q₀ q η v x⟩

/-- **S2.3(ii)**, for two groups that split the activity equally, `q/2` each, as in the printed proof. The constant `C`
is fixed by the bounds of the family before everything else. With an unequal split the statement is false:
`unequal_split_fails`. -/
theorem supp_S2_3_ii (κmax Q ε μ : ℝ) (hκmax : 0 < κmax) (hQ : 0 ≤ Q) (hε : 0 < ε) (hμ : 0 < μ) :
    ∃ C > 0, ∀ a κ q ηbar δ : ℝ, 0 < κ → κ ≤ κmax → |q| ≤ Q → 0 < δ → ε ≤ ηbar - δ → ηbar + δ ≤ 1 - ε →
      SchurMargin a κ ![q] ![ηbar] μ → SchurMargin a κ ![q / 2, q / 2] ![ηbar - δ, ηbar + δ] μ →
      ∀ (T : ℕ) (v x₀ x₁ : ℕ → ℝ) (P : ℝ), (1 / (T : ℝ)) * ∑ t ∈ range T, v t ^ 2 ≤ P →
      IsResponse a κ ![q] ![ηbar] v x₀ → IsResponse a κ ![q / 2, q / 2] ![ηbar - δ, ηbar + δ] v x₁ →
      ∀ σ2 : ℝ≥0, σ2 ≠ 0 → ∀ φ : (Fin T → ℝ) → ℝ, Measurable φ → (∀ o, φ o ∈ Set.Icc (0 : ℝ) 1) →
      ∀ α ∈ Set.Ioo (0 : ℝ) (1 / 4), ∫ o, φ o ∂(noisyRecord T x₀ σ2) ≤ α →
      ∫ o, (1 - φ o) ∂(noisyRecord T x₁ σ2) ≤ α →
      4 * (σ2 : ℝ) * (1 - 2 * α) ^ 2 / (C ^ 2 * P * δ ^ 4) ≤ T :=
  separation_average_power κmax Q ε μ hκmax hQ hε hμ

/-- **Theorem S2.3**: the conjunction of the statements `supp_S2_3_i` and `supp_S2_3_ii`. Part (ii) is for the equal
split of the activity. -/
theorem supp_S2_3 : type_of% @supp_S2_3_i ∧ type_of% supp_S2_3_ii := ⟨@supp_S2_3_i, supp_S2_3_ii⟩

/-! ## The hypotheses can be met -/

/-- A market with a signal that uses the fundamental. The insider trades `β (v - p_{t-1})` (`β v` at date `0`), the
dealer sets `p_t = p_{t-1} + λ Y_t`, and the public signal is the pricing error `p_t - F_t`. -/
noncomputable def kyleInsider (β : ℝ) : InsiderRule E RI :=
  fun t v h _ => β * (v - if ht : 0 < t then (h ⟨t - 1, by omega⟩).1 else 0)

/-- The dealer of `kyleInsider`. -/
noncomputable def kyleDealer (lam : ℝ) : DealerRule E RD :=
  fun t h Y _ => (if ht : 0 < t then (h ⟨t - 1, by omega⟩).1 else 0) + lam * Y

/-- The pricing error as public signal. -/
def errorSignal : SignalRule E := fun t p F _ => p (Fin.last t) - F (Fin.last t)

/-- These rules are measurable, so the claims about laws apply to them for every random fundamental. -/
theorem example_rules_measurable (β lam : ℝ) :
    MeasRules (kyleInsider β : InsiderRule E RI) (kyleDealer lam : DealerRule E RD) errorSignal where
  insider t := by
    unfold kyleInsider
    by_cases ht : 0 < t
    · simp only [ht, dite_true]
      exact measurable_const.mul (measurable_fst.sub ((measurable_pi_apply _).comp measurable_snd.fst).fst)
    · simp only [ht, dite_false]
      exact measurable_const.mul (measurable_fst.sub measurable_const)
  dealer t := by
    unfold kyleDealer
    by_cases ht : 0 < t
    · simp only [ht, dite_true]
      exact (((measurable_pi_apply _).comp measurable_fst).fst).add (measurable_const.mul measurable_snd.fst)
    · simp only [ht, dite_false]
      exact measurable_const.add (measurable_const.mul measurable_snd.fst)
  signal t := ((measurable_pi_apply _).comp measurable_fst).sub ((measurable_pi_apply _).comp measurable_snd.fst)

end Paper1Revision91
