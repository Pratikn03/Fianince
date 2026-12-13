import CurrentProofs.Paper1CoreExtensions
import CurrentProofs.Paper1EquilibriumAndMinimalityClosure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Paper 1, Revision 91a: the market of Theorem 4.1 with general public signals

Main Theorem 4.1 (`n:suff`), Supplement Theorem S2.1 (`thm:eqinv`) and Proposition S2.2 (`prop:anylinear`) allow the
public signal `s_t = S_t(p_0,…,p_t; F_0,…,F_t)` to depend on the fundamental and on exogenous public variables. The
earlier Lean files let the signal depend on the price path only. Here one space `Ω` carries every primitive: the value,
the fundamental path, exogenous public variables with values in any type `E`, noise trades, probes, and a private
random seed for each strategic player.

* `MarketEqs`, `GroupEqs`, `LinearEqs`: the printed equations, as conditions on paths. Rules are typed by the history
  they may read, so they are causal by construction and no causality hypothesis is needed.
* `runPaths`: the path built date by date from the kernel. `groupMarket_iff`, `linearMarket_iff`: for every realization
  the printed equations have exactly one solution, and it is `runPaths` at the kernel of the population.
* `coupling`: if two kernels agree at lags `m < T`, all paths agree at dates `t ≤ T`, with profit and inventory.
* `measurable_obs`: for measurable rules every observable is jointly measurable in the kernel and the primitives.
-/

open MeasureTheory Finset

namespace Paper1Revision91

open CurrentMM

/-! ## Primitives, histories and rules -/

/-- The primitives on one space `Ω`: value `v`, public fundamental path `F`, exogenous public variables with values in
`E`, noise trades `z`, probe trades, and private seeds that randomize the insider's and the dealer's rules. The printed
market has no probe; that is the case `probe = 0`. -/
structure Primitives (Ω E RI RD : Type*) where
  value : Ω → ℝ
  fund : Ω → ℕ → ℝ
  exo : Ω → ℕ → E
  noise : Ω → ℕ → ℝ
  probe : Ω → ℕ → ℝ
  seedI : Ω → RI
  seedD : Ω → RD

/-- The public record of one date: price, total order flow, public signal, fundamental, exogenous variable. -/
abbrev PubRecord (E : Type*) := ℝ × ℝ × ℝ × ℝ × E

/-- The public history `H_{t-1}`: the records of the dates before `t`. -/
abbrev Hist (E : Type*) (t : ℕ) := Fin t → PubRecord E

/-- An insider rule: `X_t(v, H_{t-1})`, possibly randomized. -/
abbrev InsiderRule (E RI : Type*) := (t : ℕ) → ℝ → Hist E t → RI → ℝ

/-- A dealer rule: `P_t(H_{t-1}, Y_t)`, possibly randomized. -/
abbrev DealerRule (E RD : Type*) := (t : ℕ) → Hist E t → ℝ → RD → ℝ

/-- A public signal rule: `S_t(p_0,…,p_t; F_0,…,F_t; e_0,…,e_t)`. -/
abbrev SignalRule (E : Type*) := (t : ℕ) → (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) → (Fin (t + 1) → E) → ℝ

/-- The paths of one market: price, total order flow, insider trades, public signal, aggregate feedback flow. -/
@[ext] structure Paths where
  price : ℕ → ℝ
  order : ℕ → ℝ
  trade : ℕ → ℝ
  signal : ℕ → ℝ
  flow : ℕ → ℝ

/-- Realized insider profit through date `t`: `∑_{j ≤ t} (v - p_j) X_j`. -/
def Paths.profit (A : Paths) (v : ℝ) (t : ℕ) : ℝ := ∑ j ∈ range (t + 1), (v - A.price j) * A.trade j

/-- Dealer inventory after date `t`: `-∑_{j ≤ t} Y_j`. -/
def Paths.inventory (A : Paths) (t : ℕ) : ℝ := -∑ j ∈ range (t + 1), A.order j

variable {Ω E RI RD : Type*}

/-- The public history before date `t` along the paths `A`. -/
def histOf (π : Primitives Ω E RI RD) (ω : Ω) (A : Paths) (t : ℕ) : Hist E t :=
  fun j => (A.price j, A.order j, A.signal j, π.fund ω j, π.exo ω j)

/-- The printed equations of the market, except the law of the aggregate feedback flow. -/
structure MarketEqs (π : Primitives Ω E RI RD) (X : InsiderRule E RI) (P : DealerRule E RD) (S : SignalRule E)
    (ω : Ω) (A : Paths) : Prop where
  insider : ∀ t, A.trade t = X t (π.value ω) (histOf π ω A t) (π.seedI ω)
  order : ∀ t, A.order t = A.trade t + π.noise ω t + π.probe ω t + A.flow t
  dealer : ∀ t, A.price t = P t (histOf π ω A t) (A.order t) (π.seedD ω)
  signal : ∀ t, A.signal t = S t (fun j => A.price j) (fun j => π.fund ω j) (fun j => π.exo ω j)

/-- Feedback groups: `ỹ_{i,0} = 0`, `ỹ_{i,t+1} = r_i ỹ_{i,t} + s_t`, `f_t = ∑_i w_i ỹ_{i,t}`. -/
structure GroupEqs {K : ℕ} (w r : Fin K → ℝ) (s f : ℕ → ℝ) (y : Fin K → ℕ → ℝ) : Prop where
  start : ∀ i, y i 0 = 0
  step : ∀ i t, y i (t + 1) = r i * y i t + s t
  flow : ∀ t, f t = ∑ i, w i * y i t

/-- Linear traders with arbitrary individual kernels: `f_{j,t} = ∑_{m<t} k^{(j)}_m s_{t-1-m}`, `f_t = ∑_j f_{j,t}`. -/
structure LinearEqs {J : ℕ} (k : Fin J → ℕ → ℝ) (s f : ℕ → ℝ) (g : Fin J → ℕ → ℝ) : Prop where
  each : ∀ j t, g j t = ∑ m ∈ range t, k j m * s (t - 1 - m)
  flow : ∀ t, f t = ∑ j, g j t

/-- The market with feedback groups of merged weights `w` and memory rates `r`. -/
def GroupMarket {K : ℕ} (w r : Fin K → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI) (P : DealerRule E RD)
    (S : SignalRule E) (ω : Ω) (A : Paths) : Prop :=
  MarketEqs π X P S ω A ∧ ∃ y, GroupEqs w r A.signal A.flow y

/-- The market with any finite population of linear traders. -/
def LinearMarket {J : ℕ} (k : Fin J → ℕ → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI) (P : DealerRule E RD)
    (S : SignalRule E) (ω : Ω) (A : Paths) : Prop :=
  MarketEqs π X P S ω A ∧ ∃ g, LinearEqs k A.signal A.flow g

/-- The market whose aggregate flow is the convolution of the kernel `k` with past signals. -/
def KernelMarket (k : ℕ → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI) (P : DealerRule E RD)
    (S : SignalRule E) (ω : Ω) (A : Paths) : Prop :=
  MarketEqs π X P S ω A ∧ ∀ t, A.flow t = ∑ m ∈ range t, k m * A.signal (t - 1 - m)

/-! ## Flows are convolutions with the kernel -/

theorem GroupEqs.state {K : ℕ} {w r : Fin K → ℝ} {s f : ℕ → ℝ} {y : Fin K → ℕ → ℝ} (h : GroupEqs w r s f y)
    (i : Fin K) (t : ℕ) : y i t = eqMem (r i) s t := by
  induction t with
  | zero => exact h.start i
  | succ t ih => rw [h.step, ih]; rfl

theorem GroupEqs.eq_aggFlow {K : ℕ} {w r : Fin K → ℝ} {s f : ℕ → ℝ} {y : Fin K → ℕ → ℝ} (h : GroupEqs w r s f y)
    (t : ℕ) : f t = eqAggFlow w r s t := by
  rw [h.flow]; exact sum_congr rfl fun i _ => by rw [h.state]

/-- The memory recursion gives the flow `f_t = ∑_{m<t} k_m s_{t-1-m}`, and any such flow comes from memory states. -/
theorem exists_groupEqs_iff {K : ℕ} (w r : Fin K → ℝ) (s f : ℕ → ℝ) :
    (∃ y, GroupEqs w r s f y) ↔ ∀ t, f t = ∑ m ∈ range t, eqKernel w r m * s (t - 1 - m) := by
  constructor
  · rintro ⟨y, h⟩ t
    rw [h.eq_aggFlow, p1_eqAggFlow_kernel]
  · intro h
    refine ⟨fun i => eqMem (r i) s, fun _ => rfl, fun _ _ => rfl, fun t => ?_⟩
    rw [h t, ← p1_eqAggFlow_kernel]; rfl

theorem exists_linearEqs_iff {J : ℕ} (k : Fin J → ℕ → ℝ) (s f : ℕ → ℝ) :
    (∃ g, LinearEqs k s f g) ↔ ∀ t, f t = ∑ m ∈ range t, linPopKernel k m * s (t - 1 - m) := by
  constructor
  · rintro ⟨g, h⟩ t
    rw [h.flow, ← p1_anylinear_flow_kernel]
    exact sum_congr rfl fun j _ => h.each j t
  · intro h
    refine ⟨fun j t => ∑ m ∈ range t, k j m * s (t - 1 - m), fun _ _ => rfl, fun t => ?_⟩
    rw [h t, ← p1_anylinear_flow_kernel]; rfl

theorem groupMarket_iff_kernelMarket {K : ℕ} (w r : Fin K → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI)
    (P : DealerRule E RD) (S : SignalRule E) (ω : Ω) (A : Paths) :
    GroupMarket w r π X P S ω A ↔ KernelMarket (eqKernel w r) π X P S ω A :=
  and_congr_right fun _ => exists_groupEqs_iff w r _ _

theorem linearMarket_iff_kernelMarket {J : ℕ} (k : Fin J → ℕ → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI)
    (P : DealerRule E RD) (S : SignalRule E) (ω : Ω) (A : Paths) :
    LinearMarket k π X P S ω A ↔ KernelMarket (linPopKernel k) π X P S ω A :=
  and_congr_right fun _ => exists_linearEqs_iff k _ _

/-! ## The coupling -/

/-- All observables of the theorem agree at every date `t ≤ T`: price, total order flow, insider trades, public
signal, aggregate flow, realized insider profit and dealer inventory. -/
def AgreeUpTo (T : ℕ) (v : ℝ) (A B : Paths) : Prop :=
  ∀ t ≤ T, A.price t = B.price t ∧ A.order t = B.order t ∧ A.trade t = B.trade t ∧ A.signal t = B.signal t ∧
    A.flow t = B.flow t ∧ A.profit v t = B.profit v t ∧ A.inventory t = B.inventory t

/-- **Coupling by induction on dates.** For one realization of the primitives and one strategy profile, kernels that
agree at lags `m < T` give the same paths, profit and inventory at every date `t ≤ T`. -/
theorem coupling (T : ℕ) {k k' : ℕ → ℝ} (hk : ∀ m < T, k m = k' m) (π : Primitives Ω E RI RD) (X : InsiderRule E RI)
    (P : DealerRule E RD) (S : SignalRule E) (ω : Ω) {A B : Paths} (hA : KernelMarket k π X P S ω A)
    (hB : KernelMarket k' π X P S ω B) : AgreeUpTo T (π.value ω) A B := by
  have key : ∀ t ≤ T, A.price t = B.price t ∧ A.order t = B.order t ∧ A.trade t = B.trade t ∧
      A.signal t = B.signal t ∧ A.flow t = B.flow t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      have hist : histOf π ω A t = histOf π ω B t := by
        funext j
        have h := ih j j.2 (j.2.le.trans ht)
        simp only [histOf, h.1, h.2.1, h.2.2.2.1]
      have hf : A.flow t = B.flow t := by
        rw [hA.2, hB.2]
        refine sum_congr rfl fun m hm => ?_
        rw [mem_range] at hm
        rw [hk m (hm.trans_le ht), (ih (t - 1 - m) (by omega) (by omega)).2.2.2.1]
      have hx : A.trade t = B.trade t := by rw [hA.1.insider, hB.1.insider, hist]
      have ho : A.order t = B.order t := by rw [hA.1.order, hB.1.order, hx, hf]
      have hp : A.price t = B.price t := by rw [hA.1.dealer, hB.1.dealer, hist, ho]
      refine ⟨hp, ho, hx, ?_, hf⟩
      rw [hA.1.signal, hB.1.signal]
      congr 1
      funext j
      rcases Nat.lt_or_ge j.1 t with h | h
      · exact (ih j h (h.le.trans ht)).1
      · rw [show j.1 = t by omega]; exact hp
  intro t ht
  obtain ⟨h1, h2, h3, h4, h5⟩ := key t ht
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
  · refine sum_congr rfl fun j hj => ?_
    have := key j (by rw [mem_range] at hj; omega)
    rw [this.1, this.2.2.1]
  · unfold Paths.inventory
    rw [sum_congr rfl fun j hj => (key j (by rw [mem_range] at hj; omega)).2.1]

/-! ## The path built date by date -/

/-- One date of the market: from the public history before `t` to the tuple (price, order flow, trade, signal, flow). -/
noncomputable def stepAt (k : ℕ → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI) (P : DealerRule E RD)
    (S : SignalRule E) (ω : Ω) (t : ℕ) (h : Hist E t) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let f := ∑ m : Fin t, k m * (h (Fin.rev m)).2.2.1
  let x := X t (π.value ω) h (π.seedI ω)
  let Y := x + π.noise ω t + π.probe ω t + f
  let p := P t h Y (π.seedD ω)
  let s := S t (Fin.snoc (α := fun _ => ℝ) (fun j => (h j).1) p) (fun j => π.fund ω j) (fun j => π.exo ω j)
  (p, Y, x, s, f)

/-- The public history before date `t`, built from the empty history. -/
noncomputable def runHist (k : ℕ → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI) (P : DealerRule E RD)
    (S : SignalRule E) (ω : Ω) : (t : ℕ) → Hist E t
  | 0 => fun j => j.elim0
  | t + 1 =>
    let h := runHist k π X P S ω t
    let c := stepAt k π X P S ω t h
    Fin.snoc (α := fun _ => PubRecord E) h (c.1, c.2.1, c.2.2.2.1, π.fund ω t, π.exo ω t)

/-- The paths built date by date. -/
noncomputable def runPaths (k : ℕ → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI) (P : DealerRule E RD)
    (S : SignalRule E) (ω : Ω) : Paths where
  price t := (stepAt k π X P S ω t (runHist k π X P S ω t)).1
  order t := (stepAt k π X P S ω t (runHist k π X P S ω t)).2.1
  trade t := (stepAt k π X P S ω t (runHist k π X P S ω t)).2.2.1
  signal t := (stepAt k π X P S ω t (runHist k π X P S ω t)).2.2.2.1
  flow t := (stepAt k π X P S ω t (runHist k π X P S ω t)).2.2.2.2

theorem runHist_eq (k : ℕ → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI) (P : DealerRule E RD)
    (S : SignalRule E) (ω : Ω) (t : ℕ) : runHist k π X P S ω t = histOf π ω (runPaths k π X P S ω) t := by
  induction t with
  | zero => funext j; exact j.elim0
  | succ t ih =>
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [runHist, Fin.snoc_last]; rfl
    · simp only [runHist, Fin.snoc_castSucc]; rw [ih]; rfl

theorem sum_rev_eq (k s : ℕ → ℝ) (t : ℕ) :
    ∑ m : Fin t, k m * s (Fin.rev m) = ∑ m ∈ range t, k m * s (t - 1 - m) := by
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ => ?_
  rw [Fin.val_rev, show t - (m.1 + 1) = t - 1 - m.1 by omega]

/-- The constructed paths satisfy the printed equations: the market exists for all rules and all realizations. -/
theorem runPaths_market (k : ℕ → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI) (P : DealerRule E RD)
    (S : SignalRule E) (ω : Ω) : KernelMarket k π X P S ω (runPaths k π X P S ω) := by
  refine ⟨⟨fun t => ?_, fun t => rfl, fun t => ?_, fun t => ?_⟩, fun t => ?_⟩
  · rw [← runHist_eq]; rfl
  · rw [← runHist_eq]; rfl
  · show S t (Fin.snoc (α := fun _ => ℝ) (fun j => (runHist k π X P S ω t j).1) ((runPaths k π X P S ω).price t)) _ _
      = _
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]; rfl
    · rw [Fin.snoc_castSucc, runHist_eq]; rfl
  · rw [← sum_rev_eq]
    show ∑ m : Fin t, k m * (runHist k π X P S ω t (Fin.rev m)).2.2.1 = _
    rw [runHist_eq]; rfl

/-- **Existence and uniqueness.** For every realization the kernel market has exactly one solution. -/
theorem kernelMarket_iff (k : ℕ → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI) (P : DealerRule E RD)
    (S : SignalRule E) (ω : Ω) (A : Paths) : KernelMarket k π X P S ω A ↔ A = runPaths k π X P S ω := by
  constructor
  · intro h
    have e : ∀ t, AgreeUpTo t (π.value ω) A (runPaths k π X P S ω) := fun t =>
      coupling t (fun _ _ => rfl) π X P S ω h (runPaths_market k π X P S ω)
    ext t
    · exact (e t t le_rfl).1
    · exact (e t t le_rfl).2.1
    · exact (e t t le_rfl).2.2.1
    · exact (e t t le_rfl).2.2.2.1
    · exact (e t t le_rfl).2.2.2.2.1
  · rintro rfl
    exact runPaths_market k π X P S ω

/-- The market with feedback groups has exactly one solution, a function of the kernel. -/
theorem groupMarket_iff {K : ℕ} (w r : Fin K → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI)
    (P : DealerRule E RD) (S : SignalRule E) (ω : Ω) (A : Paths) :
    GroupMarket w r π X P S ω A ↔ A = runPaths (eqKernel w r) π X P S ω := by
  rw [groupMarket_iff_kernelMarket, kernelMarket_iff]

/-- The market with linear traders has exactly one solution, a function of the summed kernel. -/
theorem linearMarket_iff {J : ℕ} (k : Fin J → ℕ → ℝ) (π : Primitives Ω E RI RD) (X : InsiderRule E RI)
    (P : DealerRule E RD) (S : SignalRule E) (ω : Ω) (A : Paths) :
    LinearMarket k π X P S ω A ↔ A = runPaths (linPopKernel k) π X P S ω := by
  rw [linearMarket_iff_kernelMarket, kernelMarket_iff]

theorem runPaths_agree (T : ℕ) {k k' : ℕ → ℝ} (hk : ∀ m < T, k m = k' m) (π : Primitives Ω E RI RD)
    (X : InsiderRule E RI) (P : DealerRule E RD) (S : SignalRule E) (ω : Ω) :
    AgreeUpTo T (π.value ω) (runPaths k π X P S ω) (runPaths k' π X P S ω) :=
  coupling T hk π X P S ω (runPaths_market k π X P S ω) (runPaths_market k' π X P S ω)

/-! ## Measurability -/

/-- Everything the theorem speaks about at date `t`: price, total order flow, insider trade, signal, aggregate flow,
realized insider profit and dealer inventory. -/
noncomputable def Paths.obs (A : Paths) (v : ℝ) (t : ℕ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (A.price t, A.order t, A.trade t, A.signal t, A.flow t, A.profit v t, A.inventory t)

theorem agreeUpTo_iff_obs (T : ℕ) (v : ℝ) (A B : Paths) : AgreeUpTo T v A B ↔ ∀ t ≤ T, A.obs v t = B.obs v t := by
  simp only [AgreeUpTo, Paths.obs, Prod.mk.injEq]

section Measurable

variable [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace RI] [MeasurableSpace RD]

/-- The primitives are random variables on the common space. Their joint law is arbitrary. -/
structure Primitives.Meas (π : Primitives Ω E RI RD) : Prop where
  value : Measurable π.value
  fund : Measurable π.fund
  exo : Measurable π.exo
  noise : Measurable π.noise
  probe : Measurable π.probe
  seedI : Measurable π.seedI
  seedD : Measurable π.seedD

/-- The rules are measurable functions of what they read, date by date. -/
structure MeasRules (X : InsiderRule E RI) (P : DealerRule E RD) (S : SignalRule E) : Prop where
  insider : ∀ t, Measurable fun a : ℝ × Hist E t × RI => X t a.1 a.2.1 a.2.2
  dealer : ∀ t, Measurable fun a : Hist E t × ℝ × RD => P t a.1 a.2.1 a.2.2
  signal : ∀ t, Measurable fun a : (Fin (t + 1) → ℝ) × (Fin (t + 1) → ℝ) × (Fin (t + 1) → E) => S t a.1 a.2.1 a.2.2

theorem measurable_finSnoc {α : Type*} [MeasurableSpace α] {t : ℕ} {f : Ω → Fin t → α} {g : Ω → α}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => (Fin.snoc (α := fun _ => α) (f ω) (g ω) : Fin (t + 1) → α) := by
  refine Measurable.of_eval fun j => ?_
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa only [Fin.snoc_last] using hg
  · simpa only [Fin.snoc_castSucc, Function.comp_def] using (measurable_pi_apply j).comp hf

/-- One date of the market is a measurable function of the kernel, the history and the primitives. -/
theorem measurable_stepAt {π : Primitives Ω E RI RD} (hπ : π.Meas) {X : InsiderRule E RI} {P : DealerRule E RD}
    {S : SignalRule E} (hR : MeasRules X P S) {k : Ω → ℕ → ℝ} (hk : Measurable k) (t : ℕ) {h : Ω → Hist E t}
    (hh : Measurable h) : Measurable fun ω => stepAt (k ω) π X P S ω t (h ω) := by
  have hc (j : Fin t) : Measurable fun ω => h ω j := (measurable_pi_apply j).comp hh
  have hf : Measurable fun ω => ∑ m : Fin t, k ω m * (h ω (Fin.rev m)).2.2.1 :=
    Finset.measurable_sum _ fun m _ => ((measurable_pi_apply _).comp hk).mul (hc _).snd.snd.fst
  have hx : Measurable fun ω => X t (π.value ω) (h ω) (π.seedI ω) :=
    (hR.insider t).comp (hπ.value.prodMk (hh.prodMk hπ.seedI))
  have hY := ((hx.add ((measurable_pi_apply t).comp hπ.noise)).add ((measurable_pi_apply t).comp hπ.probe)).add hf
  have hp := (hR.dealer t).comp (hh.prodMk (hY.prodMk hπ.seedD))
  have hps : Measurable fun ω (j : Fin t) => (h ω j).1 := Measurable.of_eval fun j => (hc j).fst
  have hF : Measurable fun ω (j : Fin (t + 1)) => π.fund ω j :=
    Measurable.of_eval fun j => (measurable_pi_apply j.1).comp hπ.fund
  have he : Measurable fun ω (j : Fin (t + 1)) => π.exo ω j :=
    Measurable.of_eval fun j => (measurable_pi_apply j.1).comp hπ.exo
  have hs := (hR.signal t).comp ((measurable_finSnoc hps hp).prodMk (hF.prodMk he))
  exact hp.prodMk (hY.prodMk (hx.prodMk (hs.prodMk hf)))

/-- The finite-prefix maps `ω ↦ H_{t-1}` are measurable. -/
theorem measurable_runHist {π : Primitives Ω E RI RD} (hπ : π.Meas) {X : InsiderRule E RI} {P : DealerRule E RD}
    {S : SignalRule E} (hR : MeasRules X P S) {k : Ω → ℕ → ℝ} (hk : Measurable k) (t : ℕ) :
    Measurable fun ω => runHist (k ω) π X P S ω t := by
  induction t with
  | zero => exact Measurable.of_eval fun j => j.elim0
  | succ t ih =>
    have hc := measurable_stepAt hπ hR hk t ih
    exact measurable_finSnoc ih (hc.fst.prodMk (hc.snd.fst.prodMk (hc.snd.snd.snd.fst.prodMk
      (((measurable_pi_apply t).comp hπ.fund).prodMk ((measurable_pi_apply t).comp hπ.exo)))))

/-- **Every observable is measurable**, jointly in the primitives and in a kernel that may itself be random. -/
theorem measurable_obs {π : Primitives Ω E RI RD} (hπ : π.Meas) {X : InsiderRule E RI} {P : DealerRule E RD}
    {S : SignalRule E} (hR : MeasRules X P S) {k : Ω → ℕ → ℝ} (hk : Measurable k) (t : ℕ) :
    Measurable fun ω => (runPaths (k ω) π X P S ω).obs (π.value ω) t := by
  have hc (t : ℕ) := measurable_stepAt hπ hR hk t (measurable_runHist hπ hR hk t)
  have hpr : Measurable fun ω => (runPaths (k ω) π X P S ω).profit (π.value ω) t :=
    Finset.measurable_sum _ fun j _ => (hπ.value.sub (hc j).fst).mul (hc j).snd.snd.fst
  have hin : Measurable fun ω => (runPaths (k ω) π X P S ω).inventory t :=
    (Finset.measurable_sum _ fun j _ => (hc j).snd.fst).neg
  exact (hc t).fst.prodMk ((hc t).snd.fst.prodMk ((hc t).snd.snd.fst.prodMk ((hc t).snd.snd.snd.fst.prodMk
    ((hc t).snd.snd.snd.snd.prodMk (hpr.prodMk hin)))))

end Measurable

end Paper1Revision91
