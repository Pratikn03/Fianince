**Double-Blind Cover Letter — *Journal of Economic Dynamics and Control***

Dear Editors,

We respectfully submit our manuscript, *"What Public Prices Certify: Market-Wide Restrictions, Targeted Halts, and Adaptive Feedback,"* for consideration in the *Journal of Economic Dynamics and Control* (*JEDC*). This manuscript is original, has not been published previously, and is not under consideration elsewhere. In accordance with double-blind review standards, all author-identifying details have been redacted from the submission files and this letter.

### Relevance to *JEDC* and Summary of Contributions

*JEDC* publishes research at the intersection of dynamic economic systems, heterogeneous-agent modeling, adaptive learning, and policy control. Our paper addresses a central regulatory control problem in algorithmic financial markets: what public prices alone can certify about market-wide restrictions versus targeted halts, and how that supervisory boundary breaks down once trading algorithms adapt online to the policy itself.

We nest both regimes inside a single canonical three-equation feedback-market model whose algorithmic population is summarized at each date by a *merged feedback measure* $M_t = \sum_{i=1}^K w_{i,t}\delta_{r_i}$:

1. **Static identification and supervisory control (Sections 3–5):** At fixed impact, aggregate prices depend on the trader population solely through $M$. A passive pricing-error record learns the aggregate feedback budget $S$ at a spacing-free near-parametric rate, sufficing to calibrate a uniform market-wide cut. By contrast, separating $K$ closely spaced memory groups for a targeted halt requires sample sizes scaling as $(\Delta\eta)^{-(4K-2)}$ even under active probing. Verified class-flow reports eliminate this spacing penalty and act as complements—not substitutes—to public prices.
2. **Competitive CARA dealer equilibrium and raw-return information loss (Sections 3 and 7):** Endogenous CARA dealer inventory repricing preserves merged-measure invariance under both pricing-error and return-EMA feedback, and shifts uniform-cut calibration onto the calm principal equilibrium branch (learnable at a spacing-free locally minimax rate). In finite samples, raw returns carry $2{,}900$–$20{,}400\times$ less Fisher information than pricing errors.
3. **Online adaptive learning and safe-harbor collapse (Section 6):** Full-information CARA dealers instantaneously capitalize persistent news and suppress zero-feedback momentum ignition identically, isolating gradual news absorption as the exact boundary to the adaptive-learning regime. Once $M_t$ evolves online via stochastic-approximation learning on return-EMA signals, an exact Jury instability boundary $a_{\mathrm{crit}}(r) \in (1/3, \sqrt{2}-1]$ separates self-stabilizing markets from runaway oscillatory feedback, free entry hits a finite crowding cliff, and dormant slow-horizon momentum desks ($w_{2,0}=0$) wake up under a smooth quadratic transaction tax—causing observationally identical markets to respond oppositely to the same policy.

### Formal Verification Boundary and Empirical Honesty

To ensure full reproducibility, all formal proofs and numerical tables are archived across three verification tiers in the anonymized replication package: **Lean 4.34.1** checks `1,544` named zero-`sorry` declarations across `164` modules (`4,303` project constants scanned), **SymPy** verifies the CARA return-EMA equilibria, Lyapunov solutions, and Jury polynomials to zero remainder, and **Python** reproduces all Monte Carlo, bounded-order, linear-FTT, and out-of-sample deferral tables. Machine checking certifies formal logical consistency of the encoded statements rather than economic realism or empirical validity, and every remaining paper-only analytic step is mapped in Online Supplement Section S10.

Finally, we emphasize that this paper is theoretical: the historical market exercises in Online Supplement Section S12 are strictly diagnostic illustrations that cannot establish model-form feedback or causal direction without the joint beneficial-owner, independent-fundamental, and exogenous-intervention dataset specified in Section 7.3.

Enclosed with this submission are our Elsevier Highlights (`elsevier_highlights.txt`), plain-text abstract (`plain_text_abstract.txt`), and suggested neutral referees (`suggested_referees.md`). We thank the Editors and referees for their consideration.

Sincerely,  
*[Corresponding Author — Redacted for Double-Blind Review]*
