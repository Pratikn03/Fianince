**Double-Blind Cover Letter — *Quantitative Economics***

Dear Editors,

We respectfully submit our manuscript, *"What Public Prices Certify: Market-Wide Restrictions, Targeted Halts, and Adaptive Feedback,"* for consideration in *Quantitative Economics*. This submission is original, has not been published previously, and is not under consideration elsewhere. In accordance with *Quantitative Economics* double-blind review policy, all author-identifying information has been redacted from the manuscript, online supplement, and this letter.

### Overview of the Contribution

Regulators facing algorithmic price amplification must choose between market-wide curbs (circuit breakers, speed bumps, transaction taxes) and targeted halts backed by account-level audit trails (such as the U.S. Consolidated Audit Trail or EU MiFID II algorithm IDs). We analyze this choice inside a single canonical three-equation feedback-market model whose algorithmic population is summarized at each date by a *merged feedback measure* $M_t = \sum_{i=1}^K w_{i,t}\delta_{r_i}$. Our paper establishes four connected theoretical contributions:

1. **Public-price sufficiency and spacing-free vs. composition bounds (Sections 3–4):** Public prices depend on the algorithmic population solely through $M$ at fixed impact and in competitive CARA dealer equilibrium. A single passive pricing-error record learns the aggregate feedback budget $S$ at a spacing-free, near-parametric rate, whereas separating $K$ closely spaced memory groups requires sample sizes scaling as $(\Delta\eta)^{-(4K-2)}$ even under active probing.
2. **Supervisory policy and verified class-flow reports (Section 5):** At fixed impact, calibrating a uniform market-wide cut requires only $S$, whereas certifying a targeted halt requires trader composition unless backed by verified class-flow tags or an ex post pilot. Verified class-flow reports eliminate the spacing penalty and act as *complements* rather than substitutes to public prices, carrying positive net value only when paired with prices to alter the chosen supervisory action.
3. **Endogenous CARA dealer repricing and raw-return information loss (Sections 3 and 7):** Competitive CARA dealer repricing preserves merged-measure invariance under both pricing-error and return-EMA feedback, shifts uniform-cut calibration onto the calm principal branch—where it remains learnable at a spacing-free locally minimax rate—and reveals that raw returns carry $2{,}900$–$20{,}400\times$ less finite-sample Fisher information than pricing errors ($1{,}000$ pricing errors outperform $32$ million raw returns).
4. **Online adaptive learning and safe-harbor collapse (Section 6):** We prove that full-information CARA dealers instantaneously capitalize persistent news and suppress zero-feedback momentum ignition identically, isolating gradual news absorption as the exact boundary to the adaptive-learning regime. Once $M_t$ evolves online under return-EMA feedback, even the uniform-cut safe harbor collapses: an exact universal instability boundary $a_{\mathrm{crit}}(r) \in (1/3, \sqrt{2}-1]$ separates self-stabilization from runaway oscillatory feedback, free entry hits a finite crowding cliff, and an open set of dormant slow-horizon momentum desks ($w_{2,0}=0$) leaves pre-policy return patterns unchanged yet wakes up under a smooth quadratic transaction tax, causing observationally identical markets to respond oppositely to the same policy.

### Machine-Checked Verification Boundary

All formal proofs and numerical tables are archived across three verification tiers in the anonymized replication package: (i) **Lean 4.34.1** checks `1,544` named zero-`sorry` declarations across `164` modules (`4,303` project constants scanned), comprising `1,490` static-regime declarations (covering `89/89` ledger entries plus Proposition S10.1 closures) and `54` algebraic, Lyapunov, Jury, CARA, and strip declarations, alongside `49` interval-arithmetic enclosures and `27` executable rational decision-checker certificates; (ii) **SymPy** verifies the CARA return-EMA equilibria, ignition thresholds, and exact rational Lyapunov/Jury polynomials to zero remainder; and (iii) **Python** reproduces all Monte Carlo, bounded-order, linear-FTT, and out-of-sample deferral tables. We state the verification boundary explicitly in Section 8 and Online Supplement Section S10: machine checking certifies formal logical consistency of the encoded statements, not economic realism or empirical validity, and every remaining paper-only analytic step is mapped transparently in Online Supplement Section S10.

### Empirical and Stress-Test Honesty

This paper is theoretical. As stated clearly in Sections 7.3 and 8, the historical market exercises archived in Online Supplement Section S12 are strictly diagnostic illustrations; they cannot establish model-form feedback or causal direction without a joint beneficial-owner, independent-fundamental, and exogenous-intervention dataset (whose four-part empirical design is specified in Section 7.3). Similarly, our bounded-order and linear-FTT stress tests, along with out-of-sample deferral diagnostics when baseline persistence is unknown, are reported with full scope limitations.

We thank the Editors and referees for their time and consideration.

Sincerely,  
*[Corresponding Author — Redacted for Double-Blind Review]*
