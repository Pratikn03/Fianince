# What Public Prices Certify — v38 Replication & Verification Archive

This self-contained archive contains the v39 Named and Double-Blind manuscripts, all 21 vector figures, 122 Lean 4.34.1 modules (`lean_verification/Proofs/*.lean`, `lean_verification/Proofs/Formal/*.lean` and `lean_verification/CurrentProofs/*.lean`; 3,190 public theorems, counted by `scripts/count_mathlib_bundle.py` in the repository root; zero `sorry`/`admit`/`axiom`) that check algebraic identities, comparative-static signs, rational witnesses and, with Mathlib, the limit and one-sided-derivative arguments of Section 2 of the current paper (v77; scope in `lean_verification/V77_COVERAGE_MAP.md`), the Python symbolic and numerical verification scripts (`scripts/*.py`), a one-command master runner (`scripts/run_all.py`), and a cryptographic SHA-256 receipt (`lean_verification/formal_verification_receipt.json`).

## Quick Start (One-Command Verification)

```bash
pip install -r requirements.txt
python3 scripts/run_all.py
```

Expected runtime: ~45 seconds on a standard 4-core CPU. To verify file integrity alone:

```bash
python3 scripts/refresh_receipt_hashes.py --check
```

## Directory Layout

- `Paper1_Elevated_Adaptive_AI_Main.tex` & `.pdf` — Named Main Paper
- `Paper1_Elevated_Adaptive_AI_Online_Supplement.tex` & `.pdf` — Named Online Supplement
- `Main_v39_BLIND.tex` & `.pdf` — Double-Blind Main Paper (zero author/repo metadata)
- `Supp_v39_BLIND.tex` & `.pdf` — Double-Blind Online Supplement (zero author/repo metadata)
- `figures/` — All 21 PDF vector figures included in the Main Paper and Online Supplement
- `lean_verification/Proofs/` — Six Lean 4.34.1 modules (`CertifiableMarketDesign.lean`, `EndogenousKKTVaR.lean`, `InfiniteHorizonCarry.lean`, `CrossVenueMigration.lean`, `InternalNetting.lean`, `SocialWelfareFrontier.lean`), `Proofs.lean`, `lean-toolchain`, and `formal_verification_receipt.json`
- `scripts/` — All Python verification/simulation scripts, cached JSON outputs, and `run_all.py`

## Table / Figure / Proposition Manifest

| Manuscript Target | Script / Module | Output / Check |
| --- | --- | --- |
| Sec. 2 (Thms. 2.5–2.8), Sec. 6.4, Table 3, Figs. 5–6 | `scripts/run_frontier_benchmark.py` | Purely endogenous Student-$t_4$ square-root-impact benchmark (`frontier_benchmark_results.json`, `figures/fig_frontier_certifiability.pdf`, `figures/fig_frontier_atom_kink.pdf`) |
| Sec. 2 (arithmetic only; Theorems 2.5–2.8 are proved on paper) | `lean_verification/Proofs/CertifiableMarketDesign.lean` | Arithmetic of the closed-form netted half-width $p_{\mathrm{atom}}\mu$, given Theorem 2.7(i), and a rational witness |
| Sec. 3 (Prop. 3.6, Prop. 3.7, LQG–CARA algebra) | `scripts/verify_lqg_dree_sympy.py`, `scripts/verify_cara_return_ema.py`, `scripts/verify_inf_horizon_carry.py`, `InfiniteHorizonCarry.lean` | Symbolic equilibrium & geometric carry identities |
| Sec. 6.1–6.2 (Thm. 6.3, Props. 6.4–6.6, Thm. 6.7) | `scripts/verify_cara_underreaction_theorem.py`, `scripts/verify_endogenous_kkt_var.py`, `scripts/verify_unified_cara_adaptive_ode.py`, `EndogenousKKTVaR.lean` | Universal $\Lambda_{\mathrm{CARA}}<0$, KKT VaR clearing, $K=2$ ODE co-evolution (`results_unified_cara_adaptive_ode.json`) |
| Sec. 6.3 (Thm. 6.8, Props. 6.9–6.13, Rem. 6.10, Fig. 4) | `scripts/verify_frontier2_optimal_mechanism.py`, `scripts/verify_cross_venue_migration.py`, `scripts/verify_internal_netting.py`, `scripts/verify_welfare_frontier.py`, `CrossVenueMigration.lean`, `InternalNetting.lean`, `SocialWelfareFrontier.lean` | Elastic-Net deadband, $r_2$-robustness frontier, cross-venue floor, Gaussian netting, welfare triple point (`results_frontier2_optimal_mechanism.json`) |
| Receipt integrity | `scripts/refresh_receipt_hashes.py --check` | Verifies SHA-256 hashes of all bundled Lean, Python, and `.tex` files |

*Note on empirical diagnostics (Section 7.3 & Online Supplement):* All real-market checks in Section 7.3 are negative/feasibility diagnostics built from public daily/intraday feeds (ProShares official NAVs, FRED `VIXCLS`/`BAMLH0A0HYM2`, Yahoo Finance `SPY`/`ES=F`/`QQQ`/`NQ=F`, TWSE 2013–2016, CFTC COT) rather than causal identification tests; their standalone download/diagnostic scripts are archived separately in the full repository and are not required to reproduce any theorem, proof, or synthetic benchmark in this blind package.

## v38 Empirical Quasi-Experiment Staging (Runs 1--3)

This bundle adds Section 7.2 (a reduced-form diagnostic around the 2012 French and 2013 Italian transaction taxes; results injected, `\empiricalreadytrue`) and its empirical pipeline in `scripts/empirical_ftt/`:

```bash
pip install -r requirements.txt
python3 scripts/run_all.py                             # All 11 theory/simulation tests + the SHA-256 receipt check (all hashed files)
python3 scripts/empirical_ftt/run_all_empirical.py     # Downloads public OHLCV & executes Runs 1, 2, and 3
python3 scripts/empirical_ftt/inject_empirical_results.py  # Injects live tables/figures & recompiles PDFs
```

- `data/ftt_universe.csv` — Ticker universe checked against the official 2012 French list (arrêté of 12 July 2012) and the 2013 MEF exempt list; changes and sources in `data/COVERAGE_AUDIT.md` and `data/ftt_universe_audit_log.csv`.
- `scripts/empirical_ftt/run1_french_ftt_did.py` — Run 1: French FTT (Aug 1, 2012) two-way clustered DiD.
- `scripts/empirical_ftt/run2_italian_ftt_did.py` — Run 2: Italian FTT (Mar 1, 2013) & cohort-stacked FR+IT DiD.
- `scripts/empirical_ftt/run3_placebos_and_event_study.py` — Run 3: pooled weekly event study with a joint pre-trend test (2012 and the matched 2011 window), fake-date placebo (Nov 1, 2011), anticipation and announcement tests, control-split placebo, clean pre-announcement baseline, three-period model, and stale-open data-quality check.
