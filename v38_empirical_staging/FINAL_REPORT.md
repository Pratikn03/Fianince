> **Superseded in part (18 Dec 2026).** The Run 3 event study, placebos and the turnover interpretation below were revised: against a pre-announcement baseline, French turnover shows no decline (clean baseline -0.007, SE 0.055, p = 0.90). See the paper's Section 7.2, `results/SUMMARY_RUN3_REVISED.txt`, and `results/run3_placebos.json`.

# v38 empirical staging: run report (18 Dec 2026)

All numbers below are copied from `results/*.json` produced by `scripts/empirical_ftt/run_all_empirical.py` (full listing: `results/SUMMARY.txt`). Nothing was selected or rounded beyond what is shown.

## (a) Theory suite and Lean 4
- `scripts/run_all.py`: **all 11 theory/simulation scripts pass** (exit 0). The final SHA-256 receipt check **fails** on the bundle as shipped: `Paper1_Elevated_Adaptive_AI_Main.tex` hashes to 6ef3f9… but the receipt records 96f8b6… (stale receipt; the file was not modified by me).
- `lake build` in `lean_verification/` (Lean 4.34.1, Mathlib d13f23b, reused from the repository's identical build): **fails — 10 of 14 modules build, 4 fail**:
  - `Proofs/CertifiableMarketDesign.lean:77` — `decide` cannot evaluate `2/5 < grossDeadband …` (the v38 witness is not machine-checked as written);
  - `CurrentProofs/LQG_Dynamic_REE_Theorems.lean` — parse errors (`Σ`, `λ` used as identifiers);
  - `CurrentProofs/OptimalSupervisoryMechanism.lean` — definitions on ℝ need `noncomputable`;
  - `CurrentProofs/MasterEquationFlashCrash.lean` — parse errors, unsolved goals.
  The last three differ from the repository versions, which compile. No file contains `sorry`, `admit` or a custom `axiom`.

## (b) Ticker coverage
See `data/COVERAGE_AUDIT.md` and `data/ftt_universe_audit_log.csv`. Final universe: France 54 treated / 7 untreated domestic; Italy 32 taxed / 24 exempt; 24 DE/NL foreign controls.
Loaded: Run 1 and Run 3 84/85 tickers (dropped RAL.PA, no Yahoo data); Run 2 79/80 (dropped REC.MI, no Yahoo data before late 2013).

## (c) Estimates (two-way FE DiD, CGM two-way clustered SE)
    == Run1 FR vs domestic
      log_turnover    beta=-0.0770 se=0.1384 t=-0.56 p=0.5800 n=15240 firms=60 days=254
      vol_oc_bps      beta=-13.2870 se=8.3748 t=-1.59 p=0.1180 n=15240 firms=60 days=254
      vol_gk_bps      beta=-9.4275 se=5.6744 t=-1.66 p=0.1019 n=15240 firms=60 days=254
      spread_cs_bps   beta=-2.6637 se=4.1774 t=-0.64 p=0.5262 n=15180 firms=60 days=253
      intraday_share  beta=+0.0288 se=0.0204 t=+1.41 p=0.1636 n=15154 firms=60 days=253
    
    == Run1 FR vs foreign
      log_turnover    beta=-0.1302 se=0.0455 t=-2.86 p=0.0055 n=19555 firms=77 days=256
      vol_oc_bps      beta=-5.9153 se=6.3123 t=-0.94 p=0.3517 n=19555 firms=77 days=256
      vol_gk_bps      beta=-0.9206 se=6.2758 t=-0.15 p=0.8838 n=19555 firms=77 days=256
      spread_cs_bps   beta=-0.3440 se=3.1591 t=-0.11 p=0.9136 n=19478 firms=77 days=255
      intraday_share  beta=-0.0008 se=0.0130 t=-0.06 p=0.9507 n=19469 firms=77 days=255
    
    == Run2 IT vs domestic
      log_turnover    beta=-0.1320 se=0.1680 t=-0.79 p=0.4356 n=13777 firms=55 days=251
      vol_oc_bps      beta=+12.5714 se=8.3678 t=+1.50 p=0.1388 n=13805 firms=55 days=251
      vol_gk_bps      beta=+5.9214 se=9.6782 t=+0.61 p=0.5432 n=13805 firms=55 days=251
      spread_cs_bps   beta=+3.1875 se=4.8852 t=+0.65 p=0.5169 n=13750 firms=55 days=250
      intraday_share  beta=-0.0184 se=0.0220 t=-0.83 p=0.4075 n=13625 firms=55 days=250
    
    == Run2 IT vs foreign
      log_turnover    beta=-0.0915 se=0.0663 t=-1.38 p=0.1732 n=13826 firms=55 days=254
      vol_oc_bps      beta=+0.9884 se=6.1169 t=+0.16 p=0.8722 n=13826 firms=55 days=254
      vol_gk_bps      beta=-6.3326 se=5.0601 t=-1.25 p=0.2162 n=13826 firms=55 days=254
      spread_cs_bps   beta=+0.1809 se=3.8108 t=+0.05 p=0.9623 n=13771 firms=55 days=253
      intraday_share  beta=-0.0169 se=0.0176 t=-0.96 p=0.3396 n=13751 firms=55 days=253
    
    == Run2 stacked FR+IT
      log_turnover    beta=-0.1127 se=0.0387 t=-2.91 p=0.0042 n=33381 firms=132 days=510
      vol_oc_bps      beta=-2.8663 se=4.4304 t=-0.65 p=0.5188 n=33381 firms=132 days=510
      vol_gk_bps      beta=-3.2883 se=4.1372 t=-0.79 p=0.4282 n=33381 firms=132 days=510
      spread_cs_bps   beta=-0.0955 se=2.4332 t=-0.04 p=0.9687 n=33249 firms=132 days=508
      intraday_share  beta=-0.0080 se=0.0107 t=-0.75 p=0.4536 n=33220 firms=132 days=508
    
    == placebo_fake_date
      log_turnover    beta=+0.1227 se=0.0380 t=+3.23 p=0.0019 n=19843
      vol_oc_bps      beta=+6.1736 se=9.0494 t=+0.68 p=0.4972 n=19849
    
    == announcement_window
      log_turnover    beta=+0.0964 se=0.0452 t=+2.13 p=0.0362 n=9773
      vol_oc_bps      beta=+5.5625 se=10.3171 t=+0.54 p=0.5914 n=9779
    
    == placebo_fake_cutoff
      log_turnover    beta=+0.0439 se=0.0656 t=+0.67 p=0.5103 n=6093
      vol_oc_bps      beta=-0.5264 se=10.0551 t=-0.05 p=0.9587 n=6093
    
    == event_study_turnover: pre weeks p<0.05: 0/11; post weeks p<0.05: 4/13
       -12:+0.049(p=0.61) -11:+0.152(p=0.13) -10:+0.066(p=0.52) -9:+0.157(p=0.18) -8:+0.172(p=0.06) -7:-0.028(p=0.83) -6:-0.057(p=0.51) -5:+0.003(p=0.98) -4:+0.035(p=0.67) -3:-0.020(p=0.82) -2:-0.112(p=0.21) -1:+0.000(p=1.00) 0:-0.184(p=0.04) 1:-0.250(p=0.02) 2:-0.311(p=0.01) 3:-0.243(p=0.03) 4:-0.077(p=0.44) 5:-0.139(p=0.15) 6:-0.082(p=0.41) 7:-0.090(p=0.36) 8:-0.044(p=0.64) 9:-0.076(p=0.43) 10:-0.038(p=0.70) 11:-0.032(p=0.74) 12:-0.056(p=0.53)
    
    == event_study_vol_oc_bps: pre weeks p<0.05: 0/11; post weeks p<0.05: 0/13
       -12:-13.275(p=0.49) -11:-5.677(p=0.76) -10:-17.314(p=0.44) -9:-21.685(p=0.39) -8:+6.640(p=0.72) -7:-3.061(p=0.91) -6:-21.301(p=0.25) -5:-26.807(p=0.17) -4:-10.787(p=0.56) -3:-26.663(p=0.19) -2:-17.143(p=0.34) -1:+0.000(p=1.00) 0:-29.880(p=0.20) 1:-21.246(p=0.27) 2:-8.822(p=0.65) 3:-12.109(p=0.56) 4:-8.123(p=0.66) 5:-37.823(p=0.09) 6:+7.144(p=0.72) 7:-15.663(p=0.50) 8:-10.502(p=0.56) 9:-22.544(p=0.32) 10:-11.869(p=0.47) 11:-15.171(p=0.53) 12:-18.646(p=0.38)

## (d) Theorem 2.7 (intraday-netted tax: end-of-day turnover falls, intraday volatility not extinguished)
- **Turnover:** falls significantly only against foreign controls in France (β = −0.130 log points ≈ −12.2%, p = 0.0055) and in the stacked FR+IT design (β = −0.113 ≈ −10.7%, p = 0.0042). Against domestic controls it is negative but insignificant in both countries (FR −0.077, p = 0.58; IT −0.132, p = 0.44), and Italy vs foreign is −0.092 (p = 0.17).
- **Intraday volatility / variance share:** no estimate is significant at 5% in any specification; signs are mixed (France negative, Italy vs domestic positive). Standard errors of 4–10 bps mean moderate declines cannot be ruled out, so "not extinguished" is consistent with the data but not demonstrated.
- **Identification warnings:** the fake-date placebo on turnover is significant and positive (+0.123, p = 0.0019), and so is the announcement window (+0.096, p = 0.036); the event study shows positive pre-period turnover coefficients 8–12 weeks out and a post-event drop concentrated in weeks 0–3 (p < 0.05) that fades afterwards. Open-to-close volatility event-study coefficients are negative in almost all weeks before and after the event, none significant.
- **Verdict:** the sign pattern is consistent with the prediction in the foreign-control and stacked designs, but the evidence does **not** confirm Theorem 2.7: the turnover drop is not robust to domestic controls, the placebos show significant pre-period turnover movement, and the volatility "persistence" result is a null of limited power.

## Paper
`\empiricalreadytrue` set in `Paper1_Elevated_Adaptive_AI_Main.tex` and `Main_v38_BLIND.tex`; both recompiled (63 pages each, 0 LaTeX errors, 0 undefined references, 0 "??"; blind PDF has 0 author/affiliation hits). Section 7.4's text calls the runs "pre-registered"; no registration was made in this session.

## Fixes applied (second pass, 18 Dec 2026)
- **Lean:** `LQG_Dynamic_REE_Theorems`, `OptimalSupervisoryMechanism` and `MasterEquationFlashCrash` synced from the repository; `UnifiedCARAAdaptiveEquilibrium` also synced, because the repository `OptimalSupervisoryMechanism` imports its definitions. Bundle originals kept in `lean_bundle_original/`. Thirteen declaration names that existed only in the bundle versions (e.g. `fold_blowup_time_finite`, `audit_ic_upfront_feasible`, `feedbackBM_lt_one`) are gone; none is cited in the paper, README, scripts or receipt. `CertifiableMarketDesign` witness now proved by `unfold … ; grind` (axioms: propext, Classical.choice, Quot.sound). `lake build`: 3462/3462 jobs, 0 errors; no `sorry`/`admit`/`axiom`/`native_decide` in any source.
- **Section 7.4:** "pre-register and stage … runs" replaced as requested; the five other "pre-registered" mentions (introduction, contributions, roadmap, Section 7 item, conclusion) also removed. Findings paragraph added after Figure `fig:ftt_empirical_runs` in both mains. Pre-trend wording states the data exactly (no week individually significant, all p ≥ 0.06; weeks −11 to −8 positive up to +0.17) instead of "flat".
- **Receipt:** `refresh_receipt_hashes.py` now also hashes `CurrentProofs/`, `scripts/empirical_ftt/` and the v38 blind TeX (it looked for v37 names), and counts theorems instead of the hard-coded 42. 39/39 hashes pass (16 Lean, 19 Python, 4 TeX); `run_all.py`: 11/11 scripts + receipt check, exit 0.
- **PDFs** (3 passes each): Supplement 142 pp, Named Main 64 pp, Blind Main 64 pp, Blind Supplement 141 pp; 0 LaTeX errors, 0 undefined references, 0 overfull boxes, 0 "??"; blind PDFs 0 author/affiliation/repository hits in text and metadata.
