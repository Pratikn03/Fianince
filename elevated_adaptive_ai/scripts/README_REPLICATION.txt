What Public Prices Certify — Complete Code, TeX Sources, Lean 4 Module, and Figures
====================================================================================

Title: What Public Prices Certify: Dormant Strategies, the Netting Atom, and Fee Design
Note: this file describes an earlier version. Its section, theorem and page numbers do not match v77 (Main 32 pages, Online Supplement 205 pages, Technical Appendix 373 pages).

Contents:
  1. LaTeX Sources (Synchronized via xr-hyper):
     - Paper1_Elevated_Adaptive_AI_Main.tex (32 pages in v77)
     - Paper1_Elevated_Adaptive_AI_Online_Supplement.tex (205 pages in v77)
     - Paper1_Elevated_Adaptive_AI_Technical_Appendix.tex (373 pages in v77)
     - paperdate.tex
     Note: Flip \anonymousfalse -> \anonymoustrue in the .tex files for double-blind submission
     (verified: 0 errors, 0 identity leaks).

  2. Vector Figures (13 PDFs):
     - All 11 core figures + 2 robustness figures:
       * fig_sec6_position_caps.pdf (Section S29 bounded-order / position-cap robustness)
       * fig_nonoracle_deferral.pdf (Section S30 out-of-sample deferral & persistence-shift benchmark)

  3. Python Simulation & Verification Code + JSON Outputs:
     - sim_sec6_position_caps.py -> results_sec6_position_caps.json, fig_sec6_position_caps.pdf
     - sim_sec6_linear_ftt.py -> results_sec6_linear_ftt.json (L1-deadband linear FTT & moderate J_2)
     - sim_nonoracle_deferral.py -> results_nonoracle_deferral.json, fig_nonoracle_deferral.pdf
     - refresh_receipt_hashes.py -> regenerates SHA-256 hashes in formal_verification_receipt.json

  4. Lean 4.34.1 Algebraic Proof Module (Zero Mathlib):
     - AdaptiveAITheorems.lean (place in repo/lean_proofs/Proofs/AdaptiveAITheorems.lean and
       run `lake build` under leanprover/lean4:v4.34.1).

Build PDFs (3 synchronized passes):
  for pass in 1 2 3; do
    pdflatex -interaction=nonstopmode Paper1_Elevated_Adaptive_AI_Online_Supplement.tex
    pdflatex -interaction=nonstopmode Paper1_Elevated_Adaptive_AI_Technical_Appendix.tex
    pdflatex -interaction=nonstopmode Paper1_Elevated_Adaptive_AI_Main.tex
  done

- verify_cara_return_ema.py: Exact SymPy symbolic verification of Proposition 3.6 (CARA dealer equilibrium under return-EMA feedback, quadratic liquidity fold Lambda_ret, K=1 Schur stability bound B_max, and full-information zero-feedback ignition suppression).
- verify_cara_underreaction_theorem.py: Exact SymPy + NumPy verification of Theorem 6.9 (CARA dealer equilibrium with under-reacting news, ignition threshold, and universal elimination of Schur-boundary escape).
- test_empirical_letf_panel.py: Clean empirical leveraged-ETF panel test with ETF fixed effects, exact Liang-Zeger date-clustered SEs, proper tracking-return labeling, and Theorem 6.9(ii) vs. Proposition 3.6(iii) signed-drift test (run without --smoke locally for live 2010-present data, or --smoke for offline check).
