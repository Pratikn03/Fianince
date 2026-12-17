What Public Prices Certify — Complete Code, TeX Sources, Lean 4 Module, and Figures
====================================================================================

Title: What Public Prices Certify: Market-Wide Restrictions, Targeted Halts, and Adaptive Feedback

Contents:
  1. LaTeX Sources (Synchronized via xr-hyper):
     - Paper1_Elevated_Adaptive_AI_Main.tex (51 pages, 0 errors/warnings/overfull)
     - Paper1_Elevated_Adaptive_AI_Online_Supplement.tex (134 pages, 0 errors/warnings/overfull)
     - paperdate.tex
     Note: Flip \anonymousfalse -> \anonymoustrue in both .tex files for double-blind submission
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
    pdflatex -interaction=nonstopmode Paper1_Elevated_Adaptive_AI_Main.tex
  done
