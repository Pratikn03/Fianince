# LQG Dynamic Rational-Expectations Equilibrium (LQG-DREE) Proof & Lean 4 Kit

## Contents
- `LQG_Dynamic_REE_Proofs.pdf` / `.tex` — Complete, self-contained LaTeX proofs for Theorems 1–3 (Rational Kalman Filter & Martingale Orthogonality, VaR-Constrained Liquidity Fold & Adverse-Selection Conservatism, and Multi-Horizon $K=2$ Stability & Barrier Conservation).
- `LQG_Dynamic_REE_Theorems.lean` — Ready-to-compile Lean 4.34.1 + Mathlib module containing 7 zero-`sorry`, zero-`admit`, zero-`native_decide` theorems matching every algebraic identity and strict inequality in the PDF.
- `verify_lqg_dree_sympy.py` — Independent SymPy symbolic verifier (passes with 0 remainder).

## Local Verification (on your Mac)
1. Run SymPy verification:
   ```bash
   python3 verify_lqg_dree_sympy.py
   ```
2. Drop `LQG_Dynamic_REE_Theorems.lean` into your existing Lean 4.34.1 (`Fianince/lean_proofs/`) directory and compile:
   ```bash
   lake build LQG_Dynamic_REE_Theorems
   ```
