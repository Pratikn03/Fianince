# CertifyBench v1.0

**CertifyBench** is an open, deterministic benchmark suite for adaptive liquidity certification, rational expectations equilibrium (REE) stress testing, mechanism design evaluation, and structural market data bridges.

## Installation

```bash
pip install -e /Users/pratik_n/Downloads/Machine_Markets_Master_Release/certifybench --no-build-isolation --no-deps
```

## Usage

```bash
certifybench run --all
# or
python -m certifybench.cli run --all
```

Outputs are written to `certifybench/results/certifybench_leaderboard.json` and `certifybench/results/certifybench_leaderboard.tex`.

## Benchmark Tasks

- **Task B1 (`b1_static_certification.py`)**: Standardized $(\Delta\eta)^{-(4K-2)}$ composition-barrier vs. spacing-free aggregate-budget certification test, plus the $2{,}900$--$20{,}400\times$ raw-return Fisher information collapse benchmark.
- **Task B2 (`b2_adaptive_liquidity_fold.py`)**: 100-grid continuum PDE + rational LQG-DREE VaR-tightening stress test scoring fold-collapse time $T^*$ and $(T^* - t)^{2/3}$ blow-up scaling.
- **Task B3 (`b3_mechanism_leaderboard.py`)**: Head-to-head policy evaluator comparing (1) No-Tax Baseline, (2) Smooth Quadratic Tax, (3) Speed Bump / Batch Proxy, and (4) Optimal Huber-$L_1$ Kinked Fee + Zero-PII CCID Audit across `Var(dp)`, `Lambda_ret`, `W_2_end`, and `PII_bits_disclosed`.
- **Task B4 (`b4_structural_bridges.py`)**: Drop-in structural adapters for SEC CAT schema (`bridges/cat_schema_bridge.py`), U.S. ETF–NAV + FRED (`bridges/etf_nav_bridge.py`), and GMX v2 on-chain wallet-tagged flows.
