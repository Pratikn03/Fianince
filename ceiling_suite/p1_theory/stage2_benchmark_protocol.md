# Pre-Specified Benchmark Protocol: Stage 2 Sharp-Rate Estimator (`G02` / `G08`)

**Created before confirmatory execution (`2026-12-08`)**  
**Frozen Config:** `stage2_benchmark_config.json`  
**Script:** `stage2_sharp_rate_benchmark.py`  
**Output:** `stage2_sharp_rate_benchmark_results.json` (strict RFC-8259)

## 1. Objective
Construct, certify, and fairly benchmark an operational Python implementation of the two-stage sharp-rate estimator described in Theorem 7.4(iii) and Supplement S18, using deterministic minimax polynomial approximation (no `Classical.choose` oracle, no `cvxpy` external solver required), against:
1. Stage 1 truncation (`n:eqcut(iv)` / `n:exactrate(i)`), and
2. Frequency-domain Whittle MLE (on return records),

under identical simulated records and pre-specified failure/fallback rules.

## 2. Frozen Design Choices
- **RNG Seed:** `20261209` (deterministic `SeedSequence` per economy and record length).
- **Fallback rule:** When Yule–Walker / OLS Gram is non-positive-definite, pre-cut root leaves admissible region, Stage 1 pilot fails, or Stage 2 residual has no root on $W_T \cap [f, z_{\mathrm{hi}}]$, output fixed fallback $\bar a$ (`a`).
- **Economies (2 equilibrium designs x 2 memory bounds each = 4 parameterizations):**
  1. **Economy 1 (Baseline `realization()`):** $\bar a = 0.4, A = 0.2/1.0625, \sigma_F^2 = 1.0, \sigma_\xi^2 = 0.25$, $\theta = 0.5$, $r = [0.6 - 0.05/\sqrt{3}, 0.6 + 0.05/\sqrt{3}]$, $w = [0.0572, 0.0428]$. Tested at **oracle** $\bar r = 0.6288675$ and **conservative** $\bar r = 0.75$ ($\mu = 0.06$, $z_{\mathrm{hi}} = 0.985$, $B_{\tilde W} = 0.35$).
  2. **Economy 2 (Slow-memory contrast):** $\bar a = 0.3, A = 0.20, \sigma_F^2 = 2.0, \sigma_\xi^2 = 0.04$, $\theta = 0.80$, $r = [0.35, 0.72]$, $w = [0.01, 0.025]$. Tested at **oracle** $\bar r = 0.72$ and **conservative** $\bar r = 0.78$ ($\mu = 0.08$, $z_{\mathrm{hi}} = 0.985$, $B_{\tilde W} = 0.35$).
- **Record lengths:**
  - Pricing errors: $T \in \{1000, 2000, 4000, 8000, 16000, 32000\}$ (`200` replications/cell) for Economy 1; $\{2000, 4000, 8000, 16000, 32000, 64000\}$ (`200` replications/cell) for Economy 2.
  - Returns ($\Delta p_t$): Economy 1 at $T \in \{125000, 500000, 2000000\}$ (`100` replications/cell) under both oracle $\bar r = 0.6288675$ (matching `exact_rate_check`) and conservative $\bar r = 0.75$, with `Whittle` evaluated at $T \in \{125000, 500000\}$ (or all 3 lengths if periodogram count $2048$ keeps runtime bounded).
- **Stage 2 Solvers:**
  - `stage2_wc`: literal Theorem 7.4(iii) $\ell^2$ worst-case noise scale $\delta_{\mathrm{WC}}(T)$ fed into deterministic Lemma B minimax solver on 201 Chebyshev-Lobatto nodes and precomputed across a 45-node $[f, z_{\mathrm{hi}}]$ lookup table with linear interpolation.
  - `stage2_mse`: variance-calibrated RMS scale $\delta_{\mathrm{RMS}}(T) = \delta_{\mathrm{WC}}(T)/\sqrt{L}$ fed into the same solver, separating minimax worst-case shrinkage bias from Monte Carlo statistical variance.

## 3. Outcomes Recorded (No Selective Filtering)
Every run reports: conditional median error (no fallback), unconditional median error (with fallback $\bar a$), 95% distribution-free order-statistic CI, fallback fraction, fitted log-log convergence slope $\pm$ SE against theoretical $-h(D_\theta)/2$ and $-\gamma(f)/2$, deterministic Lemma B modulus certification on $[0, \bar r]$, and wall-clock runtime. Failures or slow/uncompetitive regimes of Stage 2 (e.g., worst-case shrinkage bias when $\tilde W \ll B_{\tilde W}$ on fast-memory baseline at short $T$) are explicitly reported as scientific findings.
