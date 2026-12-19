# certify

A small Python toolkit for **price-certifiable market design**. Public prices can certify only properties that every observationally equivalent market shares. Safety against dormant adaptive strategies, or against recomposed order flow, needs order-level information. This package provides reusable versions of the paper's core objects:

| Module | What it provides |
|---|---|
| `certify.definitions` | public-price equivalence checks; the Clarke half-width of the netted L1 fee `E|u0 + w s|` at `w = 0`, by Monte Carlo and in closed form (`p_atom * E[|s| given u0 = 0]`); a dormancy check `D_+ Pi(0) <= 0` for a given fee and signal |
| `certify.benchmark` | the endogenous Student-t(4), square-root-impact dormant-twin benchmark, with every parameter exposed. It returns variance gaps and awakening shares for each fee regime (`none`, `smooth_quad`, `net_l1`, `gross_l1`) and runs a sweep over the zero-atom mass |
| `certify.budget` | the cut-versus-halt calculator for the aggregate feedback budget `S = a + kappa * sum_i w_i/(1 - r_i)`, the budget after a uniform cut, and the budget after a class is halted |

Dependencies: `numpy` and `scipy`. Tested on Python 3.11 and 3.14 (`pyproject.toml` declares 3.10 or later, which has not been tested).

## Install

```bash
pip install -e .            # from this folder
pip install -e .[test]      # with pytest
```

## Usage

```python
import numpy as np
from certify import (clarke_halfwidth_mc, clarke_halfwidth_closed_form, is_dormant,
                     run_benchmark, atom_sweep, cut_vs_halt)
from certify.budget import intro_example_markets

# 1. Clarke half-width of the netted L1 fee: zero unless background flow has an atom at 0
rng = np.random.default_rng(0)
s  = rng.standard_t(4, 200_000) / np.sqrt(2)
u0 = np.where(rng.random(s.size) < 0.25, 0.0, rng.standard_normal(s.size))
clarke_halfwidth_mc(u0, s)["halfwidth"], clarke_halfwidth_closed_form(u0, s)

# 2. Dormancy: does w = 0 stay a best response under a fee?
R = 0.2 * s + rng.standard_normal(s.size)          # E[s R] > 0: a profitable twin
is_dormant(s, R, "smooth_quad", tau=0.28)           # False: the smooth fee has no kink
is_dormant(s, R, "gross_l1", tau=0.45)              # True: a gross sleeve-level kink locks it
is_dormant(s, R, "net_l1", tau=0.45, u0=rng.standard_normal(s.size))  # False when p_atom = 0

# 3. Benchmark (the paper's Section 6.4 table uses seeds 0..39 and the defaults)
table = run_benchmark(seeds=range(40))
table["smooth_quad"]["overshoot_pct"], table["gross_l1"]["wake_rate_PB"]
run_benchmark(seeds=range(10), tau_q=0.1, kappa=0.6)   # any BenchmarkConfig field can be overridden
atom_sweep()                                            # net_l1 awakening as p_atom varies

# 4. Cut versus halt (the paper's two-market example)
ex = intro_example_markets()
cut_vs_halt(ex["a"], ex["kappa"], *ex["M0"], theta=1/3, ceiling=0.375)
```

## Reproducibility

With the default `BenchmarkConfig`, `certify.benchmark.simulate_market` makes the same random draws in the same order as the replication script `scripts/run_frontier_benchmark.py`, and it applies the same updates. That script and its full output `frontier_benchmark_results.json` are part of the paper's replication package, not of this toolkit. The toolkit ships a verbatim copy of the parts of that output the tests use (the regime statistics and the net-L1 zero-atom sweep) in `tests/data/frontier_benchmark_results.json`. The test suite checks that:

* `run_benchmark(range(40))` reproduces every cell of the paper's benchmark table: post-policy variances in P_A and P_B, the certifiability gap, the overshoot, the post-policy `w2` and the wake rate. It also reproduces the table note (pre-policy variances `3.0663` and `3.0671`, and mean pre-policy `w2` of `0.0005`). Every statistic also matches the archived copy in `tests/data/frontier_benchmark_results.json` to a relative tolerance of 1e-12. This includes the net-L1 sweep over the zero-atom mass.
* the cut-versus-halt calculator reproduces the introduction's example: budgets `0.5007` and `0.5006`; `0.367` after a cut to one third; `0.395` and `0.345` after halting the largest group; and `0.455` after a named-class halt with the labels swapped.
* the Monte Carlo Clarke half-width agrees with the closed form at every `p_atom` in {0, 0.25, 0.5, 0.75, 1}.

Run the tests with:

```bash
python -m pytest -q
```

For the latest output, see `TEST_REPORT.md`.

## Scope and caveats

* The benchmark is a simulation. It illustrates the theorems but does not test them on data.
* `distributional_price_equivalence` uses a two-sample KS test. Failing to reject equal laws is consistent with equivalence but does not prove it.
* The dormancy check is first-order. It uses sample means over paired `(s, R, u0)` arrays and ignores the quadratic friction, because the friction's derivative is zero at `w = 0`.

## Citation

Until a public working paper exists, cite the toolkit as:

```
@software{certify_toolkit,
  title   = {certify: a toolkit for price-certifiable market design},
  version = {0.1.0},
  year    = {2026},
  note    = {Companion code; author list and DOI to be added on release}
}
```

## License

Apache License, Version 2.0. See the `LICENSE` file in this folder.
