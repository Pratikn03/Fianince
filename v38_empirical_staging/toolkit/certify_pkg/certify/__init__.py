"""certify: definitions, benchmark and calculators for price-certifiable market design.

Modules
-------
definitions  public-price equivalence, Clarke half-width of a netted L1 fee, dormancy check
benchmark    endogenous Student-t / square-root-impact dormant-twin benchmark
budget       cut-versus-halt feedback-budget calculator
"""

from .definitions import (
    public_price_equivalent,
    distributional_price_equivalence,
    clarke_halfwidth_mc,
    clarke_halfwidth_closed_form,
    netted_l1_one_sided_derivatives,
    dormancy_right_derivative,
    is_dormant,
)
from .benchmark import BenchmarkConfig, simulate_market, run_benchmark, atom_sweep
from .budget import (
    feedback_budget,
    budget_after_uniform_cut,
    budget_after_halt,
    largest_class,
    cut_vs_halt,
)

__version__ = "0.1.0"

__all__ = [
    "public_price_equivalent",
    "distributional_price_equivalence",
    "clarke_halfwidth_mc",
    "clarke_halfwidth_closed_form",
    "netted_l1_one_sided_derivatives",
    "dormancy_right_derivative",
    "is_dormant",
    "BenchmarkConfig",
    "simulate_market",
    "run_benchmark",
    "atom_sweep",
    "feedback_budget",
    "budget_after_uniform_cut",
    "budget_after_halt",
    "largest_class",
    "cut_vs_halt",
]
