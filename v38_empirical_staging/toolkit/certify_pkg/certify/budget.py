"""Cut-versus-halt calculator for the aggregate feedback budget.

The aggregate feedback budget of a market with baseline persistence ``a``,
common impact ``kappa`` and K adaptive classes with trading weights ``w_i``
and memory rates ``r_i`` (0 <= r_i < 1) is

    S = a + kappa * sum_i w_i / (1 - r_i).

``q_i = w_i / (1 - r_i)`` is the class's activity. S < 1 keeps shocks decaying.
A uniform cut scales every class's response by ``theta``; a halt removes one
class (or a set of classes) entirely.
"""

from __future__ import annotations

from typing import Iterable, Sequence

import numpy as np


def _arrays(w, r):
    w = np.asarray(w, dtype=float)
    r = np.asarray(r, dtype=float)
    if w.shape != r.shape:
        raise ValueError("w and r must have the same shape")
    if np.any(r >= 1.0) or np.any(r < 0.0):
        raise ValueError("memory rates must satisfy 0 <= r_i < 1")
    return w, r


def activities(w: Sequence[float], r: Sequence[float]) -> np.ndarray:
    """Class activities q_i = w_i / (1 - r_i)."""
    w, r = _arrays(w, r)
    return w / (1.0 - r)


def feedback_budget(a: float, kappa: float, w: Sequence[float], r: Sequence[float]) -> float:
    """Aggregate budget S = a + kappa * sum_i w_i / (1 - r_i)."""
    return float(a + kappa * activities(w, r).sum())


def budget_after_uniform_cut(a: float, kappa: float, w, r, theta: float) -> float:
    """Budget after every class's response is scaled by ``theta`` (theta=1/3 keeps one third).

    Equal to a + theta * (S - a): it depends on the classes only through S.
    """
    return float(a + theta * kappa * activities(w, r).sum())


def largest_class(w, r) -> int:
    """Index of the class with the largest activity q_i (ties: first index)."""
    return int(np.argmax(activities(w, r)))


def budget_after_halt(a: float, kappa: float, w, r, halted: int | Iterable[int] | None = None) -> float:
    """Budget after halting the class(es) ``halted``; default: the largest-activity class."""
    q = activities(w, r)
    if halted is None:
        halted = [largest_class(w, r)]
    elif isinstance(halted, (int, np.integer)):
        halted = [int(halted)]
    keep = np.ones_like(q, dtype=bool)
    keep[list(halted)] = False
    return float(a + kappa * q[keep].sum())


def cut_vs_halt(a: float, kappa: float, w, r, theta: float, ceiling: float,
                halted: int | Iterable[int] | None = None) -> dict:
    """Summary of the budget before and after a uniform cut and a class halt versus a ceiling."""
    S = feedback_budget(a, kappa, w, r)
    S_cut = budget_after_uniform_cut(a, kappa, w, r, theta)
    S_halt = budget_after_halt(a, kappa, w, r, halted)
    return {
        "S": S,
        "stable": S < 1.0,
        "S_uniform_cut": S_cut,
        "uniform_cut_meets_ceiling": S_cut <= ceiling,
        "S_halt": S_halt,
        "halt_meets_ceiling": S_halt <= ceiling,
        "halted_class": largest_class(w, r) if halted is None else halted,
        "ceiling": ceiling,
    }


def intro_example_markets(a: float = 0.3, kappa: float = 0.5, W: float = 0.2,
                          r_c: float = 0.5, delta: float = 0.05):
    """The two-class pair (M0, M1) of the paper's intervention example.

    M0: nodes r_c +/- delta/sqrt(3), weights (W/2, W/2);
    M1: nodes (r_c - delta, r_c + delta/3), weights (W/4, 3W/4).
    Their weight measures agree in moments through order two.
    Returns a dict with keys "M0" and "M1", each ``(w, r)``, plus ``a`` and ``kappa``.
    """
    s3 = np.sqrt(3.0)
    m0 = (np.array([W / 2, W / 2]), np.array([r_c - delta / s3, r_c + delta / s3]))
    m1 = (np.array([W / 4, 3 * W / 4]), np.array([r_c - delta, r_c + delta / 3]))
    return {"a": a, "kappa": kappa, "M0": m0, "M1": m1}
