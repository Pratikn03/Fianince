"""Core definitions: public-price equivalence, Clarke half-width, dormancy.

Notation
--------
u0   background (firm-level, non-sleeve) flow, a random variable
s    the dormant sleeve's signal; the sleeve trades u = w * s with weight w >= 0
R    the next-period return the sleeve's trade earns, so gross margin is E[s R]
tau  a static fee; under *netted* billing it is assessed on u0 + w s, under
     *gross* billing on the sleeve's own flow w s.

A sleeve at w = 0 is *dormant-stable* when the right derivative of its
expected profit Pi(w) = E[w s R] - (c/2) w^2 E[s^2] - fee(w) is <= 0 at 0.
"""

from __future__ import annotations

from typing import Callable

import numpy as np
from scipy import stats


# ---------------------------------------------------------------------------
# Public-price equivalence
# ---------------------------------------------------------------------------

def public_price_equivalent(tape_a, tape_b, atol: float = 0.0) -> dict:
    """Pathwise check that two simulated populations produced the same public tape.

    Two populations are public-price equivalent on a window when they generate
    identical price paths there. With ``atol = 0`` this is exact equality; a
    positive tolerance reports near-equivalence (e.g. when a dormant sleeve
    drifts by a tiny amount before the rule change).
    """
    a = np.asarray(tape_a, dtype=float)
    b = np.asarray(tape_b, dtype=float)
    if a.shape != b.shape:
        raise ValueError("tapes must have the same shape")
    gap = float(np.max(np.abs(a - b))) if a.size else 0.0
    return {"equivalent": gap <= atol, "max_abs_gap": gap, "atol": atol}


def distributional_price_equivalence(samples_a, samples_b, alpha: float = 0.05) -> dict:
    """Distributional check via a two-sample Kolmogorov-Smirnov test.

    Use for populations simulated on independent seeds: failing to reject is
    *consistent with* equal price laws, not a proof of it.
    """
    res = stats.ks_2samp(np.asarray(samples_a, float), np.asarray(samples_b, float))
    return {"ks_stat": float(res.statistic), "p_value": float(res.pvalue),
            "reject_equal_laws": bool(res.pvalue < alpha), "alpha": alpha}


# ---------------------------------------------------------------------------
# Clarke half-width of the netted L1 fee  f(w) = E|u0 + w s|  at w = 0
# ---------------------------------------------------------------------------

def netted_l1_one_sided_derivatives(u0, s, eps: float = 1e-4) -> tuple[float, float]:
    """Finite-difference left and right derivatives of f(w) = E|u0 + w s| at 0."""
    u0 = np.asarray(u0, float)
    s = np.asarray(s, float)
    f_plus = np.mean(np.abs(u0 + eps * s))
    f_zero = np.mean(np.abs(u0))
    f_minus = np.mean(np.abs(u0 - eps * s))
    return float((f_zero - f_minus) / eps), float((f_plus - f_zero) / eps)


def clarke_halfwidth_mc(u0, s, eps: float = 1e-4) -> dict:
    """Monte Carlo half-width and center of the Clarke subdifferential of E|u0 + w s| at 0.

    Half-width = (D_+ f - D_- f) / 2. Theory: p_atom * E[|s| | u0 = 0].
    """
    d_left, d_right = netted_l1_one_sided_derivatives(u0, s, eps)
    return {"d_left": d_left, "d_right": d_right,
            "halfwidth": 0.5 * (d_right - d_left), "center": 0.5 * (d_right + d_left)}


def clarke_halfwidth_closed_form(u0=None, s=None, *, p_atom: float | None = None,
                                 mean_abs_s_given_atom: float | None = None) -> float:
    """Closed form p_atom * E[|s| | u0 = 0].

    Either pass samples (u0, s) to estimate both factors exactly from the
    sample, or pass ``p_atom`` and ``mean_abs_s_given_atom`` directly.
    """
    if u0 is not None and s is not None:
        u0 = np.asarray(u0, float)
        s = np.asarray(s, float)
        atom = u0 == 0.0
        p = float(np.mean(atom))
        return p * float(np.mean(np.abs(s[atom]))) if p > 0 else 0.0
    if p_atom is None or mean_abs_s_given_atom is None:
        raise ValueError("pass samples (u0, s) or p_atom and mean_abs_s_given_atom")
    return float(p_atom) * float(mean_abs_s_given_atom)


# ---------------------------------------------------------------------------
# Dormancy check  D_+ Pi(0) <= 0
# ---------------------------------------------------------------------------

def _fee_right_derivative(fee, u0, s, tau: float, eps: float) -> float:
    u0 = np.asarray(u0, float) if u0 is not None else None
    s = np.asarray(s, float)
    if callable(fee):
        base = u0 if u0 is not None else np.zeros_like(s)
        return float((np.mean(fee(base + eps * s)) - np.mean(fee(base))) / eps)
    if fee == "none":
        return 0.0
    if fee == "smooth_quad":
        # tau/2 * u^2 on the sleeve's own flow: derivative at w=0 is 0
        return 0.0
    if fee == "gross_l1":
        # tau * |w s| on the sleeve's own flow: right derivative tau * E|s|
        return float(tau * np.mean(np.abs(s)))
    if fee == "net_l1":
        if u0 is None:
            raise ValueError("net_l1 needs background flow samples u0")
        atom = u0 == 0.0
        # D_+ E|u0 + w s| = E[sign(u0) s; u0 != 0] + E[|s|; u0 = 0]
        return float(tau * (np.mean(np.where(atom, 0.0, np.sign(u0) * s))
                            + np.mean(np.where(atom, np.abs(s), 0.0))))
    raise ValueError(f"unknown fee {fee!r}")


def dormancy_right_derivative(s, R, fee="none", tau: float = 0.0, u0=None,
                              eps: float = 1e-6) -> float:
    """Right derivative D_+ Pi(0) of the dormant sleeve's expected profit.

    Pi(w) = E[w s R] - (c/2) w^2 E[s^2] - Fee(w); the quadratic friction has
    zero derivative at 0, so D_+ Pi(0) = E[s R] - D_+ Fee(0).

    fee: "none", "smooth_quad", "gross_l1" (tau*|w s|), "net_l1" (tau*|u0 + w s|,
    needs u0), or a callable phi so that Fee(w) = E[phi(u0 + w s)] (u0 = 0 if
    not given). Expectations are sample means over the paired arrays.
    """
    s = np.asarray(s, float)
    R = np.asarray(R, float)
    gross_margin = float(np.mean(s * R))
    return gross_margin - _fee_right_derivative(fee, u0, s, tau, eps)


def is_dormant(s, R, fee="none", tau: float = 0.0, u0=None, tol: float = 0.0) -> bool:
    """True when D_+ Pi(0) <= tol, i.e. w = 0 is a (first-order) best response."""
    return dormancy_right_derivative(s, R, fee=fee, tau=tau, u0=u0) <= tol
