"""Endogenous non-Gaussian square-root-impact dormant-twin benchmark.

A parameterized re-implementation of the logic of the replication script
``scripts/run_frontier_benchmark.py`` (``simulate_market`` and ``main``).
With the default :class:`BenchmarkConfig` it performs the same random draws
in the same order and the same arithmetic, so it reproduces that script's
numbers for the same seeds.

Model (per period t)
--------------------
  shocks:     eps_F, xi ~ Student-t(4) scaled to unit variance (xi further x0.35)
  background: u0 = 0 w.p. p_atom, else 0.55 * Student-t(5) scaled to unit variance
  fundamental: g_F = rho_F g_F + 0.55 eps_F,  F_t = F_{t-1} + g_F
  flow:       Q_t = xi + u0 + w1 y1 + w2 y2  (w2 only in population P_B)
  pricing error: x_t = a_x x_{t-1} + kappa sign(Q) sqrt|Q| - beta_F dF
  sleeves learn by clipped online projected gradient on realized next-period P&L;
  the slow sleeve (dormant twin, w2 = 0 at start) uses a batch window B.
Fee regimes (active for t >= T_pre): none, smooth_quad (tau_q/2 u^2 per sleeve),
net_l1 (tau_1 |u0 + u1 + u2| firm-wide), gross_l1 (tau_1 |u_k| per sleeve).
"""

from __future__ import annotations

from dataclasses import dataclass, asdict, replace
from typing import Iterable, Sequence

import numpy as np

REGIMES = ("none", "smooth_quad", "net_l1", "gross_l1")


@dataclass(frozen=True)
class BenchmarkConfig:
    T: int = 5800
    T_burn: int = 200
    T_pre: int = 1450
    post_offset: int = 1800          # post window is [T_pre + post_offset, T)
    p0_atom: float = 0.0
    tau_q: float = 0.28
    tau_1: float = 0.45
    kappa: float = 0.85
    rho_F: float = 0.72
    a_x: float = 0.25
    beta_F: float = 0.65
    r1: float = 0.15
    r2: float = 0.85
    w1_init: float = 2.85
    w2_init: float = 0.0
    lr1: float = 0.010
    lr2: float = 0.025
    c1: float = 0.012
    c2: float = 0.005
    B_win: int = 250
    w1_max: float = 3.2
    w2_max: float = 4.0
    wake_threshold: float = 0.05

    def to_dict(self) -> dict:
        return asdict(self)


def sqrt_impact(q: float, kappa: float = 0.85) -> float:
    return kappa * np.sign(q) * np.sqrt(abs(q))


def simulate_market(regime: str, population: str, seed: int,
                    config: BenchmarkConfig | None = None, return_paths: bool = False, **overrides):
    """Simulate one market. ``population`` is "P_A" (no dormant sleeve) or "P_B" (with one).

    Keyword overrides (e.g. ``p0_atom=0.5``) replace fields of ``config``.
    """
    if regime not in REGIMES:
        raise ValueError(f"regime must be one of {REGIMES}")
    if population not in ("P_A", "P_B"):
        raise ValueError("population must be 'P_A' or 'P_B'")
    cfg = replace(config or BenchmarkConfig(), **overrides)
    T, T_burn, T_pre = cfg.T, cfg.T_burn, cfg.T_pre
    kappa, tau_q, tau_1 = cfg.kappa, cfg.tau_q, cfg.tau_1

    rng = np.random.default_rng(seed)
    eps_F = rng.standard_t(df=4, size=T) / np.sqrt(2.0)
    xi = rng.standard_t(df=4, size=T) / np.sqrt(2.0) * 0.35
    u0_mask = (rng.random(T) >= cfg.p0_atom).astype(float)
    u0_raw = rng.standard_t(df=5, size=T) / np.sqrt(5.0 / 3.0) * 0.55
    u0 = u0_mask * u0_raw

    rho_F, a_x, beta_F = cfg.rho_F, cfg.a_x, cfg.beta_F
    r1, r2 = cfg.r1, cfg.r2
    w1, w2 = cfg.w1_init, cfg.w2_init
    lr1, lr2 = cfg.lr1, cfg.lr2
    c1, c2 = cfg.c1, cfg.c2
    B_win = cfg.B_win
    grad2_buf: list[float] = []
    thresh2_buf: list[float] = []

    x_hist = np.zeros(T)
    p_hist = np.zeros(T)
    w1_hist = np.zeros(T)
    w2_hist = np.zeros(T)

    g_F = 0.0
    F_prev = 0.0
    p_prev = 0.0
    x_prev = 0.0
    y1 = 0.0
    y2 = 0.0
    has_prev_trade = False
    prev_y1 = prev_y2 = prev_u0 = prev_u1 = prev_u2 = 0.0
    prev_active_fee = False

    for t in range(T):
        g_F = rho_F * g_F + 0.55 * eps_F[t]
        dF = g_F
        F_t = F_prev + dF

        u1 = w1 * y1
        u2 = (w2 * y2) if population == "P_B" else 0.0
        Q_t = xi[t] + u0[t] + u1 + u2

        x_t = a_x * x_prev + sqrt_impact(Q_t, kappa=kappa) - beta_F * dF
        p_t = F_t + x_t
        dp_t = p_t - p_prev

        x_hist[t] = x_t
        p_hist[t] = p_t
        w1_hist[t] = w1
        w2_hist[t] = w2

        if has_prev_trade and t >= T_burn:
            u_net_prev = prev_u0 + prev_u1 + prev_u2

            grad1 = prev_y1 * dp_t - c1 * w1 * (prev_y1 ** 2)
            if prev_active_fee:
                if regime == "smooth_quad":
                    grad1 -= tau_q * prev_u1 * prev_y1
                elif regime == "net_l1":
                    if abs(u_net_prev) > 1e-12:
                        grad1 -= tau_1 * np.sign(u_net_prev) * prev_y1
                elif regime == "gross_l1":
                    if abs(prev_u1) > 1e-12:
                        grad1 -= tau_1 * np.sign(prev_u1) * prev_y1
            w1 = float(np.clip(w1 + lr1 * np.clip(grad1, -1.5, 1.5), 0.0, cfg.w1_max))

            if population == "P_B":
                gross_margin = prev_y2 * dp_t - c2 * w2 * (prev_y2 ** 2)
                fee_grad = 0.0
                kink_thresh = 0.0
                if prev_active_fee:
                    if regime == "smooth_quad":
                        fee_grad = tau_q * prev_u2 * prev_y2
                    elif regime == "net_l1":
                        if abs(u_net_prev) > 1e-12:
                            fee_grad = tau_1 * np.sign(u_net_prev) * prev_y2
                        else:
                            kink_thresh = tau_1 * abs(prev_y2)
                    elif regime == "gross_l1":
                        if w2 == 0.0:
                            kink_thresh = tau_1 * abs(prev_y2)
                        else:
                            fee_grad = tau_1 * np.sign(prev_u2) * prev_y2

                grad2_buf.append(float(np.clip(gross_margin - fee_grad, -1.0, 1.0)))
                thresh2_buf.append(kink_thresh)

                if len(grad2_buf) == B_win:
                    mean_g = float(np.mean(grad2_buf))
                    mean_th = float(np.mean(thresh2_buf))
                    grad2_buf.clear()
                    thresh2_buf.clear()
                    if w2 == 0.0:
                        if mean_g > mean_th:
                            w2 = float(np.clip(w2 + lr2 * B_win * (mean_g - mean_th), 0.0, cfg.w2_max))
                    else:
                        w2 = float(np.clip(w2 + lr2 * B_win * mean_g, 0.0, cfg.w2_max))

        has_prev_trade = True
        prev_y1 = y1
        prev_y2 = y2
        prev_u0 = u0[t]
        prev_u1 = u1
        prev_u2 = u2
        prev_active_fee = (t >= T_pre)

        y1 = r1 * y1 + (1.0 - r1) * dp_t
        y2 = r2 * y2 + (1.0 - r2) * dp_t
        F_prev = F_t
        p_prev = p_t
        x_prev = x_t

    pre = slice(T_burn, T_pre)
    post = slice(T_pre + cfg.post_offset, T)
    out = {
        "pre_var_x": float(np.var(x_hist[pre])),
        "post_var_x": float(np.var(x_hist[post])),
        "pre_w1": float(np.mean(w1_hist[pre])),
        "post_w1": float(np.mean(w1_hist[post])),
        "pre_w2": float(np.mean(w2_hist[pre])),
        "post_w2": float(np.mean(w2_hist[post])),
        "max_pre_w2": float(np.max(w2_hist[:T_pre])),
        "woke_post": bool(np.mean(w2_hist[post]) > cfg.wake_threshold),
    }
    if return_paths:
        out.update({"x": x_hist, "p": p_hist, "w1": w1_hist, "w2": w2_hist, "u0": u0})
    return out


def regime_summary(pa_runs: Sequence[dict], pb_runs: Sequence[dict]) -> dict:
    """Aggregate paired P_A / P_B runs into the benchmark table's statistics."""
    pre_gap = [abs(a["pre_var_x"] - b["pre_var_x"]) for a, b in zip(pa_runs, pb_runs)]
    post_gap = [abs(a["post_var_x"] - b["post_var_x"]) for a, b in zip(pa_runs, pb_runs)]
    ratio = [b["post_var_x"] / a["post_var_x"] for a, b in zip(pa_runs, pb_runs)]
    mpa = float(np.mean([a["post_var_x"] for a in pa_runs]))
    mpb = float(np.mean([b["post_var_x"] for b in pb_runs]))
    return {
        "pre_var_x_PA": float(np.mean([a["pre_var_x"] for a in pa_runs])),
        "pre_var_x_PB": float(np.mean([b["pre_var_x"] for b in pb_runs])),
        "max_pre_gap": float(np.max(pre_gap)),
        "max_pre_w2_PB": float(np.max([b["max_pre_w2"] for b in pb_runs])),
        "post_var_x_PA": mpa,
        "post_var_x_PB": mpb,
        "mean_post_cert_gap": float(np.mean(post_gap)),
        "mean_var_ratio_PB_over_PA": float(np.mean(ratio)),
        "overshoot_pct": float(100.0 * (mpb / mpa - 1.0)),
        "post_w1_PA": float(np.mean([a["post_w1"] for a in pa_runs])),
        "post_w1_PB": float(np.mean([b["post_w1"] for b in pb_runs])),
        "pre_w2_PB": float(np.mean([b["pre_w2"] for b in pb_runs])),
        "post_w2_PB": float(np.mean([b["post_w2"] for b in pb_runs])),
        "wake_rate_PB": float(np.mean([b["woke_post"] for b in pb_runs])),
    }


def run_benchmark(seeds: Iterable[int] = range(40), regimes: Sequence[str] = REGIMES,
                  config: BenchmarkConfig | None = None, **overrides) -> dict:
    """Variance gaps and awakening shares by fee regime over paired seeds.

    Defaults (40 seeds, paper parameters) correspond to the paper's Section 6.4 table.
    """
    seeds = list(seeds)
    out = {}
    for reg in regimes:
        pa = [simulate_market(reg, "P_A", s, config, **overrides) for s in seeds]
        pb = [simulate_market(reg, "P_B", s, config, **overrides) for s in seeds]
        out[reg] = regime_summary(pa, pb)
    return out


def atom_sweep(p0_values: Sequence[float] = (0.0, 0.25, 0.50, 0.75, 1.0),
               seeds: Iterable[int] = range(24), regime: str = "net_l1",
               config: BenchmarkConfig | None = None) -> list[dict]:
    """Awakening and certifiability gap as the background zero-atom mass varies."""
    seeds = list(seeds)
    rows = []
    for p0 in p0_values:
        pa = [simulate_market(regime, "P_A", s, config, p0_atom=p0) for s in seeds]
        pb = [simulate_market(regime, "P_B", s, config, p0_atom=p0) for s in seeds]
        rows.append({
            "p0": float(p0),
            "post_w1_PA": float(np.mean([a["post_w1"] for a in pa])),
            "post_w2_PB": float(np.mean([b["post_w2"] for b in pb])),
            "wake_rate_PB": float(np.mean([b["woke_post"] for b in pb])),
            "cert_gap": float(np.mean([abs(a["post_var_x"] - b["post_var_x"]) for a, b in zip(pa, pb)])),
        })
    return rows
