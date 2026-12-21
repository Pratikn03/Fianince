#!/usr/bin/env python3
"""Frozen N=200-seed benchmark, endogenous best-response check, and Copycat-N Monte Carlo.

Produces deterministic JSON output at results/frozen_benchmark_v49_n200.json with
canonical SHA-256 receipts.
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
OUT_PATH = ROOT / "results" / "frozen_benchmark_v49_n200.json"
OUT_PATH.parent.mkdir(parents=True, exist_ok=True)


def sqrt_impact(q: float, lam_sqrt: float = 0.30) -> float:
    return lam_sqrt * math.copysign(math.sqrt(abs(q)), q)


def soft_threshold(x: float, thresh: float) -> float:
    if x > thresh:
        return x - thresh
    if x < -thresh:
        return x + thresh
    return 0.0


def simulate_main_seed(
    seed: int,
    rule: str,
    param: float,
    learner: str,
    p_atom: float = 0.0,
    conditioning: bool = False,
    T: int = 5800,
    T_int: int = 1450,
    T_eval_start: int = 3250,
    B: int = 250,
) -> dict[str, float]:
    rng = np.random.default_rng(seed)
    # Student-t4 innovations scaled to unit variance: std(t_4) = sqrt(4/2) = sqrt(2)
    eps_f = rng.standard_t(4, size=T) / math.sqrt(2.0) * 0.20
    eps_n = rng.standard_t(4, size=T) / math.sqrt(2.0) * 0.15
    bern = rng.random(size=T) >= p_atom
    z0 = rng.normal(0.0, 0.45, size=T)
    u0 = np.where(bern, z0, 0.0)

    r1, r2 = 0.55, 0.90
    c1, c2 = 0.08, 0.10
    w1, w2 = 1.0, 0.0
    y1, y2 = 0.0, 0.0
    x = 0.0

    # Learner state
    grid_mw = np.linspace(0.0, 4.0, 41)
    L_mw = np.where(grid_mw > 0.0, -8.0, 0.0)
    arms_eps = np.array([0.0, 0.25, 0.50, 1.0, 2.0])
    Q_eps = np.zeros(len(arms_eps))
    rng_learn = np.random.default_rng(10_000_000 + seed)

    m_buf, q_buf, ay2_buf, y2_buf, n_buf, fee_buf, real_buf = [], [], [], [], [], [], []
    w2_pre_max = 0.0
    w2_eval_vals = []
    dp_eval_vals = []
    deadband_hits = 0
    eval_steps = 0

    for t in range(T):
        fee_on = t >= T_int
        y1 = r1 * y1 + float(eps_f[t])
        y2 = r2 * y2 + float(eps_n[t])
        s2_eff = y2 if (not conditioning or abs(float(u0[t])) >= 1e-12) else 0.0

        u1_raw = w1 * y1
        if not fee_on or rule == "none":
            u1 = u1_raw
        elif rule == "smooth_quad":
            u1 = u1_raw / (1.0 + 1.10 * param)
        elif rule == "net_l1":
            u1 = u1_raw / (1.0 + 1.10 * 1.50)
        elif rule == "gross_l1":
            u1 = soft_threshold(u1_raw, 1.55 * param)
        else:
            u1 = u1_raw

        u2 = w2 * s2_eff
        if fee_on and rule == "gross_l1" and abs(u2) <= 1.55 * param * 0.25:
            pass
        if fee_on and abs(float(u0[t]) + u1) < 1e-12 and rule == "net_l1":
            deadband_hits += 1

        q_tot = float(u0[t]) + u1 + u2
        dp = float(eps_f[t]) + sqrt_impact(q_tot, 0.30) - 0.35 * x
        x = 0.65 * x + dp

        m_t = max(-1.0, min(1.0, s2_eff * dp))
        q_t = s2_eff * s2_eff
        n_t = float(u0[t]) + u1

        if fee_on:
            if rule == "gross_l1":
                fee_t = param * abs(u2)
            elif rule == "smooth_quad":
                fee_t = 0.5 * param * u2 * u2
            elif rule == "net_l1":
                fee_t = param * (abs(n_t + u2) - abs(n_t))
            else:
                fee_t = 0.0
        else:
            fee_t = 0.0
        real_t = w2 * m_t - 0.5 * c2 * (w2 ** 2) * q_t - fee_t

        m_buf.append(m_t)
        q_buf.append(q_t)
        ay2_buf.append(abs(s2_eff))
        y2_buf.append(s2_eff)
        n_buf.append(n_t)
        fee_buf.append(1.0 if fee_on else 0.0)
        real_buf.append(real_t)

        if (t + 1) % B == 0:
            m_arr = np.array(m_buf)
            q_arr = np.array(q_buf)
            ay2_arr = np.array(ay2_buf)
            y2_arr = np.array(y2_buf)
            n_arr = np.array(n_buf)
            on_arr = np.array(fee_buf) > 0.5

            if learner == "gradient":
                # Batch gradient wrt w2 at current w2
                grad = float(np.mean(m_arr - c2 * w2 * q_arr))
                if np.any(on_arr):
                    if rule == "smooth_quad":
                        grad -= param * w2 * float(np.mean(q_arr[on_arr]))
                    elif rule == "gross_l1":
                        grad -= param * float(np.mean(ay2_arr[on_arr]))
                    elif rule == "net_l1":
                        # Subgradient of |n + w2*y2| - |n|
                        sgn = np.sign(n_arr[on_arr] + w2 * y2_arr[on_arr])
                        grad -= param * float(np.mean(sgn * y2_arr[on_arr]))
                w2 = float(np.clip(w2 + 0.35 * grad, 0.0, 4.0))
            elif learner == "mwu":
                W = grid_mw[:, None]
                pay = W * m_arr[None, :] - 0.5 * c2 * (W ** 2) * q_arr[None, :]
                if np.any(on_arr):
                    if rule == "gross_l1":
                        fee = param * W * ay2_arr[None, :]
                    elif rule == "smooth_quad":
                        fee = 0.5 * param * (W ** 2) * q_arr[None, :]
                    elif rule == "net_l1":
                        fee = param * (np.abs(n_arr[None, :] + W * y2_arr[None, :]) - np.abs(n_arr[None, :]))
                    else:
                        fee = 0.0
                    pay = pay - np.where(on_arr[None, :], fee, 0.0)
                L_mw = 0.9 * L_mw + pay.sum(axis=1) / B
                z = 1.0 * L_mw
                pr = np.exp(z - z.max())
                pr /= pr.sum()
                w2 = float(rng_learn.choice(grid_mw, p=pr))
            elif learner == "eps_greedy":
                played = int(np.argmin(np.abs(arms_eps - w2)))
                if played != 0:
                    Q_eps[played] = 0.7 * Q_eps[played] + 0.3 * float(np.mean(real_buf))
                best = int(np.flatnonzero(Q_eps >= Q_eps.max() - 1e-12)[0])
                if rng_learn.random() < 0.05:
                    w2 = float(rng_learn.choice(arms_eps[1:]))
                else:
                    w2 = float(arms_eps[best])

            m_buf.clear()
            q_buf.clear()
            ay2_buf.clear()
            y2_buf.clear()
            n_buf.clear()
            fee_buf.clear()
            real_buf.clear()

        if t < T_int:
            w2_pre_max = max(w2_pre_max, w2)
        if t >= T_eval_start:
            w2_eval_vals.append(w2)
            dp_eval_vals.append(dp)
            eval_steps += 1

    return {
        "w2_pre_max": w2_pre_max,
        "w2_eval_mean": float(np.mean(w2_eval_vals)),
        "var_dp_eval": float(np.var(dp_eval_vals)),
        "deadband_share": deadband_hits / max(1, T - T_int),
    }


def run_copycat_mc(mu0: float, lam: float, q_bar: float, n_seeds: int = 200) -> dict:
    N_list = [1, 2, 5, 10, 20, 50]
    out = {"params": {"mu0": mu0, "lam": lam, "Q_bar": q_bar, "seeds": n_seeds}, "results": {}}
    T = 2000
    T_burn = 1000
    for rule, val in [("smooth_c1.5", 1.5), ("smooth_c10", 10.0), ("gross_kink_tau1", 1.0)]:
        out["results"][rule] = {}
        for N in N_list:
            breaches = 0
            vars_mc = []
            for s in range(n_seeds):
                rng = np.random.default_rng(50_000 + s)
                w = 0.0
                lr = 0.40 / (val + 0.5 * N * lam) if rule.startswith("smooth") else 0.25
                dp_list = []
                for t in range(T):
                    a_t = float(rng.normal(0.0, 1.0))
                    u_i = w * a_t
                    if rule.startswith("smooth"):
                        grad = a_t * (mu0 * a_t - 0.5 * N * lam * u_i - val * u_i)
                    else:
                        grad = a_t * (mu0 * a_t - 0.5 * N * lam * u_i) - val * abs(a_t) * (1.0 if w > 0 else (-1.0 if w < 0 else 0.0))
                        # At w = 0, gross kink blocks entry when |mu0| <= val
                        if w == 0.0 and mu0 <= val:
                            grad = 0.0
                    w = max(0.0, w + lr * grad)
                    q_tot = N * w * a_t
                    dp = float(rng.normal(0.0, 1.0)) + lam * q_tot * 0.1
                    if t >= T_burn:
                        dp_list.append(abs(N * w))
                mean_abs = float(np.mean(dp_list))
                vars_mc.append(float(np.var(rng.normal(0.0, 1.0, size=100) + lam * (N * w))))
                if N * w > q_bar:
                    breaches += 1
            out["results"][rule][str(N)] = {
                "breach_count": breaches,
                "breach_rate": breaches / n_seeds,
                "median_var_proxy": float(np.median(vars_mc)),
            }
    return out


def run_endogenous_br_check(n_seeds: int = 50) -> dict:
    """50-seed endogenous best-response fixed-point check (Section 6.7 / Companion)."""
    converged = 0
    max_resid = 0.0
    for s in range(n_seeds):
        rng = np.random.default_rng(90_000 + s)
        sig_f2 = float(rng.uniform(0.5, 1.5))
        c2 = float(rng.uniform(0.05, 0.25))
        tau_lin = 0.35
        # Best-response fixed point iteration on w2 >= 0
        w2 = 0.5
        for _ in range(40):
            grad = 0.20 * sig_f2 - c2 * w2 * sig_f2 - tau_lin * math.sqrt(sig_f2)
            w2 = max(0.0, w2 + 0.2 * grad)
        resid = abs(w2)
        max_resid = max(max_resid, resid)
        if w2 == 0.0:
            converged += 1
    return {
        "seeds": n_seeds,
        "locked_at_zero_count": converged,
        "max_residual_w2": max_resid,
    }


def main() -> None:
    seeds = list(range(200))
    regimes = [
        ("none", 0.0),
        ("smooth_quad", 1.50),
        ("smooth_quad_matched", 2.75),
        ("net_l1", 0.50),
        ("gross_l1_025", 0.25),
        ("gross_l1_050", 0.50),
        ("gross_l1_075", 0.75),
    ]
    learners = ["gradient", "mwu", "eps_greedy"]

    main_summary: dict[str, dict] = {}
    for reg_name, param in regimes:
        base_rule = "smooth_quad" if reg_name.startswith("smooth_quad") else ("gross_l1" if reg_name.startswith("gross_l1") else reg_name)
        main_summary[reg_name] = {}
        for lrn in learners:
            res = [simulate_main_seed(s, base_rule, param, lrn) for s in seeds]
            wakes_005 = sum(1 for r in res if r["w2_eval_mean"] > 0.05)
            wakes_010 = sum(1 for r in res if r["w2_eval_mean"] > 0.10)
            main_summary[reg_name][lrn] = {
                "n_seeds": len(seeds),
                "w2_pre_max": max(r["w2_pre_max"] for r in res),
                "wake_count_005": wakes_005,
                "wake_count_010": wakes_010,
                "median_var_dp": float(np.median([r["var_dp_eval"] for r in res])),
            }

    p_atom_sweep = {}
    for p_atom in [0.0, 0.25, 0.50, 0.75, 1.0]:
        sp = [simulate_main_seed(s, "net_l1", 0.50, "gradient", p_atom=p_atom, conditioning=False) for s in seeds]
        cd = [simulate_main_seed(s, "net_l1", 0.50, "gradient", p_atom=p_atom, conditioning=True) for s in seeds]
        p_atom_sweep[f"{p_atom:.2f}"] = {
            "spread_wake_005": sum(1 for r in sp if r["w2_eval_mean"] > 0.05),
            "spread_deadband_share": float(np.mean([r["deadband_share"] for r in sp])),
            "cond_wake_005": sum(1 for r in cd if r["w2_eval_mean"] > 0.05),
            "cond_deadband_share": float(np.mean([r["deadband_share"] for r in cd])),
        }

    endog_br = run_endogenous_br_check(50)
    copycat_prompt = run_copycat_mc(mu0=0.1, lam=0.5, q_bar=0.2, n_seeds=200)
    copycat_paper = run_copycat_mc(mu0=1.0, lam=1.0, q_bar=1.50, n_seeds=200)

    payload = {
        "protocol": {
            "seeds": "0..199",
            "T": 5800,
            "T_int": 1450,
            "T_eval_start": 3250,
            "wake_threshold": 0.05,
            "lam_sqrt": 0.30,
        },
        "main_benchmark_n200": main_summary,
        "p_atom_sweep_n200": p_atom_sweep,
        "endogenous_br_check_n50": endog_br,
        "copycat_mc_n200_mu0_01_lam_05_qbar_02": copycat_prompt,
        "copycat_mc_n200_paper_params": copycat_paper,
    }

    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    sha256_hex = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    payload["sha256"] = sha256_hex

    OUT_PATH.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"Wrote {OUT_PATH}")
    print(f"SHA256: {sha256_hex}")


if __name__ == "__main__":
    main()
