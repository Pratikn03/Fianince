#!/usr/bin/env python3
"""POST HOC robustness checks of the frontier benchmark (Main Table tab:mf_frontier_bench).

Run on 19 Dec 2026, AFTER the original benchmark results were known. Nothing here is a registered
test. The market dynamics are a verbatim copy of simulate_market() in
v38_empirical_staging/scripts/run_frontier_benchmark.py (same seeds 0..39, same T, T_burn, T_pre,
kappa, tau_q, c1, c2, r1, r2, lr1, lr2, Huber clips, batch window B=250). The only additions are
(i) instrumentation (per-batch slow-sleeve margin and kink threshold, effective g-bar) and
(ii) alternative, non-gradient update rules for the slow sleeve w2 (fast sleeve unchanged).

Output: results/posthoc_robustness/posthoc_benchmark.json
"""
import json, os, sys, time
from pathlib import Path
import numpy as np
from scipy import stats

ROOT = Path(os.environ.get("POSTHOC_ROOT", Path(__file__).resolve().parents[2]))  # replication package root (read only)
OUT = Path(os.environ.get("POSTHOC_OUT", ROOT / "results" / "posthoc_robustness"))
OUT.mkdir(parents=True, exist_ok=True)


def sqrt_impact(q, kappa=0.85):
    return kappa * np.sign(q) * np.sqrt(abs(q))


# ---------------------------------------------------------------------------------------------
# Non-gradient slow-sleeve learners. All act once per batch of B=250 periods (same cadence as the
# original batch-averaged gradient rule), start at w2 = 0, and are restricted to w2 in [0, 4]
# (same box as the original). "Full information" learners evaluate, at price-taking, the batch
# counterfactual payoff of every candidate exposure w:
#   Pi_b(w) = sum_t [ w*m_t - (c2/2) w^2 q_t - fee_t(w) ],
#   m_t = clip(y2_{t-1} dp_t, -1, 1) (the original Huber clip, applied to the margin), q_t = y2_{t-1}^2,
#   fee_t(w) = 0 before T_pre; after: gross_l1: tau_1 w |y2|; smooth_quad: (tau_q/2) w^2 y2^2;
#   net_l1: tau_1 (|n_t + w y2| - |n_t|) with n_t = u0 + u1 (sleeve 2's incremental share of the
#   firm-netted fee); none: 0.
# ---------------------------------------------------------------------------------------------
GRID_MW = np.round(np.linspace(0.0, 4.0, 41), 10)       # 0, 0.1, ..., 4.0
ARMS_EPS = np.array([0.0, 0.25, 0.5, 1.0, 2.0])


def batch_payoff(W, m, q, ay2, y2, n, fee_on, regime, c2, tau_1, tau_q):
    W = np.asarray(W, float)[:, None]
    pay = W * m[None, :] - 0.5 * c2 * W ** 2 * q[None, :]
    fee = np.zeros_like(pay)
    on = fee_on[None, :]
    if regime == "gross_l1":
        fee = tau_1 * W * ay2[None, :]
    elif regime == "smooth_quad":
        fee = 0.5 * tau_q * W ** 2 * q[None, :]
    elif regime == "net_l1":
        fee = tau_1 * (np.abs(n[None, :] + W * y2[None, :]) - np.abs(n[None, :]))
    pay = pay - np.where(on, fee, 0.0)
    return pay.sum(axis=1)


class SlowLearner:
    def __init__(self, kind, seed, params):
        self.kind = kind
        self.p = params
        self.rng = np.random.default_rng(10_000_000 + seed)  # separate stream: market shocks unchanged
        if kind in ("mw", "leader"):
            self.L = np.where(GRID_MW > 0, -params.get("prior", 8.0), 0.0)
        if kind == "eps_greedy":
            self.Q = np.zeros(len(ARMS_EPS))
            self.greedy = 0.0
        self.greedy_w = 0.0

    def update(self, w2, buf, regime, c2, tau_1, tau_q):
        m, q, ay2, y2, n, fee_on, real = (np.array(buf[k]) for k in ("m", "q", "ay2", "y2", "n", "fee_on", "real"))
        if self.kind in ("mw", "leader"):
            Pi = batch_payoff(GRID_MW, m, q, ay2, y2, n, fee_on, regime, c2, tau_1, tau_q)
            self.L = self.p.get("lam", 0.9) * self.L + Pi
            if self.kind == "leader":
                best = np.flatnonzero(self.L >= self.L.max() - 1e-12)[0]   # ties -> smallest exposure
                self.greedy_w = float(GRID_MW[best])
                return self.greedy_w
            z = self.p.get("eta", 1.0) * self.L
            pr = np.exp(z - z.max()); pr /= pr.sum()
            self.greedy_w = float(GRID_MW[np.argmax(pr)])
            return float(self.rng.choice(GRID_MW, p=pr))
        if self.kind == "finite_step":
            d = self.p.get("step", 0.25)
            cand = np.array([max(w2 - d, 0.0), w2, min(w2 + d, 4.0)])
            Pi = batch_payoff(cand, m, q, ay2, y2, n, fee_on, regime, c2, tau_1, tau_q)
            best = int(np.argmax(Pi))
            if Pi[best] <= Pi[1] + 1e-12:
                best = 1                                   # move only on a strict improvement
            self.greedy_w = float(cand[best])
            return self.greedy_w
        if self.kind == "eps_greedy":
            # bandit feedback: realized per-period P&L of the arm actually played in this batch
            played = int(np.argmin(np.abs(ARMS_EPS - w2)))
            if played != 0:
                a = self.p.get("alpha", 0.3)
                self.Q[played] = (1 - a) * self.Q[played] + a * float(np.mean(real))
            best = np.flatnonzero(self.Q >= self.Q.max() - 1e-12)[0]
            self.greedy_w = float(ARMS_EPS[best])
            if self.rng.random() < self.p.get("eps", 0.1):
                return float(self.rng.choice(ARMS_EPS[1:]))
            return self.greedy_w
        raise ValueError(self.kind)


def simulate_market(regime, population, seed, T=5800, T_burn=200, T_pre=1450, p0_atom=0.0,
                    tau_q=0.28, tau_1=0.45, kappa=0.85, learner="gradient", lparams=None,
                    instrument=False):
    """Verbatim copy of the original dynamics; learner != 'gradient' replaces only the w2 update."""
    rng = np.random.default_rng(seed)
    eps_F = rng.standard_t(df=4, size=T) / np.sqrt(2.0)
    xi = rng.standard_t(df=4, size=T) / np.sqrt(2.0) * 0.35
    u0_mask = (rng.random(T) >= p0_atom).astype(float)
    u0_raw = rng.standard_t(df=5, size=T) / np.sqrt(5.0 / 3.0) * 0.55
    u0 = u0_mask * u0_raw

    rho_F = 0.72; a_x = 0.25; beta_F = 0.65; r1, r2 = 0.15, 0.85
    w1 = 2.85; w2 = 0.00; lr1 = 0.010; lr2 = 0.025; c1, c2 = 0.012, 0.005
    B_win = 250
    grad2_buf = []; thresh2_buf = []
    x_hist = np.zeros(T); w1_hist = np.zeros(T); w2_hist = np.zeros(T); dp_hist = np.zeros(T)
    g_F = 0.0; F_prev = 0.0; p_prev = 0.0; x_prev = 0.0; y1 = 0.0; y2 = 0.0
    has_prev_trade = False
    prev_y1 = prev_y2 = prev_u0 = prev_u1 = prev_u2 = 0.0
    prev_active_fee = False

    L = None
    if learner != "gradient" and population == "P_B":
        L = SlowLearner(learner, seed, lparams or {})
    lbuf = {k: [] for k in ("m", "q", "ay2", "y2", "n", "fee_on", "real")}
    greedy_hist = np.zeros(T)
    # instrumentation: per-period slow-sleeve quantities at the current w2 (for effective g-bar)
    inst = {"t": [], "m_clip": [], "m_raw": [], "ay2": [], "fee_on": [], "w2": []}
    batches = []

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
        x_hist[t] = x_t; w1_hist[t] = w1; w2_hist[t] = w2; dp_hist[t] = dp_t
        greedy_hist[t] = (L.greedy_w if L is not None else w2)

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
            w1 = float(np.clip(w1 + lr1 * np.clip(grad1, -1.5, 1.5), 0.0, 3.2))

            if instrument:
                inst["t"].append(t); inst["m_clip"].append(float(np.clip(prev_y2 * dp_t, -1.0, 1.0)))
                inst["m_raw"].append(prev_y2 * dp_t); inst["ay2"].append(abs(prev_y2))
                inst["fee_on"].append(prev_active_fee); inst["w2"].append(w2)

            if population == "P_B" and L is None:
                gross_margin = prev_y2 * dp_t - c2 * w2 * (prev_y2 ** 2)
                fee_grad = 0.0; kink_thresh = 0.0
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
                    mean_g = float(np.mean(grad2_buf)); mean_th = float(np.mean(thresh2_buf))
                    if instrument:
                        batches.append({"t_end": t, "w2_before": w2, "mean_g": mean_g, "mean_th": mean_th})
                    grad2_buf.clear(); thresh2_buf.clear()
                    if w2 == 0.0:
                        if mean_g > mean_th:
                            w2 = float(np.clip(w2 + lr2 * B_win * (mean_g - mean_th), 0.0, 4.0))
                    else:
                        w2 = float(np.clip(w2 + lr2 * B_win * mean_g, 0.0, 4.0))
            elif population == "P_B" and L is not None:
                fee_on = prev_active_fee
                real = prev_u2 * dp_t - 0.5 * c2 * prev_u2 ** 2
                if fee_on:
                    if regime == "gross_l1":
                        real -= tau_1 * abs(prev_u2)
                    elif regime == "smooth_quad":
                        real -= 0.5 * tau_q * prev_u2 ** 2
                    elif regime == "net_l1":
                        real -= tau_1 * (abs(u_net_prev) - abs(u_net_prev - prev_u2))
                lbuf["m"].append(float(np.clip(prev_y2 * dp_t, -1.0, 1.0))); lbuf["q"].append(prev_y2 ** 2)
                lbuf["ay2"].append(abs(prev_y2)); lbuf["y2"].append(prev_y2)
                lbuf["n"].append(prev_u0 + prev_u1); lbuf["fee_on"].append(fee_on); lbuf["real"].append(real)
                if len(lbuf["m"]) == B_win:
                    w2 = L.update(w2, lbuf, regime, c2, tau_1, tau_q)
                    for k in lbuf: lbuf[k].clear()

        has_prev_trade = True
        prev_y1 = y1; prev_y2 = y2; prev_u0 = u0[t]; prev_u1 = u1; prev_u2 = u2
        prev_active_fee = (t >= T_pre)
        y1 = r1 * y1 + (1.0 - r1) * dp_t
        y2 = r2 * y2 + (1.0 - r2) * dp_t
        F_prev = F_t; p_prev = p_t; x_prev = x_t

    pre = slice(T_burn, T_pre); post = slice(T_pre + 1800, T)
    res = {
        "pre_var_x": float(np.var(x_hist[pre])), "post_var_x": float(np.var(x_hist[post])),
        "pre_w1": float(np.mean(w1_hist[pre])), "post_w1": float(np.mean(w1_hist[post])),
        "pre_w2": float(np.mean(w2_hist[pre])), "post_w2": float(np.mean(w2_hist[post])),
        "max_pre_w2": float(np.max(w2_hist[:T_pre])),
        "woke_post": bool(np.mean(w2_hist[post]) > 0.05),
        "ever_w2_pos_after_fee": bool(np.any(w2_hist[T_pre:] > 0)),
        "post_greedy_w2": float(np.mean(greedy_hist[post])),
        "woke_post_greedy": bool(np.mean(greedy_hist[post]) > 0.05),
        "post_sd_dp": float(np.std(dp_hist[post])),
    }
    if instrument:
        tt = np.array(inst["t"]); fo = np.array(inst["fee_on"]); w2a = np.array(inst["w2"])
        sel = (tt >= T_pre + 1800) & (w2a == 0.0)
        selall = fo & (w2a == 0.0)
        for nm, s in (("post", sel), ("fee", selall)):
            if s.sum() > 0:
                mc = np.array(inst["m_clip"])[s]; mr = np.array(inst["m_raw"])[s]; ay = np.array(inst["ay2"])[s]
                res[f"gbar_clip_{nm}"] = float(mc.mean() / ay.mean())
                res[f"gbar_raw_{nm}"] = float(mr.mean() / ay.mean())
                res[f"n_{nm}"] = int(s.sum())
        res["batches"] = batches
        # batch-level wake threshold: largest batch ratio mean_g / (mean_th / tau_1) while w2 == 0 and fee on
        rb = [b["mean_g"] / (b["mean_th"] / tau_1) for b in batches if b["w2_before"] == 0.0 and b["mean_th"] > 0]
        res["max_batch_ratio_fee_w2zero"] = float(max(rb)) if rb else None
    return res


def cp_interval(k, n, alpha=0.05):
    lo = 0.0 if k == 0 else stats.beta.ppf(alpha / 2, k, n - k + 1)
    hi = 1.0 if k == n else stats.beta.ppf(1 - alpha / 2, k + 1, n - k)
    return [float(lo), float(hi)]


def summarize(pa, pb):
    pre_gap = [abs(a["pre_var_x"] - b["pre_var_x"]) for a, b in zip(pa, pb)]
    post_gap = [abs(a["post_var_x"] - b["post_var_x"]) for a, b in zip(pa, pb)]
    k = int(sum(b["woke_post"] for b in pb)); n = len(pb)
    kg = int(sum(b["woke_post_greedy"] for b in pb))
    ke = int(sum(b["ever_w2_pos_after_fee"] for b in pb))
    mA = np.mean([a["post_var_x"] for a in pa]); mB = np.mean([b["post_var_x"] for b in pb])
    return {
        "n_seeds": n,
        "post_var_x_PA": float(mA), "post_var_x_PB": float(mB),
        "mean_post_cert_gap": float(np.mean(post_gap)), "max_pre_gap": float(np.max(pre_gap)),
        "mean_pre_gap": float(np.mean(pre_gap)),
        "overshoot_pct": float(100 * (mB / mA - 1)),
        "pre_w2_PB": float(np.mean([b["pre_w2"] for b in pb])),
        "max_pre_w2_PB": float(np.max([b["max_pre_w2"] for b in pb])),
        "post_w2_PB": float(np.mean([b["post_w2"] for b in pb])),
        "post_greedy_w2_PB": float(np.mean([b["post_greedy_w2"] for b in pb])),
        "wake_count": k, "wake_rate": k / n, "wake_cp95": cp_interval(k, n),
        "wake_count_greedy": kg, "wake_cp95_greedy": cp_interval(kg, n),
        "ever_positive_after_fee_count": ke,
    }


def main():
    t0 = time.time()
    R = {"note": "POST HOC; run after the original benchmark results were known; not registered.",
         "settings": {"seeds": "0..39 (main); 0..199 (extension for sign test only)", "T": 5800, "T_burn": 200,
                      "T_pre": 1450, "post_window": [3250, 5800], "kappa": 0.85, "tau_q": 0.28,
                      "wake_rule": "mean w2 on post window > 0.05 (original rule)"}}
    seeds = list(range(40))

    # 0. reproduction check of the published Table (gradient learner, all four regimes)
    rep = {}
    for reg in ["none", "smooth_quad", "net_l1", "gross_l1"]:
        pa = [simulate_market(reg, "P_A", s) for s in seeds]
        pb = [simulate_market(reg, "P_B", s) for s in seeds]
        rep[reg] = summarize(pa, pb)
        if reg == "net_l1":
            d = np.array([b["post_var_x"] - a["post_var_x"] for a, b in zip(pa, pb)])
            npos, nneg = int((d > 0).sum()), int((d < 0).sum())
            R["net_l1_paired_40"] = {
                "diff_PB_minus_PA": d.tolist(), "n_pos": npos, "n_neg": nneg, "n_zero": int((d == 0).sum()),
                "mean_diff": float(d.mean()), "sd_diff": float(d.std(ddof=1)), "mean_abs_diff": float(np.abs(d).mean()),
                "sign_test_two_sided_p": float(stats.binomtest(npos, npos + nneg, 0.5).pvalue),
                "sign_test_one_sided_p_greater": float(stats.binomtest(npos, npos + nneg, 0.5, alternative="greater").pvalue),
                "paired_t": {"t": float(stats.ttest_1samp(d, 0).statistic), "p_two_sided": float(stats.ttest_1samp(d, 0).pvalue),
                             "ci95_mean_diff": [float(d.mean() - stats.t.ppf(0.975, len(d) - 1) * d.std(ddof=1) / np.sqrt(len(d))),
                                                float(d.mean() + stats.t.ppf(0.975, len(d) - 1) * d.std(ddof=1) / np.sqrt(len(d)))]},
                "wilcoxon_signed_rank": {"stat": float(stats.wilcoxon(d).statistic), "p_two_sided": float(stats.wilcoxon(d).pvalue)},
                "ratio_mean_PB_over_PA_minus1_pct": float(100 * (np.mean([b["post_var_x"] for b in pb]) / np.mean([a["post_var_x"] for a in pa]) - 1)),
            }
            # same tests on per-seed log ratio (scale-free)
            lr = np.log(np.array([b["post_var_x"] for b in pb]) / np.array([a["post_var_x"] for a in pa]))
            R["net_l1_paired_40"]["log_ratio"] = {"mean": float(lr.mean()), "t_p_two_sided": float(stats.ttest_1samp(lr, 0).pvalue),
                                                   "wilcoxon_p_two_sided": float(stats.wilcoxon(lr).pvalue)}
    R["reproduction_gradient_40"] = rep
    print("reproduction done", round(time.time() - t0, 1), flush=True)

    # 0b. extension: net_l1 sign/paired tests on 200 seeds (0..199), seeds 0..39 included
    s200 = list(range(200))
    pa = [simulate_market("net_l1", "P_A", s) for s in s200]
    pb = [simulate_market("net_l1", "P_B", s) for s in s200]
    d = np.array([b["post_var_x"] - a["post_var_x"] for a, b in zip(pa, pb)])
    npos = int((d > 0).sum()); nneg = int((d < 0).sum())
    R["net_l1_paired_200_extension"] = {
        "n_pos": npos, "n_neg": nneg, "mean_diff": float(d.mean()), "sd_diff": float(d.std(ddof=1)),
        "sign_test_two_sided_p": float(stats.binomtest(npos, npos + nneg, 0.5).pvalue),
        "paired_t_p_two_sided": float(stats.ttest_1samp(d, 0).pvalue), "paired_t": float(stats.ttest_1samp(d, 0).statistic),
        "wilcoxon_p_two_sided": float(stats.wilcoxon(d).pvalue),
        "overshoot_pct": float(100 * (np.mean([b["post_var_x"] for b in pb]) / np.mean([a["post_var_x"] for a in pa]) - 1)),
        "wake_count": int(sum(b["woke_post"] for b in pb)),
    }
    print("200-seed extension done", round(time.time() - t0, 1), flush=True)

    # 1. effective g-bar under gross_l1 as a function of tau (P_A path == P_B path while w2 == 0)
    tau_grid = [0.0, 0.005, 0.01, 0.02, 0.03, 0.04, 0.05, 0.06, 0.08, 0.10, 0.125, 0.15, 0.20, 0.30, 0.45]
    gb = {}
    for tau in tau_grid:
        pa = [simulate_market("gross_l1", "P_A", s, tau_1=tau, instrument=True) for s in seeds]
        pb = [simulate_market("gross_l1", "P_B", s, tau_1=tau, instrument=True) for s in seeds]
        S = summarize(pa, pb)
        S["gbar_clip_post_PA_mean"] = float(np.mean([a["gbar_clip_post"] for a in pa]))
        S["gbar_clip_post_PA_sd"] = float(np.std([a["gbar_clip_post"] for a in pa], ddof=1))
        S["gbar_raw_post_PA_mean"] = float(np.mean([a["gbar_raw_post"] for a in pa]))
        S["gbar_clip_fee_PA_mean"] = float(np.mean([a["gbar_clip_fee"] for a in pa]))
        S["gbar_clip_post_PA_max"] = float(np.max([a["gbar_clip_post"] for a in pa]))
        mbr = [b["max_batch_ratio_fee_w2zero"] for b in pb if b["max_batch_ratio_fee_w2zero"] is not None]
        S["max_batch_ratio_PB_median"] = float(np.median(mbr)) if mbr else None
        S["max_batch_ratio_PB_max"] = float(np.max(mbr)) if mbr else None
        S["post_sd_dp_PA_mean"] = float(np.mean([a["post_sd_dp"] for a in pa]))
        S["post_w1_PA"] = float(np.mean([a["post_w1"] for a in pa]))
        gb[str(tau)] = S
        print("gross tau", tau, S["wake_count"], S["wake_cp95"], round(S["gbar_clip_post_PA_mean"], 5), S["max_batch_ratio_PB_max"], flush=True)
    R["gross_l1_tau_sweep_gradient"] = gb
    # no-fee and net_l1 effective gbar at tau=0.45 for reference
    for reg in ["none", "net_l1", "smooth_quad"]:
        pa = [simulate_market(reg, "P_A", s, instrument=True) for s in seeds]
        R.setdefault("gbar_reference_PA", {})[reg] = {
            "gbar_clip_post_mean": float(np.mean([a["gbar_clip_post"] for a in pa])),
            "gbar_raw_post_mean": float(np.mean([a["gbar_raw_post"] for a in pa])),
            "post_sd_dp_mean": float(np.mean([a["post_sd_dp"] for a in pa])),
            "pre_gbar_note": "post window, w2=0 path (P_A)"}
    print("gbar sweep done", round(time.time() - t0, 1), flush=True)

    # 2. non-gradient learners under the same four rules (tau_1=0.45, tau_q=0.28) and the gross sweep
    learners = {"mw": {"eta": 1.0, "lam": 0.9, "prior": 8.0}, "leader": {"lam": 0.9, "prior": 8.0},
                "finite_step": {"step": 0.25}, "eps_greedy": {"eps": 0.1, "alpha": 0.3}}
    R["learner_params"] = {k: v for k, v in learners.items()}
    R["learner_params"]["grids"] = {"mw_leader_grid": GRID_MW.tolist(), "eps_greedy_arms": ARMS_EPS.tolist()}
    paA = {reg: [simulate_market(reg, "P_A", s) for s in seeds] for reg in ["none", "smooth_quad", "net_l1", "gross_l1"]}
    NL = {}
    for ln, lp in learners.items():
        NL[ln] = {}
        for reg in ["none", "smooth_quad", "net_l1", "gross_l1"]:
            pb = [simulate_market(reg, "P_B", s, learner=ln, lparams=lp) for s in seeds]
            NL[ln][reg] = summarize(paA[reg], pb)
            print("learner", ln, reg, NL[ln][reg]["wake_count"], NL[ln][reg]["wake_count_greedy"], round(NL[ln][reg]["overshoot_pct"], 2),
                  round(NL[ln][reg]["max_pre_gap"], 4), flush=True)
        sw = {}
        for tau in tau_grid:
            pa = [simulate_market("gross_l1", "P_A", s, tau_1=tau) for s in seeds]
            pb = [simulate_market("gross_l1", "P_B", s, tau_1=tau, learner=ln, lparams=lp) for s in seeds]
            S = summarize(pa, pb)
            sw[str(tau)] = {k: S[k] for k in ("wake_count", "wake_cp95", "wake_count_greedy", "wake_cp95_greedy", "post_w2_PB",
                                                "post_greedy_w2_PB", "overshoot_pct", "mean_post_cert_gap", "ever_positive_after_fee_count")}
        NL[ln]["gross_l1_tau_sweep"] = sw
        print("learner sweep", ln, {k: v["wake_count"] for k, v in sw.items()}, flush=True)
    R["non_gradient_learners"] = NL
    R["runtime_seconds"] = round(time.time() - t0, 1)
    (OUT / "posthoc_benchmark.json").write_text(json.dumps(R, indent=1, default=float) + "\n")
    print("runtime", R["runtime_seconds"])


if __name__ == "__main__":
    main()
