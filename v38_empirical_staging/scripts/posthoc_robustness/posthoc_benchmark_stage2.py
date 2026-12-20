#!/usr/bin/env python3
"""POST HOC stage 2 (run 19 Dec 2026 after stage 1 results were seen; not registered).
Stage 1 showed that the gross-L1 lock at tau_lin = 0.45 is close to the largest batch-level slow-sleeve
margin ratio (0.446) and that gross L1 at tau = 0.2 and 0.3 wakes some seeds. Stage 2 therefore
(i) refines the tau grid around 0.45 on the original seeds 0..39 and on fresh seeds 40..199
(reported separately), and (ii) reruns the two full-information grid learners with a shorter memory
(lam = 0.5 instead of 0.9), a change chosen after seeing that lam = 0.9 did not wake under netted L1.
Output: results/posthoc_robustness/posthoc_benchmark_stage2.json
"""
import json, sys, time
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
import posthoc_benchmark as P

OUT = P.OUT


def run_grid(taus, seeds, learner="gradient", lp=None, instrument=True):
    res = {}
    for tau in taus:
        pa = [P.simulate_market("gross_l1", "P_A", s, tau_1=tau, instrument=instrument) for s in seeds]
        pb = [P.simulate_market("gross_l1", "P_B", s, tau_1=tau, learner=learner, lparams=lp, instrument=instrument and learner == "gradient") for s in seeds]
        S = P.summarize(pa, pb)
        if instrument:
            g = np.array([a["gbar_clip_post"] for a in pa])
            S["gbar_clip_post_PA_mean"] = float(g.mean()); S["gbar_clip_post_PA_max"] = float(g.max())
            S["gbar_raw_post_PA_mean"] = float(np.mean([a["gbar_raw_post"] for a in pa]))
            S["post_sd_dp_PA_mean"] = float(np.mean([a["post_sd_dp"] for a in pa]))
            if learner == "gradient":
                mbr = np.array([b["max_batch_ratio_fee_w2zero"] for b in pb if b["max_batch_ratio_fee_w2zero"] is not None])
                S["max_batch_ratio_PB_median"] = float(np.median(mbr)); S["max_batch_ratio_PB_max"] = float(mbr.max())
                S["n_seeds_max_batch_ratio_above_tau"] = int((mbr > tau).sum())
        S["post_w1_PA"] = float(np.mean([a["post_w1"] for a in pa]))
        S["post_var_x_PA"] = float(np.mean([a["post_var_x"] for a in pa]))
        res[str(tau)] = S
        print(learner, len(seeds), tau, S["wake_count"], S["wake_cp95"], S.get("gbar_clip_post_PA_mean"), S.get("max_batch_ratio_PB_max"), flush=True)
    return res


def main():
    t0 = time.time()
    taus = [0.20, 0.25, 0.30, 0.35, 0.40, 0.425, 0.45, 0.475, 0.50, 0.55, 0.60, 0.75, 1.00]
    R = {"note": "POST HOC stage 2; not registered", "taus": taus}
    R["gradient_seeds_0_39"] = run_grid(taus, list(range(40)))
    R["gradient_seeds_40_199"] = run_grid(taus, list(range(40, 200)))
    # pooled 200
    pooled = {}
    for tau in taus:
        k = R["gradient_seeds_0_39"][str(tau)]["wake_count"] + R["gradient_seeds_40_199"][str(tau)]["wake_count"]
        pooled[str(tau)] = {"wake_count": k, "n": 200, "wake_cp95": P.cp_interval(k, 200)}
    R["gradient_pooled_200"] = pooled
    R["finite_step_seeds_0_39"] = run_grid(taus, list(range(40)), learner="finite_step", lp={"step": 0.25}, instrument=False)
    seeds = list(range(40))
    short = {}
    for ln in ["mw", "leader"]:
        lp = {"eta": 1.0, "lam": 0.5, "prior": 8.0}
        short[ln] = {}
        for reg in ["none", "smooth_quad", "net_l1", "gross_l1"]:
            pa = [P.simulate_market(reg, "P_A", s) for s in seeds]
            pb = [P.simulate_market(reg, "P_B", s, learner=ln, lparams=lp) for s in seeds]
            short[ln][reg] = P.summarize(pa, pb)
            print("short-memory", ln, reg, short[ln][reg]["wake_count"], round(short[ln][reg]["overshoot_pct"], 2), flush=True)
        short[ln]["gross_l1_sweep"] = {k: {kk: v[kk] for kk in ("wake_count", "wake_cp95", "overshoot_pct", "post_w2_PB")}
                                       for k, v in run_grid(taus, seeds, learner=ln, lp=lp, instrument=False).items()}
    R["short_memory_lam0.5"] = short
    R["runtime_seconds"] = round(time.time() - t0, 1)
    (OUT / "posthoc_benchmark_stage2.json").write_text(json.dumps(R, indent=1, default=float) + "\n")
    print("runtime", R["runtime_seconds"])


if __name__ == "__main__":
    main()
