"""Independent Phase 3 (Task 3.2) reproduction and full-diagnostic audit of Stage 2 vs Stage 1 & Whittle.

Reproduces the frozen `stage2_benchmark_config.json` experiment independently without altering any frozen
config, protocol, or baseline result JSON. Logs full statistical and solver diagnostics required by Task 3.2:
- signed bias (mean & median), RMSE, MAE median + 95% CIs, quantiles (q10, q25, q50, q75, q90, q95),
- exact fallback decomposition: Yule-Walker non-PD failures, Stage 1 pilot failures, empty search window,
  root-selection failures (no root on W_T or non-positive S_M), Lemma B optimizer failures, Whittle failures,
- peak traced memory (`tracemalloc`), wall-clock runtime, oracle vs conservative rbar & S_M(1) diagnostics,
- fitted log-log convergence slopes & 95% intervals, plus exact match check vs `stage2_sharp_rate_benchmark_results.json`.
"""
import hashlib
import json
import math
import sys
import time
import tracemalloc
from pathlib import Path

import numpy as np
from scipy.linalg import LinAlgError, solve, toeplitz
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import equilibrium_uniform_cut_check as EQC
import exact_rate_check as ERC
from estimator_as_defined_1205b import median_interval, slope
import stage2_sharp_rate_benchmark as S2B

CFG_PATH = HERE / "stage2_benchmark_config.json"
FROZEN_RES = HERE / "stage2_sharp_rate_benchmark_results.json"
AUDIT_OUT = HERE / "stage2_independent_repro_audit_results.json"


def precompute_table_audited(z_nodes: np.ndarray, delta: float, B_bound: float, rbar: float, degree_L: int,
                             r_cheb: np.ndarray, r_dense: np.ndarray) -> dict:
    g_cheb_all = 1.0 / (z_nodes[:, None] - r_cheb[None, :])
    j = np.arange(degree_L)
    P = r_cheb[:, None] ** j[None, :]
    PtP = P.T @ P
    eye_L = np.eye(degree_L)

    coefs, objs, trunc_objs, opt_failures = [], [], [], 0
    for iz, z in enumerate(z_nodes):
        zf = float(z)
        g_cheb = g_cheb_all[iz]
        Ptg = P.T @ g_cheb
        best_c = np.zeros(degree_L)
        best_obj = B_bound * float(np.max(np.abs(g_cheb)))
        for log_alpha in np.linspace(-18.0, 2.0, 41):
            c_try = np.linalg.solve(PtP + (10.0 ** log_alpha) * eye_L, Ptg)
            obj = delta * float(np.linalg.norm(c_try)) + B_bound * float(np.max(np.abs(g_cheb - P @ c_try)))
            if obj < best_obj:
                best_obj = obj
                best_c = c_try

        c0 = best_c.copy()
        scale = max(1e-12, B_bound * float(np.max(np.abs(g_cheb))))
        all_conv = True
        for temp_rel in (1e-2, 3e-3, 1e-3, 3e-4):
            eps_inf = temp_rel * max(1e-12, float(np.max(np.abs(g_cheb - P @ c0))))
            eps_norm = (1e-10 * max(1.0, float(np.linalg.norm(c0)))) ** 2

            def smooth_obj(c):
                res = g_cheb - P @ c
                abs_res = np.sqrt(res ** 2 + (0.05 * eps_inf) ** 2)
                mx = float(np.max(abs_res))
                ex = np.exp((abs_res - mx) / eps_inf)
                s_ex = float(np.sum(ex))
                lse = mx + eps_inf * math.log(s_ex / len(res))
                norm = float(np.sqrt(np.dot(c, c) + eps_norm))
                val = (delta * norm + B_bound * lse) / scale
                sm = ex / s_ex
                d_abs = (res / abs_res) * sm
                grad = (delta * (c / norm) - B_bound * (P.T @ d_abs)) / scale
                return float(val), grad

            opt = minimize(smooth_obj, c0, jac=True, method="L-BFGS-B",
                           options={"maxiter": 300, "ftol": 1e-12, "gtol": 1e-9})
            if not opt.success:
                all_conv = False
            c_try = opt.x
            obj_try = delta * float(np.linalg.norm(c_try)) + B_bound * float(np.max(np.abs(g_cheb - P @ c_try)))
            if obj_try < best_obj:
                best_obj = obj_try
                best_c = c_try
                c0 = c_try
        if not all_conv and best_obj >= B_bound * float(np.max(np.abs(g_cheb))):
            opt_failures += 1
        elif not all_conv:
            # Count any non-converged final temperature stage separately as well
            opt_failures += 1

        g_dense = 1.0 / (zf - r_dense)
        p_dense = np.polyval(best_c[::-1], r_dense)
        sup_err = float(np.max(np.abs(g_dense - p_dense)))
        norm_c = float(np.linalg.norm(best_c))
        trunc_c = (1.0 / zf) ** (j + 1.0)
        sup_trunc = float(np.max(np.abs(g_dense - np.polyval(trunc_c[::-1], r_dense))))
        coefs.append(best_c)
        objs.append(delta * norm_c + B_bound * sup_err)
        trunc_objs.append(delta * float(np.linalg.norm(trunc_c)) + B_bound * sup_trunc)

    return {
        "z_nodes": z_nodes,
        "c_mat": np.array(coefs),
        "obj_median": float(np.median(objs)),
        "trunc_obj_median": float(np.median(trunc_objs)),
        "lbfgsb_nonconv_nodes": opt_failures,
        "total_z_nodes": len(z_nodes),
    }


def stage2_audited(phi_hat: np.ndarray, dt1: float, prim: tuple, theta: float,
                   floor: float, zhi: float, tau_T: float, T_len: int, table: dict) -> tuple:
    abar = prim[0]
    if theta == 0.0:
        return abar, "ok", None
    if not (np.isfinite(dt1) and np.isfinite(phi_hat).all()):
        return np.nan, "pilot_s1_failure", None

    D_clip = float(np.clip(1.0 + abar - phi_hat[0], floor, 1.0))
    kap = float(EQC.kappa_minus(D_clip, *prim))
    if not (np.isfinite(kap) and kap > 0.0 and D_clip > abar):
        return np.nan, "pre_cut_clip_invalid", None
    a_s, k_s = abar / D_clip, kap / D_clip
    khat = np.empty_like(phi_hat)
    khat[0] = (phi_hat[0] - a_s) / k_s
    khat[1:] = phi_hat[1:] / k_s

    lo_w = max(floor, dt1 - tau_T)
    hi_w = min(zhi, dt1 + tau_T)
    if hi_w <= lo_w:
        return np.nan, "empty_window", None

    n_grid = max(41, min(4001, math.ceil((hi_w - lo_w) * T_len) + 1))
    zg = np.linspace(lo_w, hi_w, n_grid)
    z_tab = table["z_nodes"]
    c_mat = table["c_mat"]
    idx = np.clip(np.searchsorted(z_tab, zg) - 1, 0, len(z_tab) - 2)
    alpha = (zg - z_tab[idx]) / (z_tab[idx + 1] - z_tab[idx])
    c_interp = (1.0 - alpha)[:, None] * c_mat[idx] + alpha[:, None] * c_mat[idx + 1]
    G_hat = c_interp @ khat[:c_mat.shape[1]]
    SM_g = (khat[0] + (D_clip - zg) * G_hat) / (D_clip - abar)
    kap_g = np.array([EQC.kappa_minus(float(z), *prim) for z in zg])
    Fg = zg - 1.0 + theta * kap_g * SM_g

    finite = np.isfinite(Fg[:-1]) & np.isfinite(Fg[1:])
    sc = np.flatnonzero(finite & ((Fg[:-1] * Fg[1:] < 0.0) | (Fg[:-1] == 0.0)))
    if Fg[-1] == 0.0:
        dt2 = hi_w
    elif sc.size:
        k = int(sc[-1])
        dt2 = float(zg[k]) if Fg[k] == 0.0 else float(zg[k] - Fg[k] * (zg[k + 1] - zg[k]) / (Fg[k + 1] - Fg[k]))
    else:
        return np.nan, "root_not_found", None

    idx2 = int(np.clip(np.searchsorted(z_tab, dt2) - 1, 0, len(z_tab) - 2))
    a2 = (dt2 - z_tab[idx2]) / (z_tab[idx2 + 1] - z_tab[idx2])
    c2 = (1.0 - a2) * c_mat[idx2] + a2 * c_mat[idx2 + 1]
    s_root = float((khat[0] + (D_clip - dt2) * float(c2 @ khat[:c_mat.shape[1]])) / (D_clip - abar))
    s_one = float(EQC.SM_from_phi(1.0, phi_hat, D_clip, prim))
    if not (np.isfinite(s_root) and np.isfinite(s_one) and min(s_root, s_one) > 0.0):
        return np.nan, "nonpositive_SM", s_one if np.isfinite(s_one) else None
    return float(1.0 - (1.0 - abar / dt2) * s_one / s_root), "ok", s_one


def whittle_audited(dp: np.ndarray, L: int, prim: tuple) -> tuple:
    ns = 2048
    n_blk = len(dp) // ns
    P = (np.abs(np.fft.rfft(dp[:n_blk * ns].reshape(n_blk, ns), axis=1)) ** 2 / (2.0 * math.pi * ns)).mean(0)[1:-1]
    w = np.arange(1, ns // 2) * 2.0 * math.pi / ns
    ee = np.exp(-1j * w)
    E = ee[None, :] ** (np.arange(L)[:, None] + 1)

    def nll(p):
        f = prim[2] / (2.0 * math.pi) + np.abs(1.0 - ee) ** 2 * np.exp(p[L]) / (2.0 * math.pi * np.abs(1.0 - p[:L] @ E) ** 2)
        return float(np.sum(np.log(f) + P / f))

    best = None
    any_conv = False
    for init in (np.r_[0.3, np.zeros(L - 1), math.log(0.05)], np.r_[0.15, 0.1, np.zeros(L - 2), math.log(0.04)]):
        opt = minimize(nll, init, method="L-BFGS-B", options={"maxiter": 3000})
        if opt.success:
            any_conv = True
        best = opt if best is None or opt.fun < best.fun else best
    return best.x[:L], best.success, any_conv


def full_summary(ests: list, reasons: list, truth: float, fallback: float) -> dict:
    arr = np.asarray([np.nan if e is None else float(e) for e in ests], float)
    fb = ~np.isfinite(arr)
    signed_fb = np.where(fb, fallback - truth, arr - truth)
    abs_fb = np.abs(signed_fb)
    n = len(arr)
    j, k = median_interval(n)
    s_all = np.sort(abs_fb)

    ok_idx = ~fb
    n_ok = int(ok_idx.sum())
    signed_ok = signed_fb[ok_idx]
    abs_ok = abs_fb[ok_idx]
    jo = median_interval(n_ok) if n_ok >= 6 else None
    so = np.sort(abs_ok)

    q_probs = [0.10, 0.25, 0.50, 0.75, 0.90, 0.95]
    q_labels = ["q10", "q25", "q50", "q75", "q90", "q95"]
    q_cond = {lbl: (float(np.quantile(abs_ok, qp)) if n_ok else None) for lbl, qp in zip(q_labels, q_probs)}
    q_fb = {lbl: float(np.quantile(abs_fb, qp)) for lbl, qp in zip(q_labels, q_probs)}
    q_strict = {lbl: (float(np.quantile(abs_ok, qp)) if n_ok and qp * n <= n_ok else None)
                for lbl, qp in zip(q_labels, q_probs)}

    breakdown = {}
    for r in reasons:
        breakdown[r] = breakdown.get(r, 0) + 1

    return {
        "n": n,
        "n_no_fallback": n_ok,
        "fallback_share": float(fb.mean()),
        "failure_breakdown": breakdown,
        "bias_mean_with_fallback": float(np.mean(signed_fb)),
        "bias_median_with_fallback": float(np.median(signed_fb)),
        "bias_mean_conditional": float(np.mean(signed_ok)) if n_ok else None,
        "bias_median_conditional": float(np.median(signed_ok)) if n_ok else None,
        "rmse_with_fallback": float(np.sqrt(np.mean(signed_fb ** 2))),
        "rmse_conditional": float(np.sqrt(np.mean(signed_ok ** 2))) if n_ok else None,
        "median_with_fallback": float(np.median(abs_fb)),
        "ci95_with_fallback": [float(s_all[j - 1]), float(s_all[k - 1])],
        "median_conditional": float(np.median(abs_ok)) if n_ok else None,
        "ci95_conditional": [float(so[jo[0] - 1]), float(so[jo[1] - 1])] if jo else None,
        "quantiles_abs_with_fallback": q_fb,
        "quantiles_abs_conditional": q_cond,
        "quantiles_abs_infinite_censored": q_strict,
    }


def main():
    cfg = json.loads(CFG_PATH.read_text())
    frozen = json.loads(FROZEN_RES.read_text())
    seed = int(cfg["seed"])

    e1 = cfg["economies"]["econ1_baseline"]
    prim1 = tuple(e1["prim"])
    w1 = np.array(e1["w"], float)
    r1 = np.array([e1["r_center"] + o for o in e1["r_offsets"]], float)

    e2 = cfg["economies"]["econ2_slow"]
    prim2 = tuple(e2["prim"])
    w2 = np.array(e2["w"], float)
    r2 = np.array(e2["r"], float)

    r_cheb_base = 0.5 * (1.0 - np.cos(np.linspace(0.0, math.pi, int(cfg["n_cheb_nodes"]))))
    r_dense_base = np.linspace(0.0, 1.0, int(cfg["n_dense_verify"]))
    zhi = float(cfg["zhi"])
    B_tilde = float(cfg["B_tilde"])

    tracemalloc.start()
    t0_all = time.perf_counter()

    pricing_audits = []
    max_repro_diff = 0.0

    configs = [
        ("econ1_baseline", prim1, w1, r1, float(e1["theta"]),
         [("oracle_rbar", float(e1["rbar_oracle"])), ("conservative_rbar", float(e1["rbar_conservative"]))],
         float(e1["mu"]), e1["T_errors"], seed + 1),
        ("econ2_slow", prim2, w2, r2, float(e2["theta"]),
         [("oracle_rbar", float(e2["rbar_oracle"])), ("conservative_rbar", float(e2["rbar_conservative"]))],
         float(e2["mu"]), e2["T_errors"], seed + 2),
    ]

    f_idx = 0
    for name, prim, w, r, theta, rbar_list, mu, Ts, base_seed in configs:
        abar, A, sF2, sX2 = prim
        dmin = abar + 2.0 * A * math.sqrt(sF2 * sX2)
        D_pre = max(d for d, s in EQC.roots(1.0, w, r, prim) if s > 0)
        D_theta = max(d for d, s in EQC.roots(theta, w, r, prim) if s > 0)
        red_true = EQC.reduced(D_theta, theta, w, r, prim)
        S_true = float(red_true["S_direct"])
        SM1_true = float(np.sum(w / (1.0 - r)))
        sig_e = float(EQC.kappa_minus(D_pre, *prim) / D_pre * math.sqrt(sX2))
        phi_true, _ = EQC.ar_coeffs(D_pre, 1.0, w, r, prim, 120)
        reps = int(cfg["pricing_error_reps"])

        for rb_label, rbar in rbar_list:
            f_suite = frozen["pricing_error_suites"][f_idx]
            f_idx += 1
            ts0 = time.perf_counter()
            floor = max(dmin, rbar) + mu
            h_val, _ = ERC.harm(D_theta, rbar)
            gam_dt = float(ERC.gamma(D_theta, rbar))
            gam_fl = float(ERC.gamma(floor, rbar))
            z_nodes = np.linspace(floor, zhi, int(cfg["n_table_z"]))
            r_cheb = rbar * r_cheb_base
            r_dense = rbar * r_dense_base

            rows = []
            for i_t, T in enumerate(Ts):
                f_row = f_suite["rows"][i_t]
                t_c = time.perf_counter()
                L = math.ceil(math.log(T) / (2.0 * math.log(1.0 / rbar)))
                delta_wc = 1.5 * math.sqrt(L / T) + B_tilde * (rbar ** L) / math.sqrt(1.0 - rbar ** 2)
                delta_rms = delta_wc / math.sqrt(L)
                tau_T = min(0.15, 3.0 * (math.log(T) ** 1.5) * (T ** (-gam_fl / 2.0)))

                tab_wc = precompute_table_audited(z_nodes, delta_wc, B_tilde, rbar, L, r_cheb, r_dense)
                tab_rms = precompute_table_audited(z_nodes, delta_rms, B_tilde, rbar, L, r_cheb, r_dense)

                rng = np.random.default_rng(np.random.SeedSequence([base_seed, round(rbar * 10000), T]))
                e1l, r1l, e2w, r2w, e2m, r2m = [], [], [], [], [], []
                s1_ones = []
                for _ in range(reps):
                    x = EQC.simulate_ar(phi_true, T + 1, rng, sigma=sig_e)
                    phi_hat = EQC.long_ar(x, L)
                    s1, dt1, _ = EQC.post_cut_from_phi(phi_hat, prim, theta, search_floor=floor)
                    if np.isfinite(s1):
                        e1l.append(float(s1)); r1l.append("ok")
                    else:
                        e1l.append(None); r1l.append("root_or_domain_failure")
                    sw, rsn_w, so_w = stage2_audited(phi_hat, dt1, prim, theta, floor, zhi, tau_T, T, tab_wc)
                    sm, rsn_m, _ = stage2_audited(phi_hat, dt1, prim, theta, floor, zhi, tau_T, T, tab_rms)
                    e2w.append(None if not np.isfinite(sw) else float(sw)); r2w.append(rsn_w)
                    e2m.append(None if not np.isfinite(sm) else float(sm)); r2m.append(rsn_m)
                    if so_w is not None:
                        s1_ones.append(abs(so_w - SM1_true))

                sum_s1 = full_summary(e1l, r1l, S_true, abar)
                sum_wc = full_summary(e2w, r2w, S_true, abar)
                sum_mse = full_summary(e2m, r2m, S_true, abar)
                for key, sm in (("stage1", sum_s1), ("stage2_wc", sum_wc), ("stage2_mse", sum_mse)):
                    diff = abs(sm["median_with_fallback"] - f_row[key]["median_with_fallback"])
                    max_repro_diff = max(max_repro_diff, diff)

                rows.append({
                    "T": T, "L": L,
                    "modulus_ratio_trunc_over_wc": float(tab_wc["trunc_obj_median"] / tab_wc["obj_median"]),
                    "lemma_b_nonconv_nodes_wc": tab_wc["lbfgsb_nonconv_nodes"],
                    "lemma_b_nonconv_nodes_mse": tab_rms["lbfgsb_nonconv_nodes"],
                    "SM1_truncated_median_abs_err": float(np.median(s1_ones)) if s1_ones else None,
                    "stage1": sum_s1, "stage2_wc": sum_wc, "stage2_mse": sum_mse,
                    "seconds": round(time.perf_counter() - t_c, 2),
                })

            slopes = {k: slope(Ts, [r_[k]["median_with_fallback"] for r_ in rows]) for k in ("stage1", "stage2_wc", "stage2_mse")}
            pricing_audits.append({
                "economy": name, "rbar_label": rb_label, "rbar": rbar, "S_true": S_true,
                "SM1_true": SM1_true, "theory_exp_h_half": -float(h_val) / 2.0,
                "theory_exp_gamma_dt_half": -gam_dt / 2.0, "slopes_with_fallback": slopes,
                "rows": rows, "total_seconds": round(time.perf_counter() - ts0, 2),
            })

    # Returns audit
    abar, A, sF2, sX2 = prim1
    dmin = abar + 2.0 * A * math.sqrt(sF2 * sX2)
    _, _, _, D_pre, D_theta, phi_true, S_true, sig_e, rho = ERC.realization()
    SM1_true = float(np.sum(w1 / (1.0 - r1)))
    reps_ret = int(cfg["returns_reps"])
    returns_audits = []
    for f_idx_r, (rb_label, rbar) in enumerate([("oracle_rbar", float(e1["rbar_oracle"])), ("conservative_rbar", float(e1["rbar_conservative"]))]):
        f_suite = frozen["returns_suites"][f_idx_r]
        ts0 = time.perf_counter()
        floor = max(dmin, rbar) + float(e1["mu"])
        gam_fl = float(ERC.gamma(floor, rbar))
        z_nodes = np.linspace(floor, zhi, int(cfg["n_table_z"]))
        r_cheb = rbar * r_cheb_base
        r_dense = rbar * r_dense_base
        rows = []
        for i_t, T in enumerate(e1["T_returns"]):
            f_row = f_suite["rows"][i_t]
            t_c = time.perf_counter()
            L, Lp = ERC.price_record_log_depths(T, rbar, rho)
            Lp = Lp + 5
            delta_wc = 2.0 * (math.log(T) ** 2) / math.sqrt(T) + B_tilde * (rbar ** L) / math.sqrt(1.0 - rbar ** 2)
            delta_rms = delta_wc / math.sqrt(L)
            tau_T = min(0.15, 5.0 * (math.log(T) ** 2.0) * (T ** (-gam_fl / 2.0)))
            tab_wc = precompute_table_audited(z_nodes, delta_wc, B_tilde, rbar, L, r_cheb, r_dense)
            tab_rms = precompute_table_audited(z_nodes, delta_rms, B_tilde, rbar, L, r_cheb, r_dense)

            rng = np.random.default_rng(np.random.SeedSequence([seed + 3 + 99, round(rbar * 10000), T]))
            e1l, r1l, e2w, r2w, e2m, r2m, ewh, rwh = [], [], [], [], [], [], [], []
            wh_opt_fails = 0
            lags = np.arange(Lp + 1)
            for _ in range(reps_ret):
                x = EQC.simulate_ar(phi_true[:120], T + 1, rng, sigma=sig_e)
                dp = np.diff(x) + rng.standard_normal(T) * math.sqrt(sF2)
                d = ERC.acov(dp, Lp) * (T / (T - lags))
                c = np.array([-np.dot(lags[h + 1:] - h, d[h + 1:]) for h in range(L + 1)])
                try:
                    phi_yw = solve(toeplitz(c[:L]), c[1:], assume_a="pos")
                except LinAlgError:
                    phi_yw = None

                if phi_yw is None:
                    e1l.append(None); r1l.append("yw_non_pd")
                    e2w.append(None); r2w.append("yw_non_pd")
                    e2m.append(None); r2m.append("yw_non_pd")
                else:
                    s1, dt1, _ = EQC.post_cut_from_phi(phi_yw, prim1, float(e1["theta"]), search_floor=floor)
                    if np.isfinite(s1):
                        e1l.append(float(s1)); r1l.append("ok")
                    else:
                        e1l.append(None); r1l.append("root_or_domain_failure")
                    sw, rsn_w, _ = stage2_audited(phi_yw, dt1, prim1, float(e1["theta"]), floor, zhi, tau_T, T, tab_wc)
                    sm, rsn_m, _ = stage2_audited(phi_yw, dt1, prim1, float(e1["theta"]), floor, zhi, tau_T, T, tab_rms)
                    e2w.append(None if not np.isfinite(sw) else float(sw)); r2w.append(rsn_w)
                    e2m.append(None if not np.isfinite(sm) else float(sm)); r2m.append(rsn_m)

                if T <= 500000:
                    phi_wh, best_ok, _ = whittle_audited(dp, L, prim1)
                    if not best_ok:
                        wh_opt_fails += 1
                    s_wh, _, _ = EQC.post_cut_from_phi(phi_wh, prim1, float(e1["theta"]), search_floor=floor)
                    if np.isfinite(s_wh):
                        ewh.append(float(s_wh)); rwh.append("ok")
                    else:
                        ewh.append(None); rwh.append("wh_root_or_domain_failure" if best_ok else "wh_opt_nonconv_and_root_fail")

            sum_s1 = full_summary(e1l, r1l, S_true, abar)
            sum_wc = full_summary(e2w, r2w, S_true, abar)
            sum_mse = full_summary(e2m, r2m, S_true, abar)
            sum_wh = full_summary(ewh, rwh, S_true, abar) if ewh else None
            for key, sm in (("stage1", sum_s1), ("stage2_wc", sum_wc), ("stage2_mse", sum_mse), ("whittle", sum_wh)):
                if sm is not None and f_row[key] is not None:
                    max_repro_diff = max(max_repro_diff, abs(sm["median_with_fallback"] - f_row[key]["median_with_fallback"]))

            rows.append({
                "T": T, "L": L, "Lprime": Lp,
                "lemma_b_nonconv_nodes_wc": tab_wc["lbfgsb_nonconv_nodes"],
                "lemma_b_nonconv_nodes_mse": tab_rms["lbfgsb_nonconv_nodes"],
                "whittle_opt_best_nonconv_count": wh_opt_fails if T <= 500000 else None,
                "stage1": sum_s1, "stage2_wc": sum_wc, "stage2_mse": sum_mse, "whittle": sum_wh,
                "seconds": round(time.perf_counter() - t_c, 2),
            })
        returns_audits.append({
            "economy": "econ1_baseline_returns", "rbar_label": rb_label, "rbar": rbar,
            "S_true": S_true, "rows": rows, "total_seconds": round(time.perf_counter() - ts0, 2),
        })

    curr_mem, peak_mem = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    total_rt = round(time.perf_counter() - t0_all, 2)

    out = {
        "audit_version": "phase3-task3.2-independent-repro",
        "config_sha256": hashlib.sha256(CFG_PATH.read_bytes()).hexdigest(),
        "frozen_results_sha256": hashlib.sha256(FROZEN_RES.read_bytes()).hexdigest(),
        "exact_reproduction_max_median_diff": max_repro_diff,
        "total_runtime_seconds": total_rt,
        "peak_traced_memory_mib": round(peak_mem / (1024 * 1024), 2),
        "pricing_error_suites": pricing_audits,
        "returns_suites": returns_audits,
    }
    AUDIT_OUT.write_text(json.dumps(out, indent=1, allow_nan=False) + "\n")
    print(f"Wrote {AUDIT_OUT} in {total_rt}s | peak_mem={out['peak_traced_memory_mib']} MiB | max_repro_diff={max_repro_diff}")


if __name__ == "__main__":
    main()
