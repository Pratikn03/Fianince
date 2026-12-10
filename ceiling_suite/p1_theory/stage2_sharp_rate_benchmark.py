"""Operational constructive Stage 2 sharp-rate estimator and pre-specified benchmark (Theorem 7.4(iii), G02/G08).

Reads the frozen configuration `stage2_benchmark_config.json`, constructs explicit minimax
Lemma B polynomial coefficient tables (via log-ridge initialization + smooth analytic-gradient
L-BFGS-B polish, with dense 2001-node sup-error certification), and benchmarks Stage 2 against
Stage 1 truncation and return-record Whittle MLE on identical simulated equilibrium paths.

Outputs strict RFC-8259 JSON to `stage2_sharp_rate_benchmark_results.json`.
"""
import hashlib
import json
import math
import sys
import time
from pathlib import Path

import numpy as np
from scipy.linalg import LinAlgError, solve, toeplitz
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import equilibrium_uniform_cut_check as EQC
import exact_rate_check as ERC
from estimator_as_defined_1205b import median_interval, slope

CFG_PATH = HERE / "stage2_benchmark_config.json"
PROTO_PATH = HERE / "stage2_benchmark_protocol.md"
OUT_PATH = HERE / "stage2_sharp_rate_benchmark_results.json"


def solve_lemma_b_poly(z: float, delta: float, B_bound: float, rbar: float, degree_L: int,
                       r_cheb: np.ndarray, r_dense: np.ndarray) -> dict:
    """Construct explicit degree < L polynomial p_c(r) minimizing delta*||c||_2 + B*sup_{[0,rbar]} |1/(z-r) - p_c(r)|."""
    g_cheb = 1.0 / (z - r_cheb)
    j = np.arange(degree_L)
    P = r_cheb[:, None] ** j[None, :]
    PtP = P.T @ P
    Ptg = P.T @ g_cheb
    eye_L = np.eye(degree_L)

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
        c_try = opt.x
        obj_try = delta * float(np.linalg.norm(c_try)) + B_bound * float(np.max(np.abs(g_cheb - P @ c_try)))
        if obj_try < best_obj:
            best_obj = obj_try
            best_c = c_try
            c0 = c_try

    # Dense uniform certification on [0, rbar]
    g_dense = 1.0 / (z - r_dense)
    p_dense = np.polyval(best_c[::-1], r_dense)
    sup_err = float(np.max(np.abs(g_dense - p_dense)))
    norm_c = float(np.linalg.norm(best_c))
    trunc_c = (1.0 / z) ** (j + 1.0)
    sup_trunc = float(np.max(np.abs(g_dense - np.polyval(trunc_c[::-1], r_dense))))
    return {
        "coef": best_c,
        "obj": delta * norm_c + B_bound * sup_err,
        "norm_c": norm_c,
        "sup_err": sup_err,
        "obj_trunc": delta * float(np.linalg.norm(trunc_c)) + B_bound * sup_trunc,
    }


def precompute_table(z_nodes: np.ndarray, delta: float, B_bound: float, rbar: float, degree_L: int,
                     r_cheb: np.ndarray, r_dense: np.ndarray) -> dict:
    coefs = []
    objs = []
    trunc_objs = []
    for z in z_nodes:
        sol = solve_lemma_b_poly(float(z), float(delta), float(B_bound), float(rbar), degree_L, r_cheb, r_dense)
        coefs.append(sol["coef"])
        objs.append(sol["obj"])
        trunc_objs.append(sol["obj_trunc"])
    return {
        "z_nodes": z_nodes,
        "c_mat": np.array(coefs),
        "obj_median": float(np.median(objs)),
        "trunc_obj_median": float(np.median(trunc_objs)),
    }


def stage2_estimate_from_taps(phi_hat: np.ndarray, dt1: float, prim: tuple, theta: float,
                              floor: float, zhi: float, tau_T: float, T_len: int,
                              table: dict) -> float:
    """Operational Stage 2 budget estimate using pilot window W_T, interpolated Lemma B weights,
    mesh <= T^{-1} (up to 4001 grid nodes) linear residual root search, and eq:SMfromphi evaluation.
    """
    abar = prim[0]
    if theta == 0.0:
        return abar
    if not (np.isfinite(dt1) and np.isfinite(phi_hat).all()):
        return np.nan

    D_clip = float(np.clip(1.0 + abar - phi_hat[0], floor, 1.0))
    kap = float(EQC.kappa_minus(D_clip, *prim))
    if not (np.isfinite(kap) and kap > 0.0 and D_clip > abar):
        return np.nan
    a_s, k_s = abar / D_clip, kap / D_clip
    khat = np.empty_like(phi_hat)
    khat[0] = (phi_hat[0] - a_s) / k_s
    khat[1:] = phi_hat[1:] / k_s

    lo_w = max(floor, dt1 - tau_T)
    hi_w = min(zhi, dt1 + tau_T)
    if hi_w <= lo_w:
        return np.nan

    n_grid = max(41, min(4001, math.ceil((hi_w - lo_w) * T_len) + 1))
    zg = np.linspace(lo_w, hi_w, n_grid)
    z_tab = table["z_nodes"]
    c_mat = table["c_mat"]

    # Linear interpolation of Lemma B polynomial vector across z_tab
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
        return np.nan

    # Evaluate S_M(dt2) from linearly interpolated Lemma B weights and S_M(1) by truncated eq:SMfromphi
    idx2 = int(np.clip(np.searchsorted(z_tab, dt2) - 1, 0, len(z_tab) - 2))
    a2 = (dt2 - z_tab[idx2]) / (z_tab[idx2 + 1] - z_tab[idx2])
    c2 = (1.0 - a2) * c_mat[idx2] + a2 * c_mat[idx2 + 1]
    s_root = float((khat[0] + (D_clip - dt2) * float(c2 @ khat[:c_mat.shape[1]])) / (D_clip - abar))
    s_one = float(EQC.SM_from_phi(1.0, phi_hat, D_clip, prim))
    if not (np.isfinite(s_root) and np.isfinite(s_one) and min(s_root, s_one) > 0.0):
        return np.nan
    return float(1.0 - (1.0 - abar / dt2) * s_one / s_root)


def summarize_portable(ests: list, truth: float, fallback: float) -> dict:
    """Summarize errors in strict RFC-8259 JSON (no raw Inf/NaN floats)."""
    arr = np.asarray([np.nan if e is None else float(e) for e in ests], float)
    fb = ~np.isfinite(arr)
    err_fb = np.where(fb, abs(fallback - truth), abs(arr - truth))
    n = len(arr)
    j, k = median_interval(n)
    s_all = np.sort(err_fb)
    ok = err_fb[~fb]
    n_ok = int(len(ok))
    jo = median_interval(n_ok) if n_ok >= 6 else None
    so = np.sort(ok)
    # Count finite threshold for median when infinite falls below or above 0.5
    frac_ok = n_ok / n
    return {
        "n": n,
        "fallback_share": float(fb.mean()),
        "n_no_fallback": n_ok,
        "median_conditional": float(np.median(ok)) if n_ok else None,
        "ci95_conditional": [float(so[jo[0] - 1]), float(so[jo[1] - 1])] if jo else None,
        "median_with_fallback": float(np.median(err_fb)),
        "ci95_with_fallback": [float(s_all[j - 1]), float(s_all[k - 1])],
        "median_infinite_if_fb": float(np.median(ok)) if frac_ok > 0.5 else None,
    }


def whittle_returns_fit(dp: np.ndarray, L: int, prim: tuple) -> np.ndarray:
    """Frequency-domain Whittle MLE matching exact_rate_check.py (NS = 2048 periodogram average)."""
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
    for init in (np.r_[0.3, np.zeros(L - 1), math.log(0.05)], np.r_[0.15, 0.1, np.zeros(L - 2), math.log(0.04)]):
        opt = minimize(nll, init, method="L-BFGS-B", options={"maxiter": 3000})
        best = opt if best is None or opt.fun < best.fun else best
    return best.x[:L]


def run_pricing_error_suite(name: str, prim: tuple, w: np.ndarray, r: np.ndarray, theta: float,
                            rbar_list: list, mu: float, Ts: list, cfg: dict, base_seed: int) -> list:
    abar, A, sF2, sX2 = prim
    dmin = abar + 2.0 * A * math.sqrt(sF2 * sX2)
    D_pre = max(d for d, s in EQC.roots(1.0, w, r, prim) if s > 0)
    D_theta = max(d for d, s in EQC.roots(theta, w, r, prim) if s > 0)
    red_true = EQC.reduced(D_theta, theta, w, r, prim)
    S_true = float(red_true["S_direct"])
    sig_e = float(EQC.kappa_minus(D_pre, *prim) / D_pre * math.sqrt(sX2))
    phi_true, _ = EQC.ar_coeffs(D_pre, 1.0, w, r, prim, 120)

    zhi = float(cfg["zhi"])
    B_tilde = float(cfg["B_tilde"])
    reps = int(cfg["pricing_error_reps"])
    r_cheb_base = 0.5 * (1.0 - np.cos(np.linspace(0.0, math.pi, int(cfg["n_cheb_nodes"]))))
    r_dense_base = np.linspace(0.0, 1.0, int(cfg["n_dense_verify"]))

    suite_out = []
    for rb_label, rbar in rbar_list:
        t_start = time.time()
        floor = max(dmin, rbar) + mu
        assert floor < D_pre and floor < D_theta < zhi, (name, rb_label, floor, D_pre, D_theta)
        h_val, _ = ERC.harm(D_theta, rbar)
        gam_dt = float(ERC.gamma(D_theta, rbar))
        gam_fl = float(ERC.gamma(floor, rbar))
        z_nodes = np.linspace(floor, zhi, int(cfg["n_table_z"]))
        r_cheb = rbar * r_cheb_base
        r_dense = rbar * r_dense_base

        rows = []
        for idx_t, T in enumerate(Ts):
            t_cell = time.time()
            L = math.ceil(math.log(T) / (2.0 * math.log(1.0 / rbar)))
            delta_wc = 1.5 * math.sqrt(L / T) + B_tilde * (rbar ** L) / math.sqrt(1.0 - rbar ** 2)
            delta_rms = delta_wc / math.sqrt(L)
            tau_T = min(0.15, 3.0 * (math.log(T) ** 1.5) * (T ** (-gam_fl / 2.0)))

            tab_wc = precompute_table(z_nodes, delta_wc, B_tilde, rbar, L, r_cheb, r_dense)
            tab_rms = precompute_table(z_nodes, delta_rms, B_tilde, rbar, L, r_cheb, r_dense)

            rng = np.random.default_rng(np.random.SeedSequence([base_seed, round(rbar * 10000), T]))
            est_s1, est_wc, est_rms = [], [], []
            for _ in range(reps):
                x = EQC.simulate_ar(phi_true, T + 1, rng, sigma=sig_e)
                phi_hat = EQC.long_ar(x, L)
                s1, dt1, _ = EQC.post_cut_from_phi(phi_hat, prim, theta, search_floor=floor)
                s2_wc = stage2_estimate_from_taps(phi_hat, dt1, prim, theta, floor, zhi, tau_T, T, tab_wc)
                s2_rms = stage2_estimate_from_taps(phi_hat, dt1, prim, theta, floor, zhi, tau_T, T, tab_rms)
                est_s1.append(None if not np.isfinite(s1) else float(s1))
                est_wc.append(None if not np.isfinite(s2_wc) else float(s2_wc))
                est_rms.append(None if not np.isfinite(s2_rms) else float(s2_rms))

            rows.append({
                "T": T,
                "L": L,
                "delta_wc": delta_wc,
                "delta_rms": delta_rms,
                "tau_T": tau_T,
                "modulus_wc_median": tab_wc["obj_median"],
                "modulus_rms_median": tab_rms["obj_median"],
                "trunc_obj_median": tab_wc["trunc_obj_median"],
                "stage1": summarize_portable(est_s1, S_true, abar),
                "stage2_wc": summarize_portable(est_wc, S_true, abar),
                "stage2_mse": summarize_portable(est_rms, S_true, abar),
                "seconds": round(time.time() - t_cell, 2),
            })
            print(f"[errors {name} {rb_label}] T={T:6d} L={L:2d} | "
                  f"S1={rows[-1]['stage1']['median_with_fallback']:.5f} "
                  f"S2-WC={rows[-1]['stage2_wc']['median_with_fallback']:.5f} "
                  f"S2-MSE={rows[-1]['stage2_mse']['median_with_fallback']:.5f}", flush=True)

        slopes = {}
        for key in ("stage1", "stage2_wc", "stage2_mse"):
            meds = [row[key]["median_with_fallback"] for row in rows]
            slopes[key] = slope(Ts, meds)
        suite_out.append({
            "economy": name,
            "rbar_label": rb_label,
            "rbar": float(rbar),
            "r_max_true": float(r.max()),
            "floor": float(floor),
            "zhi": zhi,
            "D_pre": float(D_pre),
            "D_theta": float(D_theta),
            "S_true": S_true,
            "theory_exp_h_half": -float(h_val) / 2.0,
            "theory_exp_gamma_dt_half": -gam_dt / 2.0,
            "theory_exp_gamma_floor_half": -gam_fl / 2.0,
            "slopes_with_fallback": slopes,
            "rows": rows,
            "total_seconds": round(time.time() - t_start, 2),
        })
    return suite_out


def run_returns_suite(prim: tuple, w: np.ndarray, r: np.ndarray, theta: float,
                      rbar_list: list, mu: float, Ts: list, cfg: dict, base_seed: int) -> list:
    abar, A, sF2, sX2 = prim
    dmin = abar + 2.0 * A * math.sqrt(sF2 * sX2)
    _, _, _, D_pre, D_theta, phi_true, S_true, sig_e, rho = ERC.realization()
    zhi = float(cfg["zhi"])
    B_tilde = float(cfg["B_tilde"])
    reps = int(cfg["returns_reps"])
    r_cheb_base = 0.5 * (1.0 - np.cos(np.linspace(0.0, math.pi, int(cfg["n_cheb_nodes"]))))
    r_dense_base = np.linspace(0.0, 1.0, int(cfg["n_dense_verify"]))

    suite_out = []
    for rb_label, rbar in rbar_list:
        t_start = time.time()
        floor = max(dmin, rbar) + mu
        h_val, _ = ERC.harm(D_theta, rbar)
        gam_dt = float(ERC.gamma(D_theta, rbar))
        gam_fl = float(ERC.gamma(floor, rbar))
        z_nodes = np.linspace(floor, zhi, int(cfg["n_table_z"]))
        r_cheb = rbar * r_cheb_base
        r_dense = rbar * r_dense_base

        rows = []
        for T in Ts:
            t_cell = time.time()
            L, Lp = ERC.price_record_log_depths(T, rbar, rho)
            Lp = Lp + 5
            delta_wc = 2.0 * (math.log(T) ** 2) / math.sqrt(T) + B_tilde * (rbar ** L) / math.sqrt(1.0 - rbar ** 2)
            delta_rms = delta_wc / math.sqrt(L)
            tau_T = min(0.15, 5.0 * (math.log(T) ** 2.0) * (T ** (-gam_fl / 2.0)))
            tab_wc = precompute_table(z_nodes, delta_wc, B_tilde, rbar, L, r_cheb, r_dense)
            tab_rms = precompute_table(z_nodes, delta_rms, B_tilde, rbar, L, r_cheb, r_dense)

            rng = np.random.default_rng(np.random.SeedSequence([base_seed + 99, round(rbar * 10000), T]))
            est_s1, est_wc, est_rms, est_wh = [], [], [], []
            lags = np.arange(Lp + 1)
            for _ in range(reps):
                x = EQC.simulate_ar(phi_true[:120], T + 1, rng, sigma=sig_e)
                dp = np.diff(x) + rng.standard_normal(T) * math.sqrt(sF2)
                cov_dp = ERC.acov(np.concatenate([[0.0], dp]), Lp) if False else None
                # Match ERC.acov on dp with unbiased denominator T - h
                d = ERC.acov(dp, Lp) * (T / (T - lags))
                c = np.array([-np.dot(lags[h + 1:] - h, d[h + 1:]) for h in range(L + 1)])
                try:
                    phi_yw = solve(toeplitz(c[:L]), c[1:], assume_a="pos")
                except LinAlgError:
                    phi_yw = None

                if phi_yw is None:
                    est_s1.append(None)
                    est_wc.append(None)
                    est_rms.append(None)
                else:
                    s1, dt1, _ = EQC.post_cut_from_phi(phi_yw, prim, theta, search_floor=floor)
                    s2_wc = stage2_estimate_from_taps(phi_yw, dt1, prim, theta, floor, zhi, tau_T, T, tab_wc)
                    s2_rms = stage2_estimate_from_taps(phi_yw, dt1, prim, theta, floor, zhi, tau_T, T, tab_rms)
                    est_s1.append(None if not np.isfinite(s1) else float(s1))
                    est_wc.append(None if not np.isfinite(s2_wc) else float(s2_wc))
                    est_rms.append(None if not np.isfinite(s2_rms) else float(s2_rms))

                if T <= 500000:
                    phi_wh = whittle_returns_fit(dp, L, prim)
                    s_wh, _, _ = EQC.post_cut_from_phi(phi_wh, prim, theta, search_floor=floor)
                    est_wh.append(None if not np.isfinite(s_wh) else float(s_wh))

            rows.append({
                "T": T,
                "L": L,
                "Lprime": Lp,
                "delta_wc": delta_wc,
                "delta_rms": delta_rms,
                "stage1": summarize_portable(est_s1, S_true, abar),
                "stage2_wc": summarize_portable(est_wc, S_true, abar),
                "stage2_mse": summarize_portable(est_rms, S_true, abar),
                "whittle": summarize_portable(est_wh, S_true, abar) if est_wh else None,
                "seconds": round(time.time() - t_cell, 2),
            })
            print(f"[returns econ1 {rb_label}] T={T:7d} L={L:2d} Lp={Lp:2d} | "
                  f"S1_fb={rows[-1]['stage1']['fallback_share']:.2f} S1_cond={rows[-1]['stage1']['median_conditional']} "
                  f"S2_MSE_cond={rows[-1]['stage2_mse']['median_conditional']}", flush=True)

        suite_out.append({
            "economy": "econ1_baseline_returns",
            "rbar_label": rb_label,
            "rbar": float(rbar),
            "floor": float(floor),
            "S_true": float(S_true),
            "theory_exp_h_half": -float(h_val) / 2.0,
            "theory_exp_gamma_dt_half": -gam_dt / 2.0,
            "theory_exp_gamma_floor_half": -gam_fl / 2.0,
            "rows": rows,
            "total_seconds": round(time.time() - t_start, 2),
        })
    return suite_out


def main():
    cfg = json.loads(CFG_PATH.read_text())
    cfg_sha = hashlib.sha256(CFG_PATH.read_bytes()).hexdigest()
    proto_sha = hashlib.sha256(PROTO_PATH.read_bytes()).hexdigest()
    seed = int(cfg["seed"])

    e1 = cfg["economies"]["econ1_baseline"]
    prim1 = tuple(e1["prim"])
    w1 = np.array(e1["w"], float)
    r1 = np.array([e1["r_center"] + o for o in e1["r_offsets"]], float)

    e2 = cfg["economies"]["econ2_slow"]
    prim2 = tuple(e2["prim"])
    w2 = np.array(e2["w"], float)
    r2 = np.array(e2["r"], float)

    t0 = time.time()
    err1 = run_pricing_error_suite(
        "econ1_baseline", prim1, w1, r1, float(e1["theta"]),
        [("oracle_rbar", float(e1["rbar_oracle"])), ("conservative_rbar", float(e1["rbar_conservative"]))],
        float(e1["mu"]), e1["T_errors"], cfg, seed + 1,
    )
    err2 = run_pricing_error_suite(
        "econ2_slow", prim2, w2, r2, float(e2["theta"]),
        [("oracle_rbar", float(e2["rbar_oracle"])), ("conservative_rbar", float(e2["rbar_conservative"]))],
        float(e2["mu"]), e2["T_errors"], cfg, seed + 2,
    )
    ret1 = run_returns_suite(
        prim1, w1, r1, float(e1["theta"]),
        [("oracle_rbar", float(e1["rbar_oracle"])), ("conservative_rbar", float(e1["rbar_conservative"]))],
        float(e1["mu"]), e1["T_returns"], cfg, seed + 3,
    )

    out = {
        "protocol_version": cfg["protocol_version"],
        "config_sha256": cfg_sha,
        "protocol_sha256": proto_sha,
        "seed": seed,
        "total_runtime_seconds": round(time.time() - t0, 2),
        "pricing_error_suites": err1 + err2,
        "returns_suites": ret1,
    }
    text = json.dumps(out, indent=1, allow_nan=False) + "\n"
    OUT_PATH.write_text(text)
    print(f"Wrote strict RFC-8259 benchmark results to {OUT_PATH} in {out['total_runtime_seconds']}s")


if __name__ == "__main__":
    main()
