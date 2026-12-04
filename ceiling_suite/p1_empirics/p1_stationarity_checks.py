"""Stationarity and specification checks for the Taiwan pipeline (master plan of 4 December 2026, Fix 11).

Post hoc, not registered. The registered pipeline (p1t_executor.py, p1m_core.py) is used as it is and is not changed.
Part A uses no market data. Part B needs the development panel (2013-01-02 to 2016-12-30); it is run by
P1_Stationarity_Colab.ipynb on the cached responses in the authors' Drive folder and reads nothing after 2016.

Part A (local; `python p1_stationarity_checks.py` writes results/p1_stationarity_local.json, once).
  A1 Placebo. Synthetic panels with no feedback (class flows are noise independent of prices) pass through the exact
     preprocessing (p1t_executor.prepare: market-reference basis minus its trailing 60-day mean; flows over mean
     volume) and the exact estimator (p1m_core.build_equations and ols_from, stock fixed effects, five price lags).
     Designs, fixed before any value was computed:
       rw_trailing     log price is a random walk; registered preprocessing;
       rw_differenced  the same panels; the pricing-error proxy replaced by its first difference
                       (p1_dev_checks.spec_prep, "first_differenced_all_days");
       wn_trailing     log price is white noise around a constant; registered preprocessing.
     300 stocks, 982 days (the development panel's size), 20 panels per design, seed 20261204. The index is
     constant, so the estimated betas are zero and the stock's own noise is the only input. (A smoke run with another
     seed and a small panel had a random-walk index: the estimated betas then leak a small random-walk component
     into a white-noise level. That is a property of such a synthetic design and not of the filter, and the design
     was simplified before the official run.)
     Rule for T11.1, fixed before the run: PASS if |mean over panels of sum_{j=1..5} a_j| < 0.02 in rw_differenced,
     the cleaned pipeline on a price with a unit root and no feedback. The other two designs are reported with the
     same statistic; wn_trailing is the test as the plan words it (white noise through the registered pipeline).
  A2 What first-differencing does to a level response. The level model at the saved development-period baseline
     estimates (results/p1_dev_checks_results.json: five price lags, kappa, the three rules, residual variances) is
     simulated, 300 stocks and 982 days after a burn-in of 300, 20 panels, seed 20261205, and both specifications are
     estimated on it. Reported: the first-differenced estimates the level model implies, beside the saved
     development-period first-differenced estimates. Reading fixed before the run: the sign change of the foreign
     response is "what over-differencing a level response produces" only if the simulated first-differenced foreign
     response is negative.

  A3 Two horizons (`--a3`; writes results/p1_stationarity_horizon.json, once). The saved development-period
     distributed-lag estimates (results/p1m_a1_partB_results.json, primary run: ten lags of the proxy and
     second-order autoregressive errors for each class) are taken as the economy: the price equation is the saved
     baseline's (five lags, kappa), the rule residuals have the saved variances and the baseline's residual
     correlations. 300 stocks, 982 days after a burn-in of 300, 20 panels, seed 20261206. The registered level
     specification and the first-differenced specification are estimated on it. Reading fixed before the run: the
     two-horizon reading "accounts for the two saved foreign estimates" if the simulated foreign response has the
     sign of the saved development estimate in both specifications and its mean over panels lies inside the saved
     95% interval in both. The same comparison is reported for trusts and dealers and is not part of the rule.

Part B (functions of `prep`; development data only).
  B1 per_stock_tests: per stock and class, the augmented Dickey-Fuller test (constant, lag by AIC) and the KPSS test
     (constant, automatic lags) on the class flow, and the rule's persistence r from the stock's own regression,
     under the registered proxy and its first difference. Also the two tests on the proxy and on its first
     difference. Rule for T11.2, fixed here: PASS if, for every class, more than 90% of stocks have |r| < 1 and an
     ADF p-value below 0.05 in the first-differenced specification.
  B2 encompassing: pooled rule with both terms, u_t = r u_{t-1} + c1 x_{t-1} + c2 x_{t-2}, so that the response to
     the level is c1 + c2 and the response to the last change is -c2; stationary date bootstrap.
  B3 local_projections: the response of each class's flow at lags 0, 1, 2, 3, 5 to a one-day change of the proxy,
     controlling for the lagged flow and five lagged changes; stationary date bootstrap.
  B4 innovations: the rules with the proxy replaced by the residual of the five-lag price equation. Rule for T11.3,
     fixed here: PASS if the foreign response has the same sign under the registered level proxy and under the
     innovations, with both 95% intervals excluding zero.
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

import numpy as np

import p1_dev_checks as dc
import p1m_core as pm
import p1t_executor as ex

HERE = Path(__file__).resolve().parent
OUT = HERE / "results" / "p1_stationarity_local.json"
SAVED = HERE / "results" / "p1_dev_checks_results.json"
OUT_A3 = HERE / "results" / "p1_stationarity_horizon.json"
SAVED_DL = HERE / "results" / "p1m_a1_partB_results.json"
N_STOCKS, N_DAYS, N_PANELS = 300, 982, 20
SEED_A1, SEED_A2, SEED_A3 = 20261204, 20261205, 20261206
FLOW_SD = {"Foreign": 0.25, "Trust": 0.09, "Dealers": 0.118}
CLASSES = pm.CLASSES
LAGS_LP = (0, 1, 2, 3, 5)
B_BOOT = 999


# ----------------------------------------------------------------------------------------------------------------
# Part A1. Placebo through the exact pipeline
# ----------------------------------------------------------------------------------------------------------------

def synthetic_panel(rng, kind, n=N_STOCKS, T=N_DAYS, sd=0.02, sd_market=0.0):
    """A Panel with no feedback: class flows are noise independent of prices. kind 'rw': log price is a random
    walk; kind 'wn': log price is white noise around a constant. The index is constant unless sd_market > 0."""
    dates = [f"2013{1 + t // 28:02d}{1 + t % 28:02d}" if t < 336 else f"3{t:07d}" for t in range(T)]
    codes = [f"{1000 + i}" for i in range(n)]
    market = np.cumsum(rng.normal(0, sd_market, T))
    e = rng.normal(0, sd, (n, T))
    own = np.cumsum(e, axis=1) if kind == "rw" else e
    close = 50.0 * np.exp(market[None, :] + own)
    vol = np.full((n, T), 1.0e6)
    flows = {k: np.zeros((n, T)) for k in ex.T86_FIELDS}
    flows["foreign_ex"] = rng.normal(0, FLOW_SD["Foreign"], (n, T)) * 1.0e6
    flows["trust"] = rng.normal(0, FLOW_SD["Trust"], (n, T)) * 1.0e6
    flows["dealer_total"] = rng.normal(0, FLOW_SD["Dealers"], (n, T)) * 1.0e6
    flows["dealer_own"] = flows["dealer_total"].copy()
    flows["total3"] = flows["foreign_ex"] + flows["trust"] + flows["dealer_total"]
    return ex.Panel(dates, codes, vol, vol * close, close, np.zeros((n, T), bool), flows, 100.0 * np.exp(market))


def point_estimates(prep, mask, spec="baseline"):
    """The registered estimator's point estimates under a specification of p1_dev_checks."""
    q = dc.spec_prep(prep, spec)
    eqs = pm.build_equations(q, mask)
    th = pm.theta_from({k: pm.ols_from(eqs[k])[0] for k in list(CLASSES) + ["price"]})
    eff = pm.effects(th)
    return {"sum_a": float(th["a"].sum()), "a1": float(th["a"][0]), "kappa": float(th["kappa"]),
            "r": th["r"].tolist(), "w": th["w"].tolist(), "H": eff["H"].tolist(), "U": eff["U"]}


def summarize(rows):
    keys = ("sum_a", "a1", "kappa", "U")
    out = {k: {"mean": float(np.mean([r[k] for r in rows])), "sd": float(np.std([r[k] for r in rows], ddof=1))}
           for k in keys}
    for k in ("r", "w", "H"):
        v = np.array([r[k] for r in rows])
        out[k] = {"mean": v.mean(0).tolist(), "sd": v.std(0, ddof=1).tolist()}
    out["panels"] = len(rows)
    return out


def part_a1(n_panels=N_PANELS, n=N_STOCKS, T=N_DAYS, seed=SEED_A1):
    rng = np.random.default_rng(seed)
    rows = {"rw_trailing": [], "rw_differenced": [], "wn_trailing": []}
    mask = np.ones(T, bool)
    for _ in range(n_panels):
        prep = ex.prepare(synthetic_panel(rng, "rw", n, T), mask)
        rows["rw_trailing"].append(point_estimates(prep, mask, "baseline"))
        rows["rw_differenced"].append(point_estimates(prep, mask, "first_differenced_all_days"))
        prep = ex.prepare(synthetic_panel(rng, "wn", n, T), mask)
        rows["wn_trailing"].append(point_estimates(prep, mask, "baseline"))
    out = {k: summarize(v) for k, v in rows.items()}
    out["trailing_window"] = 60
    out["random_walk_first_order_value"] = 118.0 / 121.0          # the value in the paper's footnote
    out["T11_1_statistic"] = abs(out["rw_differenced"]["sum_a"]["mean"])
    out["T11_1_passed"] = bool(out["T11_1_statistic"] < 0.02)
    out["wn_trailing_below_0_02"] = bool(abs(out["wn_trailing"]["sum_a"]["mean"]) < 0.02)
    out["rw_trailing_below_0_02"] = bool(abs(out["rw_trailing"]["sum_a"]["mean"]) < 0.02)
    return out


# ----------------------------------------------------------------------------------------------------------------
# Part A2. The level model at the saved estimates, estimated in first differences
# ----------------------------------------------------------------------------------------------------------------

def saved_baseline():
    d = json.loads(SAVED.read_text())
    assert d["period"] == ["20130102", "20161230"], "the saved results are not the development period"
    b, f, fl = d["specs"]["baseline"], d["specs"]["first_differenced_all_days"], d["specs"]["first_differenced"]
    return d, b, f, fl


def simulate_level_model(rng, th, sig2_price, cov_flows, n=N_STOCKS, T=N_DAYS, burn=300):
    """x_t = sum_j a_j x_{t-j} + kappa U_{t-1} + eps_t, u_{c,t} = r_c u_{c,t-1} + w_c x_{t-1} + eta_{c,t}."""
    a, kappa = np.asarray(th["a"]), th["kappa"]
    r, w = np.asarray(th["r"]), np.asarray(th["w"])
    p = len(a)
    L = np.linalg.cholesky(np.asarray(cov_flows))
    total = T + burn
    x = np.zeros((n, total))
    u = np.zeros((n, 3, total))
    eps = rng.normal(0, np.sqrt(sig2_price), (n, total))
    for t in range(p, total):
        eta = rng.standard_normal((n, 3)) @ L.T
        x[:, t] = x[:, t - p:t][:, ::-1] @ a + kappa * u[:, :, t - 1].sum(1) + eps[:, t]
        u[:, :, t] = u[:, :, t - 1] * r + x[:, t - 1][:, None] * w + eta
    x, u = x[:, burn:], u[:, :, burn:]
    usable = np.zeros((n, T), bool)
    usable[:, 1:-1] = True
    return {"x": x, "u": {"Foreign": u[:, 0], "Trust": u[:, 1], "DealerTotal": u[:, 2]}, "usable": usable,
            "U": np.arange(n), "limit": np.zeros((n, T))}


def part_a2(n_panels=N_PANELS, n=N_STOCKS, T=N_DAYS, seed=SEED_A2):
    d, b, f, fl = saved_baseline()
    th = b["theta"]
    rng = np.random.default_rng(seed)
    mask = np.ones(T, bool)
    level, diff = [], []
    for _ in range(n_panels):
        prep = simulate_level_model(rng, th, b["equations"]["price"]["sigma2"], b["Q1"]["residual_cov"], n, T)
        level.append(point_estimates(prep, mask, "baseline"))
        diff.append(point_estimates(prep, mask, "first_differenced_all_days"))
    sim_level, sim_diff = summarize(level), summarize(diff)
    saved = lambda s: {"w": s["theta"]["w"], "r": s["theta"]["r"], "kappa": s["theta"]["kappa"], "H": s["effects"]["H"],
                       "U": s["effects"]["U"], "sum_a": float(np.sum(s["theta"]["a"])),
                       "w_Foreign_ci95": s["bootstrap"]["ci"]["w_Foreign"]["ci95"]}
    wf = sim_diff["w"]["mean"][0]
    return {"truth": {"a": th["a"], "kappa": th["kappa"], "r": th["r"], "w": th["w"],
                      "sigma2_price": b["equations"]["price"]["sigma2"]},
            "simulated_level_spec": sim_level, "simulated_first_differenced_spec": sim_diff,
            "saved_development_baseline": saved(b), "saved_development_first_differenced_all_days": saved(f),
            "saved_development_first_differenced_limit_days_excluded": saved(fl),
            "simulated_foreign_response_in_differences": wf,
            "ratio_to_level_response": wf / th["w"][0],
            "sign_change_is_what_over_differencing_produces": bool(wf < 0)}


# ----------------------------------------------------------------------------------------------------------------
# Part A3. The saved distributed-lag estimates as the economy, estimated in levels and in first differences
# ----------------------------------------------------------------------------------------------------------------

def implied_change_response(beta):
    """sum_j beta_j x_{t-j} = (sum beta) x_{t-1} - sum_{j>=2} (sum_{k>=j} beta_k) (x_{t-j+1} - x_{t-j}):
    the coefficient on yesterday's change x_{t-1} - x_{t-2} is -sum_{k>=2} beta_k."""
    return -float(np.sum(beta[1:]))


def simulate_distributed_lag(rng, a, kappa, beta, phi, sig2_price, cov_eta, n=N_STOCKS, T=N_DAYS, burn=300):
    """x_t = sum_j a_j x_{t-j} + kappa U_{t-1} + eps_t;
    u_{c,t} = sum_{j=1..J} beta_{c,j} x_{t-j} + e_{c,t},  e_{c,t} = phi_{c,1} e_{c,t-1} + phi_{c,2} e_{c,t-2} + eta_{c,t}."""
    a, beta, phi = np.asarray(a), np.asarray(beta), np.asarray(phi)
    p, J = len(a), beta.shape[1]
    L = np.linalg.cholesky(np.asarray(cov_eta))
    total = T + burn
    x = np.zeros((n, total))
    u = np.zeros((n, 3, total))
    e = np.zeros((n, 3, total))
    eps = rng.normal(0, np.sqrt(sig2_price), (n, total))
    for t in range(max(p, J), total):
        eta = rng.standard_normal((n, 3)) @ L.T
        x[:, t] = x[:, t - p:t][:, ::-1] @ a + kappa * u[:, :, t - 1].sum(1) + eps[:, t]
        e[:, :, t] = phi[:, 0] * e[:, :, t - 1] + phi[:, 1] * e[:, :, t - 2] + eta
        u[:, :, t] = x[:, t - J:t][:, ::-1] @ beta.T + e[:, :, t]
    x, u = x[:, burn:], u[:, :, burn:]
    usable = np.zeros((n, T), bool)
    usable[:, 1:-1] = True
    return {"x": x, "u": {"Foreign": u[:, 0], "Trust": u[:, 1], "DealerTotal": u[:, 2]}, "usable": usable,
            "U": np.arange(n), "limit": np.zeros((n, T))}


def part_a3(n_panels=N_PANELS, n=N_STOCKS, T=N_DAYS, seed=SEED_A3):
    d, b, f, fl = saved_baseline()
    dl = json.loads(SAVED_DL.read_text())
    assert dl["period"] == ["20130102", "20161230"], "the saved distributed-lag results are not the development period"
    run = dl["runs"]["primary"]
    assert run["dealer_series"] == "DealerTotal" and run["J"] == 10 and run["ar_order"] == 2
    beta = np.array([run["rules"][c]["beta"] for c in CLASSES])
    phi = np.array([run["rules"][c]["phi"] for c in CLASSES])
    var = np.array([run["rules"][c]["sigma2_eta"] for c in CLASSES])
    cov0 = np.asarray(b["Q1"]["residual_cov"])
    corr = cov0 / np.sqrt(np.outer(np.diag(cov0), np.diag(cov0)))
    cov = corr * np.sqrt(np.outer(var, var))
    th = b["theta"]
    rng = np.random.default_rng(seed)
    mask = np.ones(T, bool)
    level, diff = [], []
    for _ in range(n_panels):
        prep = simulate_distributed_lag(rng, th["a"], th["kappa"], beta, phi, b["equations"]["price"]["sigma2"],
                                        cov, n, T)
        level.append(point_estimates(prep, mask, "baseline"))
        diff.append(point_estimates(prep, mask, "first_differenced_all_days"))
    sim_level, sim_diff = summarize(level), summarize(diff)
    by_class = {}
    for k, c in enumerate(CLASSES):
        row = {"beta_1": float(beta[k, 0]), "sum_beta": float(beta[k].sum()),
               "sum_beta_ci95": run["bootstrap"]["ci"][f"sum_beta_{c}"]["ci95"],
               "implied_response_to_last_change": implied_change_response(beta[k]),
               "implied_response_other_runs": {name: implied_change_response(np.array(r["rules"][c]["beta"]))
                                               for name, r in dl["runs"].items()},
               "sum_beta_other_runs": {name: float(np.sum(r["rules"][c]["beta"])) for name, r in dl["runs"].items()}}
        for name, sim, saved in (("level", sim_level, b), ("first_differenced", sim_diff, f)):
            ci = saved["bootstrap"]["ci"][f"w_{c}"]
            m = sim["w"]["mean"][k]
            row[name] = {"simulated_mean": m, "simulated_sd": sim["w"]["sd"][k], "saved": ci["est"],
                         "saved_ci95": ci["ci95"], "same_sign": bool(np.sign(m) == np.sign(ci["est"])),
                         "inside_saved_ci95": bool(ci["ci95"][0] <= m <= ci["ci95"][1])}
        ci = f["bootstrap"]["ci"][f"w_{c}"]["ci95"]
        row["implied_inside_first_differenced_ci95"] = bool(ci[0] <= row["implied_response_to_last_change"] <= ci[1])
        ci = fl["bootstrap"]["ci"][f"w_{c}"]
        row["first_differenced_limit_days_excluded"] = {"saved": ci["est"], "saved_ci95": ci["ci95"]}
        by_class[c] = row
    fo = by_class["Foreign"]
    accounts = all(fo[s]["same_sign"] and fo[s]["inside_saved_ci95"] for s in ("level", "first_differenced"))
    return {"economy": {"a": th["a"], "kappa": th["kappa"], "beta": beta.tolist(), "phi": phi.tolist(),
                        "sigma2_eta": var.tolist(), "sigma2_price": b["equations"]["price"]["sigma2"],
                        "source": "p1m_a1_partB_results.json, primary run; p1_dev_checks_results.json, baseline"},
            "simulated_level_spec": sim_level, "simulated_first_differenced_spec": sim_diff, "by_class": by_class,
            "panels": n_panels, "stocks": n, "days": T, "seed": seed,
            "two_horizon_reading_accounts_for_the_foreign_estimates": bool(accounts)}


# ----------------------------------------------------------------------------------------------------------------
# Part B. Functions of the development panel's `prep` (run in Colab)
# ----------------------------------------------------------------------------------------------------------------

def _series(prep, mask, i, arr):
    ok = prep["usable"][i] & mask & np.isfinite(arr[i])
    return arr[i][ok]


def _own_rule(u, sig):
    """Per-stock rule u_t = c + r u_{t-1} + w s_{t-1}; rows with any missing value are dropped."""
    y, l1, s1 = u[1:], u[:-1], sig[:-1]
    ok = np.isfinite(y) & np.isfinite(l1) & np.isfinite(s1)
    if ok.sum() < 100:
        return np.nan, np.nan
    X = np.column_stack([np.ones(ok.sum()), l1[ok], s1[ok]])
    b = np.linalg.lstsq(X, y[ok], rcond=None)[0]
    return float(b[1]), float(b[2])


def per_stock_tests(prep, mask, min_obs=200):
    import warnings
    from statsmodels.tsa.stattools import adfuller, kpss
    x = prep["x"]
    dx = x - pm.lag(x, 1)
    u = pm.class_flows(prep)
    series = {**{c: u[c] for c in CLASSES}, "proxy": x, "proxy_differenced": dx}
    rows = {k: {"adf_p": [], "kpss_p": []} for k in series}
    rules = {spec: {c: [] for c in CLASSES} for spec in ("level", "differenced")}
    used = 0
    for i in prep["U"]:
        ys = {k: _series(prep, mask, i, a) for k, a in series.items()}
        if min(len(v) for v in ys.values()) < min_obs:
            continue
        used += 1
        for k, y in ys.items():
            if np.std(y) == 0:
                rows[k]["adf_p"].append(np.nan)
                rows[k]["kpss_p"].append(np.nan)
                continue
            rows[k]["adf_p"].append(float(adfuller(y, regression="c", autolag="AIC")[1]))
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                rows[k]["kpss_p"].append(float(kpss(y, regression="c", nlags="auto")[1]))
        keep = mask & prep["usable"][i]
        for c in CLASSES:
            uc = np.where(keep, u[c][i], np.nan)
            rules["level"][c].append(_own_rule(uc, np.where(keep, x[i], np.nan))[0])
            rules["differenced"][c].append(_own_rule(uc, np.where(keep, dx[i], np.nan))[0])
    out = {"stocks": used, "min_obs": min_obs, "series": {}, "rules": {}}
    for k, v in rows.items():
        a, kp = np.array(v["adf_p"]), np.array(v["kpss_p"])
        out["series"][k] = {"share_adf_p_below_0_05": float(np.nanmean(a < 0.05)),
                            "share_kpss_p_above_0_05": float(np.nanmean(kp > 0.05)),
                            "median_adf_p": float(np.nanmedian(a)), "adf_p": a.tolist(), "kpss_p": kp.tolist()}
    passed = True
    for spec, by in rules.items():
        out["rules"][spec] = {}
        for c in CLASSES:
            r = np.array(by[c])
            adf = np.array(rows[c]["adf_p"])
            both = float(np.nanmean((np.abs(r) < 1) & (adf < 0.05)))
            out["rules"][spec][c] = {"share_abs_r_below_1": float(np.nanmean(np.abs(r) < 1)),
                                     "share_abs_r_below_1_and_adf": both,
                                     "r_quantiles_05_50_95": np.nanquantile(r, [0.05, 0.5, 0.95]).tolist()}
            if spec == "differenced":
                passed &= both > 0.90
    out["T11_2_passed"] = bool(passed)
    return out


def _boot(moms, fun, T, B_=B_BOOT, mean_block=pm.MEAN_BLOCK, seed=20261204):
    """Stationary date bootstrap of a function of the per-date moment sums."""
    point = fun(None)
    rng = np.random.default_rng(seed)
    draws = []
    for _ in range(B_):
        idx = pm.stationary_indices(T, mean_block, rng)
        try:
            draws.append(fun(idx))
        except np.linalg.LinAlgError:
            continue
    draws = np.array(draws)
    return [{"est": float(p), "ci95": [float(np.percentile(draws[:, j], 2.5)), float(np.percentile(draws[:, j], 97.5))],
             "se": float(draws[:, j].std(ddof=1))} for j, p in enumerate(point)]


def _base(prep, mask):
    return prep["usable"] & pm.universe_mask(prep, prep["x"].shape[1]) & mask[None, :]


def encompassing(prep, mask, B_=B_BOOT):
    """u_t = r u_{t-1} + c1 x_{t-1} + c2 x_{t-2}: response to the level c1 + c2, response to the last change -c2."""
    x, u, base = prep["x"], pm.class_flows(prep), _base(prep, mask)
    out = {}
    for c in CLASSES:
        mom = pm.fe_moments(u[c], [pm.lag(u[c], 1), pm.lag(x, 1), pm.lag(x, 2)], base)

        def fun(idx, mom=mom):
            b = pm.ols_from(mom, idx)[0]
            return np.array([b[0], b[1] + b[2], -b[2]])
        r, wl, wd = _boot(mom, fun, len(mom["n"]), B_)
        out[c] = {"r": r, "response_to_level": wl, "response_to_last_change": wd, "rows": int(mom["n"].sum())}
    return out


def local_projections(prep, mask, B_=B_BOOT, lags=LAGS_LP, p=pm.P_LAGS):
    """Response of u_{t+h} to the proxy's change at t, given u_{t-1} and the changes at t-1..t-p."""
    x, u, base = prep["x"], pm.class_flows(prep), _base(prep, mask)
    dx = x - pm.lag(x, 1)
    controls = [pm.lag(dx, j) for j in range(1, p + 1)]
    out = {}
    for c in CLASSES:
        out[c] = {}
        for h in lags:
            lead = np.full(u[c].shape, np.nan)
            if h == 0:
                lead = u[c].copy()
            else:
                lead[:, :-h] = u[c][:, h:]
            mom = pm.fe_moments(lead, [dx, pm.lag(u[c], 1)] + controls, base)
            out[c][str(h)] = _boot(mom, lambda idx, mom=mom: pm.ols_from(mom, idx)[0][:1], len(mom["n"]), B_)[0]
    return out


def innovations(prep, mask, B_=B_BOOT, p=pm.P_LAGS):
    """Rules with the proxy replaced by the residual of its five-lag equation (stock fixed effects)."""
    x, u, base = prep["x"], pm.class_flows(prep), _base(prep, mask)
    mom = pm.fe_moments(x, [pm.lag(x, j) for j in range(1, p + 1)], base)
    b = pm.ols_from(mom)[0]
    fit = sum(b[j - 1] * pm.lag(x, j) for j in range(1, p + 1))
    ok = mom["ok"]
    cnt = np.maximum(ok.sum(1), 1)
    res = np.where(ok, x - fit, np.nan)
    res = res - (np.where(ok, res, 0).sum(1) / cnt)[:, None]
    out = {"price_lags": b.tolist()}
    for c in CLASSES:
        m2 = pm.fe_moments(u[c], [pm.lag(u[c], 1), pm.lag(res, 1)], base)
        r, w = _boot(m2, lambda idx, m2=m2: pm.ols_from(m2, idx)[0], len(m2["n"]), B_)
        out[c] = {"r": r, "w": w, "rows": int(m2["n"].sum())}
    return out


def level_rules(prep, mask, B_=B_BOOT, spec="baseline"):
    q = dc.spec_prep(prep, spec)
    eqs = pm.build_equations(q, mask)
    out = {}
    for c in CLASSES:
        r, w = _boot(eqs[c], lambda idx, m=eqs[c]: pm.ols_from(m, idx)[0], len(eqs[c]["n"]), B_)
        out[c] = {"r": r, "w": w}
    return out


def run_part_b(prep, mask, B_=B_BOOT):
    lev = level_rules(prep, mask, B_, "baseline")
    dif = level_rules(prep, mask, B_, "first_differenced_all_days")
    inn = innovations(prep, mask, B_)
    excl = lambda v: v["ci95"][0] > 0 or v["ci95"][1] < 0
    a, b = lev["Foreign"]["w"], inn["Foreign"]["w"]
    same = np.sign(a["est"]) == np.sign(b["est"]) and excl(a) and excl(b)
    return {"per_stock": per_stock_tests(prep, mask), "rules_level": lev, "rules_first_differenced": dif,
            "rules_innovations": inn, "encompassing": encompassing(prep, mask, B_),
            "local_projections": local_projections(prep, mask, B_),
            "T11_3": {"foreign_w_level": a, "foreign_w_innovations": b, "foreign_w_first_differenced":
                      dif["Foreign"]["w"], "passed": bool(same)}}


def main_a3():
    if "--smoke" in sys.argv:
        out_path = Path(sys.argv[sys.argv.index("--smoke") + 1])
        res = part_a3(2, 60, 400, 97)
        res["smoke"] = True
    elif "--reproduce" in sys.argv:
        out_path = Path(sys.argv[sys.argv.index("--reproduce") + 1])
        res = part_a3()
        res["smoke"] = False
    else:
        if OUT_A3.exists():
            sys.exit("results file exists; the run is made once (use --a3 --reproduce PATH to repeat it elsewhere)")
        out_path = OUT_A3
        res = part_a3()
        res["smoke"] = False
    res.update(analysis="Fix 11 stationarity checks, part A3 (no market data beyond saved development estimates); "
                        "post hoc, not registered", numpy=np.__version__,
               computed_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
    out_path.write_text(json.dumps(res, indent=1))
    for c, row in res["by_class"].items():
        print(c, "implied response to the last change", round(row["implied_response_to_last_change"], 4),
              "| level: simulated", round(row["level"]["simulated_mean"], 4), "saved", round(row["level"]["saved"], 4),
              "inside", row["level"]["inside_saved_ci95"],
              "| first-differenced: simulated", round(row["first_differenced"]["simulated_mean"], 4),
              "saved", round(row["first_differenced"]["saved"], 4), "inside", row["first_differenced"]["inside_saved_ci95"])
    print("two-horizon reading accounts for the two saved foreign estimates:",
          res["two_horizon_reading_accounts_for_the_foreign_estimates"])


def main():
    if "--a3" in sys.argv:
        return main_a3()
    if "--smoke" in sys.argv:
        out_path = Path(sys.argv[sys.argv.index("--smoke") + 1])
        res = {"smoke": True, "A1": part_a1(2, 60, 400, 99), "A2": part_a2(2, 60, 400, 98)}
    elif "--reproduce" in sys.argv:
        out_path = Path(sys.argv[sys.argv.index("--reproduce") + 1])
        res = {"smoke": False, "A1": part_a1(), "A2": part_a2()}
    else:
        if OUT.exists():
            sys.exit("results file exists; the local run is made once (use --reproduce PATH to repeat it elsewhere)")
        out_path = OUT
        res = {"smoke": False, "A1": part_a1(), "A2": part_a2()}
    res.update(analysis="Fix 11 stationarity checks, part A (no market data); post hoc, not registered",
               numpy=np.__version__, computed_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
    out_path.write_text(json.dumps(res, indent=1))
    a1, a2 = res["A1"], res["A2"]
    for k in ("rw_trailing", "rw_differenced", "wn_trailing"):
        print(k, "sum of five price lags", a1[k]["sum_a"], "feedback U", a1[k]["U"])
    print("T11.1", "PASS" if a1["T11_1_passed"] else "FAIL", a1["T11_1_statistic"])
    print("A2 simulated first-differenced foreign response", a2["simulated_foreign_response_in_differences"],
          "saved development estimate", a2["saved_development_first_differenced_all_days"]["w"][0],
          "over-differencing produces the sign change:", a2["sign_change_is_what_over_differencing_produces"])


if __name__ == "__main__":
    main()
