"""Development-period checks asked for by the AI referee reports of 28 November 2026 (not registered).

Taiwan development period 2013-01-02 to 2016-12-30 only: the validation and holdout periods are not read. Input: the
`prep` dictionary of p1t_executor.prepare on the development panel, as in P1M. Builds on p1m_core.py, unchanged.

1. Equal impacts. The price equation with class-specific lagged-flow impacts,
   x_t = sum_j a_j x_{t-j} + sum_c kappa_c u_{c,t-1}, and a joint stationary date bootstrap of it and the three class
   rules (the same dates for every equation). Wald test of kappa_F = kappa_T = kappa_D with the bootstrap covariance
   (chi-square, 2 degrees of freedom) and a bootstrap p-value of the centred statistic; intervals for each kappa_c,
   the pairwise differences and the class-specific-impact contributions kappa_c w_c / (1 - r_c).
2. Specifications. The P1M estimates, bootstrap intervals and information measures (Q1: the Whittle rate of the price
   record and the divergence rate of the tagged record against the closest single-memory population) under
   - "baseline": the P1M specification (reproduces Table 3 and the published information numbers);
   - "limit_excluded": rows with a price-limit day at t or t-1 dropped from every equation and from the tagged record;
   - "first_differenced": x replaced by its first difference, limit days excluded (the specification of
     Supplement Table S5);
   - "first_differenced_all_days": x replaced by its first difference, every day kept.
3. Block length. The Table 3 bootstrap with mean block 60 instead of 20.

The ranges Q2/Q3 depend on the data only through the estimates, so they are computed from the returned estimates
outside Colab (p1_dev_ranges.py).
"""
from __future__ import annotations

import numpy as np

import p1m_core as pm

SEED = 20261128
B = 999
CLASSES = pm.CLASSES
SPECS = ("baseline", "limit_excluded", "first_differenced", "first_differenced_all_days")


def _bad_limit(prep):
    lim = np.asarray(prep["limit"], dtype=bool)
    bad = lim.copy()
    bad[:, 1:] |= lim[:, :-1]
    return bad


def spec_prep(prep, spec):
    if spec == "baseline":
        return prep
    q = dict(prep)
    if spec in ("limit_excluded", "first_differenced"):
        q["usable"] = prep["usable"] & ~_bad_limit(prep)
    if spec in ("first_differenced", "first_differenced_all_days"):
        x = prep["x"]
        q["x"] = x - pm.lag(x, 1)
        q["usable"] = q["usable"] & np.isfinite(q["x"]) & np.isfinite(pm.lag(q["x"], 1))
    return q


def _tolist(d):
    return {k: (v.tolist() if hasattr(v, "tolist") else v) for k, v in d.items()}


def spec_measure(prep, mask, spec, B_=B, mean_block=pm.MEAN_BLOCK):
    q = spec_prep(prep, spec)
    eqs = pm.build_equations(q, mask)
    th, stats, ci, nb = pm.estimate(eqs, B_=B_, mean_block=mean_block, seed=SEED)
    st, minroot = pm.stationary(th)
    eff = pm.effects(th)
    q1p = pm.q1_price(th)
    S, ok = pm.tag_filters(q, mask, th)
    common = ok.copy()
    for c in CLASSES:
        common &= eqs[c]["ok"]
    res = []
    for c in CLASSES:
        b = np.array(stats[c]["coef"])
        res.append((eqs[c]["yd"] - eqs[c]["Xd"] @ b)[common])
    Om = np.cov(np.vstack(res))
    q1t = pm.q1_tags(th, S, ok, Om)
    n_pooled = float(eqs["price"]["n"].sum())
    n_st = eqs["price"]["n_stocks"]
    dpy = float(mask.sum()) / 4.0
    Jp = n_pooled * q1p["rate"]
    Jt = n_pooled * q1t["rate"]
    q1 = {"price_rate_per_stock_day": q1p["rate"], "closest_single_memory_price": q1p,
          "tag_rate_per_stock_day": q1t["rate"], "closest_single_memory_tags": q1t,
          "information_ratio_tags_to_prices": q1t["rate"] / q1p["rate"] if q1p["rate"] > 0 else float("inf"),
          "J_whole_panel_prices": Jp, "J_whole_panel_tags": Jt,
          "power_minus_size_bound_prices": float(np.sqrt(Jp / 2)), "power_minus_size_bound_tags": float(np.sqrt(Jt / 2)),
          "pinsker_stock_days_prices": pm.pinsker_days(q1p["rate"]), "pinsker_stock_days_tags": pm.pinsker_days(q1t["rate"]),
          "years_prices_one_stock_at_least": pm.pinsker_days(q1p["rate"]) / dpy,
          "years_prices_whole_panel_at_least": pm.pinsker_days(q1p["rate"]) / (dpy * n_st),
          "years_tags_one_stock_at_least": pm.pinsker_days(q1t["rate"]) / dpy,
          "years_tags_whole_panel_at_least": pm.pinsker_days(q1t["rate"]) / (dpy * n_st),
          "residual_cov": Om.tolist()}
    per_stock = eqs["price"]["ok"].sum(1)
    return {"spec": spec, "theta": _tolist(th), "stationary": st, "min_root_modulus": minroot,
            "effects": {"H": eff["H"].tolist(), "U": eff["U"], "S": eff["S"]}, "equations": stats,
            "bootstrap": {"B_used": nb, "mean_block": mean_block, "seed": SEED, "ci": ci},
            "records": {"pooled_stock_days": n_pooled, "median_stock_days": float(np.median(per_stock[per_stock > 0])),
                        "n_stocks": n_st, "days_per_year": dpy},
            "Q1": q1}


def equal_impact(prep, mask, B_=B, mean_block=pm.MEAN_BLOCK):
    from scipy.stats import chi2
    eqs = pm.build_equations(prep, mask)
    p = pm.P_LAGS
    keys = list(CLASSES) + ["price_by_class"]

    def vec(bb):
        kc = np.asarray(bb["price_by_class"][p:p + 3])
        r = np.array([bb[c][0] for c in CLASSES])
        w = np.array([bb[c][1] for c in CLASSES])
        H = kc * w / (1 - r)
        return np.r_[kc, kc[0] - kc[1], kc[0] - kc[2], kc[1] - kc[2], H, H.sum(), np.sum(bb["price_by_class"][:p])]

    point = {k: pm.ols_from(eqs[k])[0] for k in keys}
    pv = vec(point)
    T = len(eqs["price_by_class"]["n"])
    rng = np.random.default_rng(SEED)
    draws = []
    for _ in range(B_):
        idx = pm.stationary_indices(T, mean_block, rng)
        try:
            draws.append(vec({k: pm.ols_from(eqs[k], idx)[0] for k in keys}))
        except np.linalg.LinAlgError:
            continue
    draws = np.array(draws)
    names = [f"kappa_{c}" for c in CLASSES] + ["kappa_F_minus_T", "kappa_F_minus_D", "kappa_T_minus_D"] + \
            [f"H_{c}_class_impact" for c in CLASSES] + ["U_class_impact", "sum_a_class_impact"]
    ci = {n: {"est": float(pv[j]), "se": float(draws[:, j].std(ddof=1)),
              "ci95": [float(np.percentile(draws[:, j], 2.5)), float(np.percentile(draws[:, j], 97.5))]}
          for j, n in enumerate(names)}
    d = pv[3:5]
    V = np.cov(draws[:, 3:5].T)
    Vi = np.linalg.inv(V)
    W = float(d @ Vi @ d)
    cent = draws[:, 3:5] - d
    Wb = np.einsum("bi,ij,bj->b", cent, Vi, cent)
    _, s2, r2 = pm.ols_from(eqs["price_by_class"])
    return {"mean_block": mean_block, "B_used": int(len(draws)), "seed": SEED, "ci": ci,
            "wald_equal_impacts": W, "df": 2, "p_chi2": float(chi2.sf(W, 2)),
            "p_bootstrap": float((1 + np.sum(Wb >= W)) / (1 + len(Wb))),
            "price_by_class_R2": r2, "price_by_class_sigma2": s2,
            "rows": int(eqs["price_by_class"]["n"].sum())}


def run_all(prep, mask, B_=B):
    out = {"specs": {}, "equal_impact": {}, "block60": None}
    for spec in SPECS:
        out["specs"][spec] = spec_measure(prep, mask, spec, B_=B_)
    for mb in (20, 60):
        out["equal_impact"][f"block{mb}"] = equal_impact(prep, mask, B_=B_, mean_block=mb)
    eqs = pm.build_equations(prep, mask)
    th, stats, ci, nb = pm.estimate(eqs, B_=B_, mean_block=60, seed=SEED)
    out["block60"] = {"theta": _tolist(th), "bootstrap": {"B_used": nb, "mean_block": 60, "seed": SEED, "ci": ci}}
    return out
