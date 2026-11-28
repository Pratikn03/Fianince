"""Synthetic test of p1_dev_checks.py: panels from the P1M closed loop, with equal or unequal class impacts."""
import json
import time

import numpy as np

import p1_dev_checks as dc

P1M = json.load(open("results/p1m_results.json"))["runs"]["primary"]


def synth(kappas, N=80, T=982, seed=1):
    rng = np.random.default_rng(seed)
    th = P1M["theta"]
    a = np.array(th["a"]); r = np.array(th["r"]); w = np.array(th["w"])
    s2x = P1M["equations"]["price"]["sigma2"]
    s2u = np.array([P1M["equations"][c]["sigma2"] for c in ("Foreign", "Trust", "Dealers")])
    burn = 300; TT = T + burn
    x = np.zeros((N, TT)); u = np.zeros((3, N, TT))
    for t in range(1, TT):
        x[:, t] = sum(a[j] * x[:, t - 1 - j] for j in range(5) if t - 1 - j >= 0) + \
            np.tensordot(kappas, u[:, :, t - 1], 1) + rng.normal(0, np.sqrt(s2x), N)
        u[:, :, t] = r[:, None] * u[:, :, t - 1] + w[:, None] * x[:, t - 1] + rng.normal(0, 1, (3, N)) * np.sqrt(s2u)[:, None]
    x = x[:, burn:]; u = u[:, :, burn:]
    lim = (rng.random((N, T)) < 0.01).astype(float)
    us = np.ones((N, T), bool); us[:, :2] = False; us[:, -1] = False
    return {"x": x, "u": {"Foreign": u[0], "Trust": u[1], "DealerTotal": u[2]}, "limit": lim, "usable": us,
            "U": np.arange(N)}


k = P1M["theta"]["kappa"]
res = {}
for label, kap in (("equal", np.array([k, k, k])), ("unequal", np.array([k, 4 * k, -k]))):
    t0 = time.time()
    prep = synth(kap)
    mask = np.ones(prep["x"].shape[1], bool)
    out = dc.run_all(prep, mask, B_=99)
    b = out["specs"]["baseline"]
    ei = out["equal_impact"]["block20"]
    res[label] = {"seconds": time.time() - t0, "kappa_true": kap.tolist(),
                  "kappa_class": [ei["ci"][f"kappa_{c}"]["est"] for c in ("Foreign", "Trust", "Dealers")],
                  "p_chi2": ei["p_chi2"], "p_bootstrap": ei["p_bootstrap"],
                  "r_hat": b["theta"]["r"], "w_hat": b["theta"]["w"], "kappa_hat": b["theta"]["kappa"],
                  "tag_rate": {s: out["specs"][s]["Q1"]["tag_rate_per_stock_day"] for s in dc.SPECS},
                  "price_rate": {s: out["specs"][s]["Q1"]["price_rate_per_stock_day"] for s in dc.SPECS},
                  "block60_ci_rF": out["block60"]["bootstrap"]["ci"]["r_Foreign"]["ci95"],
                  "block20_ci_rF": b["bootstrap"]["ci"]["r_Foreign"]["ci95"]}
    print(label, json.dumps(res[label], indent=1), flush=True)
ok = res["unequal"]["p_chi2"] < 0.01 and all(np.isfinite(v) for s in res.values() for v in s["tag_rate"].values())
res["passed"] = bool(ok)
json.dump(res, open("test_p1_dev_checks_results.json", "w"), indent=1)
print("PASSED" if ok else "FAILED")
