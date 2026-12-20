"""Estimators and few-cluster inference for PLAN_UNISWAP s.7 (AMENDMENTS A9).

PPML with two-way fixed effects (Newton/IRLS), cluster-robust Wald, wild cluster *score* bootstrap with the null
imposed (Kline & Santos 2012; Webb six-point weights), randomization inference over the treated label, and OLS with
the wild cluster restricted (WCR) bootstrap. Pure numpy.
"""
from __future__ import annotations
import itertools, math
import numpy as np
import pandas as pd
from scipy import stats

WEBB = np.array([-math.sqrt(1.5), -1.0, -math.sqrt(0.5), math.sqrt(0.5), 1.0, math.sqrt(1.5)])


def webb(rng, B, G):
    return WEBB[rng.integers(0, 6, size=(B, G))]


def design(df, regs, fe=("pair", "w")):
    """X = [regs..., FE dummies (pair, week; one week dropped)]; drops FE columns that are all-zero."""
    cols = [df[r].to_numpy(float) for r in regs]
    names = list(regs)
    pairs = pd.Categorical(df[fe[0]])
    for k, c in enumerate(pairs.categories):
        cols.append((pairs.codes == k).astype(float)); names.append(f"fe_p_{c}")
    if len(fe) > 1:
        wk = pd.Categorical(df[fe[1]])
        for k, c in enumerate(wk.categories[1:], start=1):
            cols.append((wk.codes == k).astype(float)); names.append(f"fe_w_{c}")
    X = np.column_stack(cols)
    return X, names


# ------------------------------------------------------------------------------------------------ PPML
def ppml_fit(y, X, offset=None, maxit=200, tol=1e-10, beta0=None):
    n, k = X.shape
    off = np.zeros(n) if offset is None else offset
    b = np.zeros(k) if beta0 is None else beta0.copy()
    if beta0 is None:
        ybar = max(y.mean(), 1e-8)
        # start: intercept-ish via least squares on log(y+ybar)
        b, *_ = np.linalg.lstsq(X, np.log(y + ybar) - off, rcond=None)
    for it in range(maxit):
        eta = np.clip(X @ b + off, -30, 30)
        mu = np.exp(eta)
        g = X.T @ (y - mu)
        H = (X * mu[:, None]).T @ X
        try:
            step = np.linalg.solve(H + 1e-10 * np.eye(k), g)
        except np.linalg.LinAlgError:
            step = np.linalg.lstsq(H, g, rcond=None)[0]
        # damped step
        t = 1.0
        ll0 = np.sum(y * eta - mu)
        for _ in range(30):
            bn = b + t * step
            etan = np.clip(X @ bn + off, -30, 30)
            lln = np.sum(y * etan - np.exp(etan))
            if lln >= ll0 - 1e-12:
                break
            t /= 2
        b = bn
        if np.max(np.abs(t * step)) < tol:
            break
    mu = np.exp(np.clip(X @ b + off, -30, 30))
    return b, mu


def drop_separated(df, y, by="pair"):
    """PPML: pairs whose outcome is zero in all kept observations carry no information (FE -> -inf); drop them."""
    s = df.groupby(by)[y].transform("sum")
    return df[s > 0].copy()


def cluster_vcov(X, resid_w, cl, H):
    """Sandwich with cluster sums of scores X*resid_w; CR1 factor."""
    G = len(np.unique(cl))
    S = pd.DataFrame(X * resid_w[:, None]).groupby(cl).sum().to_numpy()
    meat = S.T @ S
    Hi = np.linalg.pinv(H)
    n, k = X.shape
    return G / (G - 1) * Hi @ meat @ Hi


def ppml(df, y, regs, fe=("pair", "w")):
    d = drop_separated(df, y)
    X, names = design(d, regs, fe)
    yy = d[y].to_numpy(float)
    b, mu = ppml_fit(yy, X)
    H = (X * mu[:, None]).T @ X
    V = cluster_vcov(X, yy - mu, d["pair"].to_numpy(), H)
    return {"b": b, "V": V, "names": names, "X": X, "y": yy, "mu": mu, "cl": d["pair"].to_numpy(), "data": d}


def score_test(X, y, cl, idx, b0_vals, rng, B=9999, weights=None):
    """Kline-Santos score bootstrap of H0: beta[idx] = b0_vals. Returns (stat, p_boot, p_asym)."""
    idx = np.atleast_1d(idx)
    b0_vals = np.atleast_1d(b0_vals).astype(float)
    keep = np.setdiff1d(np.arange(X.shape[1]), idx)
    off = X[:, idx] @ b0_vals
    br, mu = ppml_fit(y, X[:, keep], offset=off)
    sc = X * (y - mu)[:, None]
    H = (X * mu[:, None]).T @ X
    Hgg = H[np.ix_(keep, keep)]
    Hbg = H[np.ix_(idx, keep)]
    A = Hbg @ np.linalg.pinv(Hgg)
    eff = sc[:, idx] - sc[:, keep] @ A.T            # efficient score contributions
    clu, inv = np.unique(cl, return_inverse=True)
    G = len(clu)
    Sg = np.zeros((G, len(idx)))
    np.add.at(Sg, inv, eff)
    tot = Sg.sum(0)
    V = Sg.T @ Sg
    stat = float(tot @ np.linalg.pinv(V) @ tot)
    if weights is None:
        weights = webb(rng, B, G)
    Sb = weights[:, :, None] * Sg[None, :, :]      # B x G x q
    tb = Sb.sum(1)
    q = len(idx)
    if q == 1:
        Vb = (Sb[:, :, 0] ** 2).sum(1)
        statb = tb[:, 0] ** 2 / np.maximum(Vb, 1e-300)
    else:
        statb = np.empty(len(weights))
        for i in range(len(weights)):
            Vi = Sb[i].T @ Sb[i]
            statb[i] = tb[i] @ np.linalg.pinv(Vi) @ tb[i]
    p = float((1 + np.sum(statb >= stat - 1e-12)) / (1 + len(statb)))
    p_asym = float(1 - stats.chi2.cdf(stat, q))
    return stat, p, p_asym


def score_ci(X, y, cl, idx, bhat, se, rng, B=9999, level=0.95):
    """Invert the score bootstrap over a grid around bhat; common weights across grid points."""
    G = len(np.unique(cl))
    W = webb(rng, B, G)
    width = max(4 * se, 1.0) if np.isfinite(se) else 3.0
    grid = np.linspace(bhat - width, bhat + width, 81)
    ps = []
    for g in grid:
        try:
            ps.append(score_test(X, y, cl, idx, g, rng, weights=W)[1])
        except Exception:  # noqa: BLE001
            ps.append(np.nan)
    ps = np.array(ps)
    acc = grid[ps > 1 - level]
    if acc.size == 0:
        return (np.nan, np.nan), grid, ps
    lo, hi = acc.min(), acc.max()
    # flag unbounded if acceptance region touches grid edge
    lo = -np.inf if lo == grid[0] else lo
    hi = np.inf if hi == grid[-1] else hi
    return (float(lo), float(hi)), grid, ps


def ri_assignments(pairs, treated, rng, maxdraw=10000):
    pairs = list(pairs)
    nt = len(treated)
    n = len(pairs)
    tot = math.comb(n, nt)
    if tot <= maxdraw:
        return [set(c) for c in itertools.combinations(pairs, nt)], True, tot
    return [set(rng.choice(pairs, nt, replace=False)) for _ in range(maxdraw)], False, tot


def ppml_did(df, y, rng, B=9999, ri=True, ci=True):
    """H1/H4-type: y ~ treated x post | pair + week FE. Returns dict with RR, Wald CI, score-boot p and CI, RI p."""
    d = df.copy()
    d["D"] = d["treated"] * d["post"]
    r = ppml(d, y, ["D"])
    b, V = r["b"][0], r["V"][0, 0]
    se = math.sqrt(max(V, 0))
    stat, p_boot, p_asym = score_test(r["X"], r["y"], r["cl"], 0, 0.0, rng, B=B)
    out = {"beta": float(b), "rate_ratio": float(math.exp(b)), "se_cr1": se,
           "wald_ci_rr": [float(math.exp(b - 1.96 * se)), float(math.exp(b + 1.96 * se))],
           "p_wald_cr1": float(2 * (1 - stats.norm.cdf(abs(b / se)))) if se > 0 else float("nan"),
           "p_score_boot": p_boot, "p_score_asym": p_asym,
           "n_obs": int(len(r["y"])), "n_pairs": int(len(np.unique(r["cl"]))),
           "n_treated_pairs": int(r["data"][r["data"].treated == 1].pair.nunique()),
           "n_control_pairs": int(r["data"][r["data"].treated == 0].pair.nunique()),
           "sum_y_treated_pre": float(r["data"].query("treated==1 and post==0")[y].sum()),
           "sum_y_treated_post": float(r["data"].query("treated==1 and post==1")[y].sum()),
           "sum_y_control_pre": float(r["data"].query("treated==0 and post==0")[y].sum()),
           "sum_y_control_post": float(r["data"].query("treated==0 and post==1")[y].sum())}
    if ci:
        (lo, hi), _, _ = score_ci(r["X"], r["y"], r["cl"], 0, b, se, rng, B=B)
        out["score_boot_ci_rr"] = [float(math.exp(lo)) if np.isfinite(lo) else 0.0,
                                   float(math.exp(hi)) if np.isfinite(hi) else float("inf")]
    if ri:
        pairs = sorted(r["data"].pair.unique())
        tr = sorted(r["data"][r["data"].treated == 1].pair.unique())
        assigns, exact, tot = ri_assignments(pairs, tr, rng)
        dd = r["data"].copy()
        bs = []
        for A in assigns:
            dd["treated"] = dd.pair.isin(A).astype(int)
            dd["D"] = dd.treated * dd.post
            X, _ = design(dd, ["D"])
            try:
                bb, _ = ppml_fit(dd[y].to_numpy(float), X)
                bs.append(bb[0])
            except Exception:  # noqa: BLE001
                bs.append(np.nan)
        bs = np.array(bs)
        bs = bs[np.isfinite(bs)]
        out["p_ri"] = float(np.mean(np.abs(bs) >= abs(b) - 1e-12))
        out["ri_exact"] = exact
        out["ri_n_assignments"] = int(len(bs))
        out["ri_total_assignments"] = int(tot)
    return out


def ppml_event_study(df, y, ref, rng, joint=None, B=9999):
    d = df.copy()
    weeks = sorted(d.w.unique())
    regs = []
    for w in weeks:
        if w == ref:
            continue
        c = f"ev_{w}"
        d[c] = ((d.w == w) & (d.treated == 1)).astype(float)
        regs.append(c)
    r = ppml(d, y, regs)
    coefs = {}
    for i, c in enumerate(regs):
        se = math.sqrt(max(r["V"][i, i], 0))
        coefs[int(c[3:])] = {"beta": float(r["b"][i]), "se_cr1": se}
    out = {"coefs": coefs, "ref_week": ref}
    if joint:
        idx = [regs.index(f"ev_{w}") for w in joint if f"ev_{w}" in regs]
        bb = r["b"][idx]
        VV = r["V"][np.ix_(idx, idx)]
        W = float(bb @ np.linalg.pinv(VV) @ bb)
        out["joint_weeks"] = list(joint)
        out["joint_wald"] = W
        out["joint_p_wald_cr1"] = float(1 - stats.chi2.cdf(W, len(idx)))
        st, pb, pa = score_test(r["X"], r["y"], r["cl"], idx, np.zeros(len(idx)), rng, B=B)
        out["joint_score_stat"], out["joint_p_score_boot"], out["joint_p_score_asym"] = st, pb, pa
    return out


# ------------------------------------------------------------------------------------------------ OLS + WCR
def ols_fe_did(df, y, regname, rng, B=9999, fe=("pair", "w"), ri=True, ci=True, extra_regs=()):
    d = df.dropna(subset=[y]).copy()
    X, names = design(d, [regname] + list(extra_regs), fe)
    yy = d[y].to_numpy(float)
    cl = d["pair"].to_numpy()
    out = wcr(X, yy, cl, 0, rng, B=B, ci=ci)
    out.update({"n_obs": int(len(yy)), "n_pairs": int(d.pair.nunique()),
                "n_treated_pairs": int(d[d.get("treated", 0) == 1].pair.nunique()) if "treated" in d else None})
    if ri and "treated" in d and regname == "D":
        pairs = sorted(d.pair.unique())
        tr = sorted(d[d.treated == 1].pair.unique())
        assigns, exact, tot = ri_assignments(pairs, tr, rng)
        bs = []
        for A in assigns:
            t = d.pair.isin(A).astype(float).to_numpy() * d.post.to_numpy(float)
            Xp = X.copy(); Xp[:, 0] = t
            bs.append(np.linalg.lstsq(Xp, yy, rcond=None)[0][0])
        bs = np.array(bs)
        out["p_ri"] = float(np.mean(np.abs(bs) >= abs(out["beta"]) - 1e-12))
        out["ri_exact"], out["ri_n_assignments"], out["ri_total_assignments"] = exact, int(len(bs)), int(tot)
    return out


def wcr(X, y, cl, j, rng, B=9999, ci=True):
    """OLS coefficient j with CR1 SE; WCR bootstrap p (null imposed) and test-inversion CI."""
    n, k = X.shape
    # FWL: residualize column j and y on the other columns
    Z = np.delete(X, j, axis=1)
    Q, R = np.linalg.qr(Z)
    def M(v):
        return v - Q @ (Q.T @ v)
    xt = M(X[:, j])
    yt = M(y)
    den = xt @ xt
    b = (xt @ yt) / den
    e = yt - b * xt
    clu, inv = np.unique(cl, return_inverse=True)
    G = len(clu)
    def se_of(e_):
        s = np.zeros(G); np.add.at(s, inv, xt * e_)
        return math.sqrt(G / (G - 1) * (n - 1) / (n - k) * (s @ s)) / den
    se = se_of(e)
    W = webb(rng, B, G)
    def boot_p(b0):
        # restricted residuals under beta=b0
        u = M(y - b0 * X[:, j])                       # residuals of y - b0 x on Z
        t0 = (b - b0) / se
        ys = (b0 * xt)[None, :] + W[:, inv] * u[None, :]   # residualized bootstrap outcome (M applied; linear)
        bb = ys @ xt / den
        es = ys - bb[:, None] * xt[None, :]
        S = np.zeros((B, G))
        for g in range(G):
            m = inv == g
            S[:, g] = es[:, m] @ xt[m]
        ses = np.sqrt(G / (G - 1) * (n - 1) / (n - k) * (S ** 2).sum(1)) / den
        tb = (bb - b0) / ses
        return float((1 + np.sum(np.abs(tb) >= abs(t0) - 1e-12)) / (1 + B))
    p = boot_p(0.0)
    out = {"beta": float(b), "se_cr1": float(se), "wald_ci": [float(b - 1.96 * se), float(b + 1.96 * se)],
           "p_wald_cr1": float(2 * (1 - stats.t.cdf(abs(b / se), G - 1))) if se > 0 else float("nan"),
           "p_wcr_boot": p}
    if ci and se > 0:
        grid = np.linspace(b - 5 * se, b + 5 * se, 61)
        ps = np.array([boot_p(g) for g in grid])
        acc = grid[ps > 0.05]
        if acc.size:
            lo = -np.inf if acc.min() == grid[0] else acc.min()
            hi = np.inf if acc.max() == grid[-1] else acc.max()
            out["wcr_ci"] = [float(lo), float(hi)]
    return out


# ------------------------------------------------------------------------------------------------ multiplicity
def holm(pvals: dict, alpha=0.05):
    items = sorted(pvals.items(), key=lambda kv: (np.inf if kv[1] is None or np.isnan(kv[1]) else kv[1]))
    m = len(items)
    adj, running = {}, 0.0
    for i, (k, p) in enumerate(items):
        if p is None or np.isnan(p):
            adj[k] = float("nan"); continue
        running = max(running, min(1.0, (m - i) * p))
        adj[k] = running
    return adj


def bh(pvals: dict):
    ks = [k for k, p in pvals.items() if p is not None and not np.isnan(p)]
    ps = np.array([pvals[k] for k in ks])
    m = len(ps)
    order = np.argsort(ps)
    q = np.empty(m)
    prev = 1.0
    for rank in range(m, 0, -1):
        i = order[rank - 1]
        prev = min(prev, ps[i] * m / rank)
        q[i] = prev
    out = {k: float(v) for k, v in zip(ks, q)}
    for k, p in pvals.items():
        if k not in out:
            out[k] = float("nan")
    return out
