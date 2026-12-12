#!/usr/bin/env python3
"""
Robustness checks for the exploratory GMX v2 leverage-cap study (17 markets, 10 May - 24 June 2024).

STATUS. Post hoc and exploratory. Nothing here is registered. The design below was written before the first full
run, after the printed results of run_full_gmx_study.py and a tabulation of pre-change leverage records were known.
Every specification listed is reported in the JSON; none is selected by its result. Departures made after the first
run, if any, are listed under "CHANGES AFTER THE FIRST RUN" at the end of this docstring.

COMMAND (from the repository root; no arguments, deterministic, reads only exploratory_dex_shock/data):
    .venv/bin/python exploratory_dex_shock/gmx_robustness_1212.py
Writes exploratory_dex_shock/results/gmx_robustness_1212.json and nothing else.

DESIGN
0  Reproduction. Check the sha256 of all 18 files against DOWNLOAD_MANIFEST.json; rebuild the hourly panel and compare
   the pooled coefficients, the Wave 2 coefficients, the daily pre-trend statistic, the triple differences, the volume
   shares and the two AUROC values with the archived result file.
1  Universe, schedule, support. First record above 51x after the scripted change time, largest leverage after the
   change against the scripted cap, time stamps in UTC; records above 50x BEFORE the change by market, type, address.
2  Outcomes. Shares of position increases above 20, 30, 40, 45 (feasible before and after), 51, 55, 60, 70; mean
   leverage; mean of min(leverage, 50) (continuous and feasible on both sides); p95; log volume; log |net flow|;
   liquidation share; |basis|.
3  Hourly regressions with market and hour fixed effects, with and without the three volatility controls of the paper:
     POOLED  all 17 markets, dosage;                      W1_NEVER  Wave 1 against the 3 unchanged, all windows;
     W1_NOTYET  W0 and W1 only, Wave 1 against 3 unchanged + 10 not yet raised;
     W2_NEVER  Wave 2 (dosage) against the 3 unchanged;   W2_100_NEVER  the six raised to 100x against the 3 unchanged;
     W2_PART_NEVER  the four raised to 60x/75x (0/1 indicator) against the 3 unchanged.
   The controls themselves are also used as outcomes, to see whether they move with the change.
   Share of treated market-hours whose residualised dosage is negative (forbidden-comparison diagnostic).
4  Inference for each of these: CRV1 by day, by market, two-way; restricted wild cluster bootstrap-t by market with ALL
   Rademacher sign vectors (2^G; smallest attainable p = 2/2^G; Webb weights too when G = 7); randomization inference
   on |beta| over assignments of the market labels (wave, cap) to markets, complete enumeration when there are at most
   5,000 distinct assignments and otherwise 4,999 random ones plus the observed one. Leave-one-market-out range.
   Randomization inference treats the labels as exchangeable, which the protocol's choice of markets does not secure.
5  Cohort-by-event-time estimator on the daily market panel (equal weight per market-day): ATT(g, t) = change from the
   base period among markets of cohort g minus the change among comparison markets. Base: day -1 for the event-time
   profile; the mean of the pre-change window for the summary (W0; W0 and W1 for Wave 2 against unchanged markets).
   Cohorts: Wave 1; Wave 2 to 100x; Wave 2 to 60x/75x. Summary over all 14 raised markets with equal market weights.
   The same with records pooled within window, and with one observation per address-market-day. Randomization
   inference: all 680 choices of the 3 unchanged markets x 1,001 choices of Wave 1 (680,680), 286, 84, 35 or 2,380.
   The number of raised markets, comparison markets and calendar dates is reported for every event day.
6  Pre-trends, by outcome: the paper's dosage event study and its day-bootstrap Wald statistic over tau = -10..-2; the
   root-mean-square pre-period ATT with its randomization p-value; split-half placebo (20-28 May minus 10-19 May); the
   differential linear slope in W0 with a Welch interval across markets, and the drift this interval would imply
   between the pre- and post-change windows, compared with the estimate.
7  Prediction. Assertions: one fold per wallet; every feature unchanged when all records from 29 May on are deleted;
   no fitted preprocessing. Then: raised markets only; leave one market out (also with that market's wallets removed
   from training); train on one wave (with the unchanged markets) and test on the other; within-market AUROC (pairs
   compared only inside a market); a wallet benchmark without leverage (counts, volume, side, number of markets); a
   single-feature ranking; market means predicted by leave-one-market-out; 20 alternative fold seeds; wallet bootstrap.
8  Addresses. Return rates by cohort and market group; triple differences with market-clustered wild bootstrap and
   randomization over the 680 choices of unchanged markets; samples: baseline, at least 2 and 3 increases on each side,
   single-market wallets, wallets never active in both groups, cohort by highest leverage in any market, cohorts for
   Wave 2 and unchanged markets from W0 and W1; exits counted as zero take-up; placebo inside W0; hourly coefficients
   with records of wallets seen in W0 only, of pairs seen on both sides only, and without thin markets (< 1,500
   records). Thresholds H in {25,30,35,40} x L in {10,15,20}.

WORDING. "Change", "cap" and "wave" refer to the schedule written into run_full_gmx_study.py (largest leverage offered by
the web interface; README.md and gmx_round15_1212.py give the contract transactions). The change times T_CHANGE are the
minutes of the first increase above 75x after the change in ETH (Wave 1) and LINK (Wave 2); the transactions came 80
seconds and 10 minutes 46 seconds earlier. The study tests no theorem or prediction of the paper. "price_only_market" in
block 0 is the archived key of the market-level model, which is not a price-only model. "no_W0_record" means no increase in
W0 in any market, not a new trader. "Exact" and "randomization" refer to enumeration of market labels; the protocol did not
assign them at random. This paragraph was added after the last run; no computation and no key was changed.

CHANGES AFTER THE FIRST RUN. Three descriptive blocks were added after the first full run; no earlier specification was
changed or removed: "5_levels" (the change in each group's own level, so that a contrast can be read as a rise in raised
markets or a fall in unchanged ones), "8 unchanged_benchmark_overlap" (how many pairs in unchanged markets belong to
addresses also active in raised markets), and "1_above_cap_after" (addresses behind records above the new caps).
"""
import datetime as dt
import gzip
import hashlib
import itertools
import json
import math
import sys
from pathlib import Path

import numpy as np
import pandas as pd
from scipy import stats

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run_full_gmx_study as base  # noqa: E402  (loader, DDD and prediction code of the paper; main() is not run)

SEED = 20261212
META = base.MARKET_META
MK = list(META)
WAVE = {m: META[m]["wave"] for m in MK}
DOSE = {m: (META[m]["post_cap"] - 50.0) / 50.0 for m in MK}
T_CHANGE = {1: dt.datetime(2024, 5, 29, 14, 12, tzinfo=dt.UTC).timestamp(),
            2: dt.datetime(2024, 6, 7, 13, 23, tzinfo=dt.UTC).timestamp(), 0: np.inf}
TH = [20, 30, 40, 45, 51, 55, 60, 70]
LEVOUT = [f"sh{t}" for t in TH] + ["mean_lev", "mean_min50", "p95_lev"]
OTHER = ["log_volume", "log_abs_net_flow", "liq_share", "abs_basis_bps"]
CTRL = ["abs_idx_ret_bps", "rv24h_bps", "hl_range_bps"]
OUTS = LEVOUT + OTHER
D29, D07 = base.DAY_MAY29, base.DAY_JUN07
D0 = base.W0_START // 86400
OUT = {}


def r(x, k=5):
    if x is None or (isinstance(x, float) and not np.isfinite(x)):
        return None
    return round(float(x), k)


# ------------------------------------------------------------------ data
def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for c in iter(lambda: f.read(1 << 16), b""):
            h.update(c)
    return h.hexdigest()


def prep():
    df = base.load_17_markets()
    df = df.drop(columns=["id"]).copy()
    df["id"] = 1
    v = df["valid_lev"].to_numpy()
    for t in TH:
        df[f"sh{t}"] = np.where(np.isnan(v), np.nan, (v > t).astype(float))
    df["min50"] = np.minimum(v, 50.0)
    df["abs_basis"] = df["basis_bps"].abs()
    df["pre"] = df["ts"].to_numpy() < df["wave"].map(T_CHANGE).to_numpy()
    return df


def panel(df, tcol):
    """Market x period panel, same construction as the paper's hourly panel."""
    g = df.groupby(["market", tcol], sort=True)
    p = g.agg(wave=("wave", "first"), dosage=("dosage", "first"), window=("window", "first"), day_bin=("day_bin", "first"),
              n_trades=("id", "sum"), n_inc=("valid_lev", "count"), mean_lev=("valid_lev", "mean"),
              mean_min50=("min50", "mean"), volume=("size_delta_usd", "sum"), net=("signed_flow_usd", "sum"),
              liq_share=("is_liq", "mean"), abs_basis_bps=("abs_basis", "mean"), last_idx=("index_price_raw", "last"),
              hi=("index_price_raw", "max"), lo=("index_price_raw", "min"),
              **{f"sh{t}": (f"sh{t}", "mean") for t in TH})
    p["p95_lev"] = df[df["valid_lev"].notna()].groupby(["market", tcol])["valid_lev"].quantile(0.95)
    p = (p.drop(columns="day_bin") if tcol == "day_bin" else p).reset_index()
    p["log_volume"] = np.log1p(p["volume"])
    p["log_abs_net_flow"] = np.log1p(p["net"].abs())
    parts = []
    for _, s in p.groupby("market", sort=True):
        s = s.sort_values(tcol).copy()
        px = s["last_idx"].replace(0, np.nan).ffill()
        ret = np.log(px / px.shift(1)) * 1e4
        s["abs_idx_ret_bps"] = ret.abs().fillna(0.0)
        s["rv24h_bps"] = ret.rolling(24, min_periods=3).std().fillna(ret.std() if ret.notna().sum() > 2 else 0.0)
        s["hl_range_bps"] = np.where(s["lo"] > 0, (s["hi"] - s["lo"]) / s["lo"] * 1e4, 0.0)
        parts.append(s)
    p = pd.concat(parts, ignore_index=True)
    act = ((p.wave == 1) & p.window.isin([1, 2])) | ((p.wave == 2) & (p.window == 2))
    p["active"] = act.astype(float)
    p["dosage_active"] = p["active"] * p["dosage"]
    return p


# ------------------------------------------------------------------ regression and inference tools
def basis(Z):
    """Orthonormal basis of the column space of Z."""
    Z = Z / np.maximum(np.sqrt((Z ** 2).sum(0)), 1e-300)
    Q, R = np.linalg.qr(Z)
    d = np.abs(np.diag(R))
    if d.min() < 1e-9:
        from scipy.linalg import qr
        Q, R, _ = qr(Z, mode="economic", pivoting=True)
        Q = Q[:, np.abs(np.diag(R)) > 1e-9]
    return Q


def signs(G):
    a = np.arange(2 ** G, dtype=np.int64)
    return (((a[:, None] >> np.arange(G)) & 1) * 2 - 1).astype(np.float64)


_SIGN = {}


def wcr(e0, Dt, Q, cl, weights=None):
    """Restricted wild cluster bootstrap-t for one coefficient. e0: y residualised on Z (null imposed); Dt: D residualised."""
    G = int(cl.max()) + 1
    den = float(Dt @ Dt)
    s = np.bincount(cl, weights=Dt * e0, minlength=G)
    d = np.bincount(cl, weights=Dt * Dt, minlength=G)
    K = np.vstack([Dt[cl == g] @ Q[cl == g] for g in range(G)])
    A = np.column_stack([Q[cl == g].T @ e0[cl == g] for g in range(G)])
    M = np.diag(s) - K @ A - np.outer(d, s) / den
    one = np.ones(G)
    t0 = abs((s @ one) / np.sqrt(np.sum((M @ one) ** 2)))
    if weights is None:
        if G not in _SIGN:
            _SIGN[G] = signs(G)
        W = _SIGN[G]
    else:
        W = weights
    num = np.abs(W @ s)
    dd = np.sqrt(np.sum((W @ M.T) ** 2, axis=1))
    t = np.where(dd > 1e-14, num / np.maximum(dd, 1e-300), np.inf)
    return float(np.mean(t >= t0 * (1 - 1e-9)))


def webb7():
    v = np.array([-math.sqrt(1.5), -1, -math.sqrt(.5), math.sqrt(.5), 1, math.sqrt(1.5)])
    return np.array(list(itertools.product(v, repeat=7)))


def crv(Dt, u, cl):
    G = int(cl.max()) + 1
    sc = np.bincount(cl, weights=Dt * u, minlength=G)
    return G / (G - 1) * float(sc @ sc) / float(Dt @ Dt) ** 2


def label_draws(labels, rng, cap=5000, n=4999):
    """Distinct assignments of a multiset of labels to markets: all of them if few, else random ones. Row 0 = observed."""
    labels = list(labels)
    m = len(labels)
    cnt = math.factorial(m)
    for c in set(labels):
        cnt //= math.factorial(labels.count(c))
    if cnt <= cap:
        uniq = sorted(set(labels))
        rows = []

        def rec(free, k, cur):
            if k == len(uniq):
                rows.append([cur[i] for i in range(m)])
                return
            for comb in itertools.combinations(free, labels.count(uniq[k])):
                c2 = dict(cur)
                c2.update({i: uniq[k] for i in comb})
                rec([i for i in free if i not in comb], k + 1, c2)
        rec(list(range(m)), 0, {})
        rows = [x for x in rows if x != labels]
        return [labels] + rows, cnt, True
    idx = [rng.permutation(m) for _ in range(n)]
    return [labels] + [[labels[i] for i in p] for p in idx], cnt, False


SPECS = {  # name: (waves, windows, treatment, market subset)
    "POOLED": ((0, 1, 2), (0, 1, 2), "dose", None),
    "W1_NEVER": ((0, 1), (0, 1, 2), "bin", None),
    "W1_NOTYET": ((0, 1, 2), (0, 1), "bin", None),
    "W2_NEVER": ((0, 2), (0, 1, 2), "dose", None),
    "W2_100_NEVER": ((0, 2), (0, 1, 2), "bin", lambda m: WAVE[m] == 0 or DOSE[m] == 1.0),
    "W2_PART_NEVER": ((0, 2), (0, 1, 2), "bin", lambda m: WAVE[m] == 0 or DOSE[m] < 1.0),
}


def act_dose(wave, dose, window, kind):
    on = ((wave == 1) & (window >= 1)) | ((wave == 2) & (window == 2))
    return on * (dose if kind == "dose" else 1.0)


def run_spec(hr, spec, outs, controls, rng, full=True):
    waves, wins, kind, keep = SPECS[spec]
    s = hr[hr.wave.isin(waves) & hr.window.isin(wins)]
    if keep is not None:
        s = s[s.market.map(keep)]
    res = {}
    groups = {}
    for y in outs:
        groups.setdefault(tuple(np.flatnonzero(s[y].notna().to_numpy())), []).append(y)
    for rows, ys in groups.items():
        x = s.iloc[list(rows)]
        mk = sorted(x.market.unique())
        mc = pd.Categorical(x.market, categories=mk).codes.astype(np.int64)
        dc = pd.factorize(x.day_bin)[0]
        hc = pd.factorize(x.hour_bin)[0]
        mdc = pd.factorize(mc * 100000 + dc)[0]
        n = len(x)
        Z = np.zeros((n, len(mk) + hc.max()))
        Z[np.arange(n), mc] = 1
        ok = hc > 0
        Z[np.flatnonzero(ok), len(mk) + hc[ok] - 1] = 1
        if controls:
            C = x[controls].to_numpy(float)
            Z = np.column_stack([Z, C - C.mean(0)])
        Q = basis(Z)
        win = x.window.to_numpy()
        lab = [(WAVE[m], DOSE[m]) for m in mk]

        def dmat(assigns):
            T = np.array([[[act_dose(w, d, np.array(k), kind) for k in (0, 1, 2)] for (w, d) in a] for a in assigns])
            return T[:, mc, win].T  # n x R

        D = dmat([lab])[:, 0]
        Dt = D - Q @ (Q.T @ D)
        den = Dt @ Dt
        G = len(mk)
        ylist = {}
        for y in ys:
            v = x[y].to_numpy(float)
            e0 = v - Q @ (Q.T @ v)
            ylist[y] = e0
        if full:
            if kind == "bin":   # only the raised / comparison label matters
                lab_r = [(w, 1.0) if w in ((1,) if spec.startswith("W1") else (2,)) else (0, 0.0) for (w, d) in lab]
            else:
                lab_r = lab
            draws, cnt, exact = label_draws(lab_r, rng)
            E = np.column_stack([ylist[y] for y in ys])
            B = []
            for k in range(0, len(draws), 250):
                DD = dmat(draws[k:k + 250])
                DD = DD - Q @ (Q.T @ DD)
                B.append((DD.T @ E) / (DD ** 2).sum(0)[:, None])
            B = np.vstack(B)
        for j, y in enumerate(ys):
            e0 = ylist[y]
            b = float(Dt @ e0 / den)
            u = e0 - b * Dt
            vm, vd, vmd = crv(Dt, u, mc), crv(Dt, u, dc), crv(Dt, u, mdc)
            q = {"beta": r(b), "se_day": r(math.sqrt(vd)), "se_market": r(math.sqrt(vm)),
                 "se_twoway": r(math.sqrt(max(vm + vd - vmd, max(vm, vd)))), "n_obs": n,
                 "markets_raised": sum(1 for a in lab if a[0] != 0 and not (spec == "W1_NOTYET" and a[0] == 2)),
                 "markets_comparison": sum(1 for a in lab if a[0] == 0 or (spec == "W1_NOTYET" and a[0] == 2)),
                 "dates": int(dc.max() + 1), "dates_after_change": int(x.loc[D > 0, "day_bin"].nunique())}
            q["p_market_t"] = r(2 * stats.t.sf(abs(b) / math.sqrt(vm), G - 1))
            if full:
                q["p_wild_market"] = r(wcr(e0, Dt, Q, mc), 6)
                q["p_wild_min"] = r(2 / 2 ** G, 6)
                if G == 7:
                    q["p_wild_webb"] = r(wcr(e0, Dt, Q, mc, webb7()), 6)
                q["p_randomization"] = r(np.mean(np.abs(B[:, j]) >= abs(B[0, j]) * (1 - 1e-9)), 6)
                q["p_rand_min"] = r(1 / len(draws), 6)
                q["n_assignments_possible"] = cnt
                q["rand_exact"] = exact
            res[y] = q
        if spec == "POOLED":
            tr = D > 0
            res.setdefault("_negative_weights", {})["sample_n%d" % n] = {
                "treated_market_hours": int(tr.sum()), "with_negative_residual_dosage": int((Dt[tr] < 0).sum()),
                "by_group": {g: [int((Dt[tr & m] < 0).sum()), int((tr & m).sum())] for g, m in
                             {"wave1_in_W1": (x.wave == 1).to_numpy() & (win == 1), "wave1_in_W2": (x.wave == 1).to_numpy() & (win == 2),
                              "wave2_100x": ((x.wave == 2) & (x.dosage == 1)).to_numpy(),
                              "wave2_75x_60x": ((x.wave == 2) & (x.dosage < 1)).to_numpy()}.items()}}
    return res


def quick_beta(hr, y, controls, drop=None):
    s = hr[hr.window.isin([0, 1, 2]) & hr[y].notna()]
    if drop:
        s = s[~s.market.isin(drop)]
    mc, hc = pd.factorize(s.market)[0], pd.factorize(s.hour_bin)[0]
    n = len(s)
    Z = np.zeros((n, mc.max() + 1 + hc.max()))
    Z[np.arange(n), mc] = 1
    ok = hc > 0
    Z[np.flatnonzero(ok), mc.max() + hc[ok]] = 1
    if controls:
        Z = np.column_stack([Z, s[controls].to_numpy(float)])
    Q = basis(Z)
    D = s.dosage_active.to_numpy(float)
    Dt = D - Q @ (Q.T @ D)
    return float(Dt @ s[y].to_numpy(float) / (Dt @ Dt)), n


# ------------------------------------------------------------------ daily cohort-by-event-time estimator
DAYS = np.arange(D0, D0 + 46)
WIN_OF_DAY = np.array([0 if d < D29 else -1 if d == D29 else 1 if d < D07 else -1 if d == D07 else 2 for d in DAYS])


def cube(dd, y):
    return dd.pivot(index="market", columns="day_bin", values=y).reindex(index=MK, columns=DAYS).to_numpy(float)


def nm(a, axis):
    with np.errstate(all="ignore"):
        import warnings
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            return np.nanmean(a, axis=axis)


IW = {w: [i for i, m in enumerate(MK) if WAVE[m] == w] for w in (0, 1, 2)}
I100 = [i for i in IW[2] if DOSE[MK[i]] == 1.0]
IPART = [i for i in IW[2] if DOSE[MK[i]] < 1.0]


def combos(pool, k):
    return np.array(list(itertools.combinations(pool, k)))


def diffmeans_ri(x, treated, pool):
    """Permutation p-value, all assignments, for mean(x[treated]) - mean(x[rest of pool]); returns estimate, p, number of assignments."""
    pool = list(pool)
    k = len(treated)
    tot = x[pool].sum()
    C = combos(pool, k)
    st = x[C].sum(1)
    T = st / k - (tot - st) / (len(pool) - k)
    t0 = x[list(treated)].mean() - x[[i for i in pool if i not in treated]].mean()
    return t0, float(np.mean(np.abs(T) >= abs(t0) * (1 - 1e-9))), len(C)


def welch(a, b):
    va, vb = a.var(ddof=1) / len(a), b.var(ddof=1) / len(b)
    se = math.sqrt(va + vb)
    if se < 1e-15:
        return se, None
    df = (va + vb) ** 2 / (va ** 2 / (len(a) - 1) + vb ** 2 / (len(b) - 1))
    return se, float(stats.t.ppf(.975, df))


def overall_ri(x1, x2):
    """Equal weight per raised market, each wave against the unchanged markets over its own windows; exact enumeration
    of the 680,680 assignments of the wave labels. x1, x2: each market's change under Wave 1 and Wave 2 windows."""
    allm = list(range(17))
    cnt = 0
    tot = 0
    obs = (4 * (x1[IW[1]].mean() - x1[IW[0]].mean()) + 10 * (x2[IW[2]].mean() - x2[IW[0]].mean())) / 14
    for n0 in itertools.combinations(allm, 3):
        rest = [i for i in allm if i not in n0]
        C = combos(rest, 4)
        s1 = x1[C].sum(1)
        s2 = x2[rest].sum() - x2[C].sum(1)
        T = (s1 - 4 * x1[list(n0)].mean() + s2 - 10 * x2[list(n0)].mean()) / 14
        cnt += int(np.sum(np.abs(T) >= abs(obs) * (1 - 1e-9)))
        tot += len(T)
    return obs, cnt / tot, tot


def window_changes(Y):
    m = {k: nm(Y[:, WIN_OF_DAY == k], 1) for k in (0, 1, 2)}
    w01 = nm(Y[:, np.isin(WIN_OF_DAY, [0, 1])], 1)
    w12 = nm(Y[:, np.isin(WIN_OF_DAY, [1, 2])], 1)
    return {"w1_never": w12 - m[0], "w1_notyet": m[1] - m[0], "w2_never": m[2] - w01, "w2_never_baseW0": m[2] - m[0]}


def gt_summary(ch):
    o = {}

    def add(name, x, tr, pool):
        t0, p, n = diffmeans_ri(x, tr, pool)
        se, q = welch(x[tr], x[[i for i in pool if i not in tr]])
        o[name] = {"att": r(t0), "p_randomization": r(p, 6), "p_min": r(1 / n, 6), "n_assignments": n,
                   "se_welch": r(se), "ci95_welch": [r(t0 - q * se), r(t0 + q * se)] if q else None,
                   "markets_raised": len(tr), "markets_comparison": len(pool) - len(tr)}
    add("wave1_vs_unchanged", ch["w1_never"], IW[1], IW[1] + IW[0])
    add("wave1_vs_unchanged_and_not_yet", ch["w1_notyet"], IW[1], list(range(17)))
    add("wave2_vs_unchanged", ch["w2_never"], IW[2], IW[2] + IW[0])
    add("wave2_100x_vs_unchanged", ch["w2_never"], I100, I100 + IW[0])
    add("wave2_60x75x_vs_unchanged", ch["w2_never"], IPART, IPART + IW[0])
    t0, p, n = overall_ri(ch["w1_never"], ch["w2_never"])
    o["all14_vs_unchanged"] = {"att": r(t0), "p_randomization": r(p, 6), "p_min": r(1 / n, 8), "n_assignments": n,
                               "markets_raised": 14, "markets_comparison": 3}
    h = (4 * (ch["w1_never"][IW[1]].mean() - ch["w1_never"][IW[0]].mean())
         + 6 * (ch["w2_never"][I100].mean() - ch["w2_never"][IW[0]].mean())) / 10
    o["ten_markets_100x_vs_unchanged"] = {"att": r(h), "markets_raised": 10, "markets_comparison": 3}
    return o


def event_time(Y, tr, comp, g, tmax):
    """ATT(g, tau) with base day -1; comparison list comp(day) may depend on the calendar day."""
    out = {}
    jb = g - 1 - D0
    for tau in range(-(g - D0), tmax + 1):
        j = g + tau - D0
        cp = comp(DAYS[j])
        a = Y[tr, j] - Y[tr, jb]
        c = Y[cp, j] - Y[cp, jb]
        a, c = a[np.isfinite(a)], c[np.isfinite(c)]
        out[tau] = (float(a.mean() - c.mean()) if len(a) and len(c) else None, len(a), len(c), 1)
    return out


def pre_rms_ri(Y, tr, pool, g):
    js = [g + t - D0 for t in range(-10, -1)]
    X = Y[:, js] - Y[:, [g - 1 - D0]]
    def rms(C):
        o = np.array([i for i in pool if i not in C])
        return float(np.sqrt(np.nanmean((nm(X[list(C)], 0) - nm(X[o], 0)) ** 2)))
    t0 = rms(tuple(tr))
    T = np.array([rms(c) for c in itertools.combinations(pool, len(tr))])
    return t0, float(np.mean(T >= t0 * (1 - 1e-9))), len(T)


def paper_wald(dd, y):
    """The paper's pooled dosage event study and its day-bootstrap Wald statistic over tau in [-10, -2]."""
    s = dd[dd[y].notna()].copy()
    g = s.wave.map({1: D29, 2: D07, 0: 10 ** 9}).to_numpy()
    tau = np.where(s.wave > 0, s.day_bin - g, -999999)
    taus = [t for t in range(-12, 13) if t != -1]
    T = np.column_stack([np.where((tau <= -12) & (tau > -9999) if t == -12 else tau >= 12 if t == 12 else tau == t, s.dosage, 0.0) for t in taus])
    X = np.column_stack([T, s[["abs_idx_ret_bps", "hl_range_bps"]].to_numpy(float),
                         pd.get_dummies(s.market, drop_first=True, dtype=float), pd.get_dummies(s.day_bin, drop_first=True, dtype=float), np.ones(len(s))])
    v = s[y].to_numpy(float)
    P = np.linalg.pinv(X)
    b = P @ v
    e = v - X @ b
    dc = pd.Categorical(s.day_bin).codes
    rng = np.random.default_rng(20261210)
    R = np.stack([rng.choice([-1.0, 1.0], size=dc.max() + 1) for _ in range(500)])
    B = b[:len(taus)] + (R[:, dc] * e) @ P[:len(taus)].T
    ix = [i for i, t in enumerate(taus) if -10 <= t <= -2]
    W = float(b[ix] @ np.linalg.pinv(np.cov(B[:, ix], rowvar=False)) @ b[ix])
    return W, float(stats.chi2.sf(W, 9)), [r(z) for z in b[ix]]


# ------------------------------------------------------------------ wallet tools
def is_post(df):
    return ((df.wave != 2) & df.window.isin([1, 2])) | ((df.wave == 2) & (df.window == 2))


def pairs(df, pre_mask, post_mask, how="inner"):
    v = df.valid_lev.notna()
    k = ["account", "market"]
    a = df[pre_mask & v].groupby(k).agg(pre_max=("valid_lev", "max"), pre_mean=("valid_lev", "mean"), pre55=("sh55", "mean"), pre45=("sh45", "mean"), pre_n=("id", "sum"))
    b = df[post_mask & v].groupby(k).agg(post_max=("valid_lev", "max"), post_mean=("valid_lev", "mean"), post55=("sh55", "mean"), post45=("sh45", "mean"), post_n=("id", "sum"))
    p = a.join(b, how=how).reset_index()
    p["wave"] = p.market.map(WAVE)
    p["dosage"] = p.market.map(DOSE)
    p["d_mean"], p["d_max"] = p.post_mean - p.pre_mean, p.post_max - p.pre_max
    p["d55"], p["d45"] = p.post55 - p.pre55, p.post45 - p.pre45
    return p


def ddd(p, y, hth=35.0, lth=15.0, infer=True, score="pre_max"):
    s = p[((p[score] >= hth) | (p[score] < lth)) & p[y].notna()]
    H = (s[score] >= hth).to_numpy(float)
    T = (s.wave > 0).to_numpy(float)
    v = s[y].to_numpy(float)
    n = len(s)
    Q = basis(np.column_stack([np.ones(n), H, T]))
    D = H * T
    Dt = D - Q @ (Q.T @ D)
    e0 = v - Q @ (Q.T @ v)
    b = float(Dt @ e0 / (Dt @ Dt))
    u = e0 - b * Dt
    wc = pd.factorize(s.account)[0]
    se = math.sqrt(crv(Dt, u, wc) * (n - 1) / (n - 4))
    o = {"beta": r(b, 4), "se_wallet": r(se, 4), "t_wallet": r(b / se, 2), "n_pairs": n, "n_H_unchanged": int(((H == 1) & (T == 0)).sum()),
         "n_L_unchanged": int(((H == 0) & (T == 0)).sum()), "n_H_raised": int(((H == 1) & (T == 1)).sum())}
    if infer:
        mk = sorted(s.market.unique())
        mc = pd.Categorical(s.market, categories=mk).codes.astype(np.int64)
        o["se_market"] = r(math.sqrt(crv(Dt, u, mc)), 4)
        o["p_wild_market"] = r(wcr(e0, Dt, Q, mc), 5)
        G = len(mk)
        hs = np.bincount(mc, weights=H * v, minlength=G)
        hn = np.bincount(mc, weights=H, minlength=G)
        ls = np.bincount(mc, weights=(1 - H) * v, minlength=G)
        ln = np.bincount(mc, weights=1 - H, minlength=G)
        k0 = sum(1 for m in mk if WAVE[m] == 0)
        C = combos(range(G), k0)
        with np.errstate(all="ignore"):
            g0 = hs[C].sum(1) / hn[C].sum(1) - ls[C].sum(1) / ln[C].sum(1)
            g1 = (hs.sum() - hs[C].sum(1)) / (hn.sum() - hn[C].sum(1)) - (ls.sum() - ls[C].sum(1)) / (ln.sum() - ln[C].sum(1))
        st = g1 - g0
        st = st[np.isfinite(st)]
        o["p_randomization"] = r(np.mean(np.abs(st) >= abs(b) * (1 - 1e-9)), 5)
        o["n_assignments"] = int(len(st))
    return o


def auroc(y, s):
    P, N = int((y == 1).sum()), int((y == 0).sum())
    if P == 0 or N == 0:
        return None
    return float((stats.rankdata(s)[y == 1].sum() - P * (P + 1) / 2) / (P * N))


def auroc_within(y, s, g):
    num = den = 0.0
    for k in np.unique(g):
        m = g == k
        P, N = int((y[m] == 1).sum()), int((y[m] == 0).sum())
        if P and N:
            num += auroc(y[m], s[m]) * P * N
            den += P * N
    return num / den if den else None


def ols_pred(X, y, tr, te):
    X = np.column_stack([np.ones(len(X)), X])
    # Predict once per distinct test vector in this fold. Row-dependent
    # floating point differences must not break exact structural ties.
    rows, inv = np.unique(X[te], axis=0, return_inverse=True)
    beta = np.linalg.lstsq(X[tr], y[tr], rcond=None)[0]
    return (rows @ beta)[inv.ravel()]


# ================================================================== main
def main():
    man = json.loads((base.DATA_DIR / "DOWNLOAD_MANIFEST.json").read_text())
    old = json.loads((base.OUT_DIR / "gmx_v2_full_17market_results.json").read_text())
    hs = {k: sha(base.DATA_DIR / v["file"]) == v["sha256"] for k, v in man["markets"].items()}
    assert all(hs.values()) and len(hs) == 18
    df = prep()
    hr = panel(df, "hour_bin")
    dd = panel(df, "day_bin")
    clean = hr[hr.window.isin([0, 1, 2])].copy()
    print("loaded", len(df), flush=True)

    # ---------------- 0 reproduction
    rep = {"hashes_match": f"{sum(hs.values())} of {len(hs)}", "records": len(df), "addresses": int(df.account.nunique()),
           "market_hours": len(clean), "market_hours_with_increase": int(clean.sh55.notna().sum())}
    o1 = old["test1_staggered_did_vol_controlled"]
    nmap = {"sh55": "share_gt55x", "p95_lev": "p95_lev", "mean_lev": "mean_lev", "log_volume": "log_volume",
            "log_abs_net_flow": "log_abs_net_flow", "liq_share": "liq_share", "abs_basis_bps": "abs_basis_bps"}
    rep["pooled"] = {y: {"here": r(quick_beta(hr, y, CTRL)[0]), "archived": o1["pooled_dosage_vol_controlled"][k]["beta"]} for y, k in nmap.items()}
    q = base.twfe_did_boot(clean, "sh55", "dosage_active", controls=CTRL)
    rep["pooled_sh55_paper_code"] = {"here": q, "archived": o1["pooled_dosage_vol_controlled"]["share_gt55x"]}
    oldes = old["event_study_daily"]["event_study_dosage_vol_controlled"]
    wald = {y: paper_wald(dd, y) for y in LEVOUT + ["log_volume", "liq_share", "abs_basis_bps"]}
    rep["pretrend_wald"] = {y: {"here": r(wald[y][0], 3), "archived": oldes[k]["pretrend_joint_wald_stat"]} for y, k in nmap.items() if k in oldes}
    d0 = df.copy()
    ddo = base.run_within_wallet_ddd(d0)
    wp = ddo.pop("panel_df")
    rep["ddd"] = {k: [ddo["ddd_wallet_clustered"]["binary_DDD_Treated_vs_Control"][k]["beta_interaction"], old["test2_within_wallet_ddd"]["ddd_wallet_clustered"]["binary_DDD_Treated_vs_Control"][k]["beta_interaction"]] for k in ["d_mean_lev", "d_max_lev", "d_gt55", "d_liq"]}
    rep["volume_above_55_shares"] = {k: [v["share_volume"], old["test2_within_wallet_ddd"]["post_gt55x_decomposition_all_14_treated"][k]["share_volume"]] for k, v in ddo["post_gt55x_decomposition_all_14_treated"].items()}
    oos = base.run_oos_horse_race(d0, wp)
    a, b = oos["within_wallet_5fold_cv"]["post_adopted_gt55x"], old["test5_oos_horse_race"]["within_wallet_5fold_cv"]["post_adopted_gt55x"]
    rep["auroc"] = {k: [a[k]["auroc"], b[k]["auroc"]] for k in ["price_only_market", "wallet_tagged_only"]}
    OUT["0_reproduction"] = rep
    print(json.dumps(rep, indent=1)[:1800], flush=True)

    # ---------------- 1 universe, schedule, support
    inc = df[df.type == "increase"]
    uni = {}
    iso = lambda t: dt.datetime.fromtimestamp(int(t), dt.UTC).strftime("%Y-%m-%d %H:%M:%S UTC")  # noqa: E731
    for m in MK:
        x = inc[inc.market == m]
        po = x[~x.pre] if WAVE[m] else x
        hi = po[po.leverage > 51]
        uni[m] = {"wave": WAVE[m], "cap_after": META[m]["post_cap"], "first_above_51x_after_change": iso(hi.ts.min()) if len(hi) else None,
                  "max_leverage_after": r(po.leverage.max(), 2), "records_above_cap_plus_2pct_after": int((po.leverage > 1.02 * META[m]["post_cap"]).sum()),
                  "records": int((df.market == m).sum()), "increases_before": int(x.pre.sum()), "above_50x_before": int((x.pre & (x.leverage > 50)).sum()),
                  "above_55x_before": int((x.pre & (x.leverage > 55)).sum()), "days_with_increase": int(x.day_bin.nunique()),
                  "hours_with_increase": int(x.hour_bin.nunique())}
    pre = inc[inc.pre & (inc.wave > 0) | (inc.wave == 0)]
    hi = pre[pre.leverage > 50]
    h55 = pre[pre.leverage > 55]
    opened = lambda x: np.isclose(x.size_usd, x.size_delta_usd, rtol=1e-9)  # noqa: E731
    sup = {"note": "increases before each market's own change, plus all increases in the three unchanged markets",
           "increases_under_50x_cap": len(pre), "above": {str(t): int((pre.leverage > t).sum()) for t in [45, 49, 50, 50.5, 51, 52, 55, 60, 70, 75, 100]},
           "above_50x_opening_a_position": int(opened(hi).sum()), "above_50x_zero_size_change": int((hi.size_delta_usd == 0).sum()),
           "above_50x_between_51.1_and_52": int(((hi.leverage > 51.1) & (hi.leverage < 52)).sum()),
           "above_50x_addresses": int(hi.account.nunique()), "above_55x_addresses": int(h55.account.nunique()),
           "above_55x_largest_address_records": int(h55.account.value_counts().iloc[0]),
           "above_55x_by_market": h55.market.value_counts().to_dict(),
           "above_55x_opening_a_position": int(opened(h55).sum()), "above_55x_size_min_max_usd": [r(h55.size_usd.min(), 0), r(h55.size_usd.max(), 0)],
           "increases_with_zero_size_change_all": int((inc.size_delta_usd == 0).sum()), "increases_outside_0.1_150": int(inc.valid_lev.isna().sum())}
    q = pre[pre.leverage >= 49]
    sup["share_of_increases_at_49x_or_more_by_market"] = {m: r((pre[pre.market == m].leverage >= 49).mean(), 4) for m in MK}
    post = inc[~inc.pre & (inc.wave > 0)]
    above = {}
    for m in MK:
        x = post[(post.market == m) & (post.leverage > 1.02 * META[m]["post_cap"])]
        if len(x):
            c = x.account.value_counts()
            above[m] = {"records": len(x), "addresses": len(c), "largest_address": int(c.iloc[0]), "max_leverage": r(x.leverage.max(), 2), "first": iso(x.ts.min())}
    big = h55.account.value_counts().index[0]
    above["largest_pre_change_above_55x_address_is_also_largest_in_ARB_after"] = bool(
        big == post[(post.market == "ARB") & (post.leverage > 76.5)].account.value_counts().index[0])
    OUT["1_above_cap_after"] = above
    OUT["1_universe"] = uni
    OUT["1_support"] = sup
    print(json.dumps(sup, indent=1), flush=True)

    # ---------------- 3-4 hourly regressions
    hourly = {}
    for sp in SPECS:
        hourly[sp] = {}
        for nme, C in [("with_controls", CTRL), ("without_controls", [])]:
            rng = np.random.default_rng(SEED)
            hourly[sp][nme] = run_spec(clean, sp, OUTS + ([] if C else CTRL), C, rng)
            v = hourly[sp][nme]["sh55"]
            print(sp, nme, v["beta"], v["p_wild_market"], v["p_randomization"], flush=True)
    OUT["3_hourly"] = hourly
    OUT["3_controls"] = {
        "corr_range_with_log_records": r(np.corrcoef(clean.hl_range_bps, np.log(clean.n_trades))[0, 1], 3),
        "single_control_dropped_beta": {y: {"drop_" + c: r(quick_beta(hr, y, [k for k in CTRL if k != c])[0]) for c in CTRL} for y in ["sh45", "sh55", "mean_lev", "p95_lev", "abs_basis_bps"]}}
    OUT["4_leave_one_market_out"] = {}
    for y in ["sh20", "sh30", "sh40", "sh45", "sh55", "mean_lev", "mean_min50", "abs_basis_bps"]:
        L = {m: quick_beta(hr, y, CTRL, [m])[0] for m in MK}
        k = sorted(L, key=L.get)
        OUT["4_leave_one_market_out"][y] = {"min": [k[0], r(L[k[0]])], "max": [k[-1], r(L[k[-1]])]}

    # ---------------- 5-6 cohort-by-event-time and pre-trends
    gt, pt, et = {}, {}, {}
    wd = df[df.valid_lev.notna()].groupby(["account", "market", "day_bin"])[[f"sh{t}" for t in TH] + ["valid_lev", "min50"]].mean().reset_index()
    wdd = wd.groupby(["market", "day_bin"])[[f"sh{t}" for t in TH] + ["valid_lev", "min50"]].mean().reset_index().rename(columns={"valid_lev": "mean_lev", "min50": "mean_min50"})
    never = lambda d: IW[0]  # noqa: E731
    notyet = lambda d: IW[0] + (IW[2] if d < D07 else [])  # noqa: E731
    pday, qday = DAYS[WIN_OF_DAY == 0], DAYS[WIN_OF_DAY == 2]
    for y in OUTS:
        Y = cube(dd, y)
        ch = window_changes(Y)
        gt[y] = {"daily_mean": gt_summary(ch)}
        if y in LEVOUT and y != "p95_lev":
            gt[y]["one_observation_per_address_day"] = gt_summary(window_changes(cube(wdd, y)))
            col = {"mean_lev": "valid_lev", "mean_min50": "min50"}.get(y, y)
            w = df[df.window >= 0].groupby(["market", "window"])[col].agg(["sum", "count"])
            S = w["sum"].unstack().reindex(MK).to_numpy(float)
            N = w["count"].unstack().reindex(MK).to_numpy(float)
            pool = lambda k: S[:, k].sum(1) / N[:, k].sum(1)  # noqa: E731
            gt[y]["records_pooled"] = gt_summary({"w1_never": pool([1, 2]) - pool([0]), "w1_notyet": pool([1]) - pool([0]), "w2_never": pool([2]) - pool([0, 1]), "w2_never_baseW0": pool([2]) - pool([0])})
        # event-time
        e1n = event_time(Y, IW[1], never, D29, 26)
        e1y = event_time(Y, IW[1], notyet, D29, 26)
        e2 = event_time(Y, IW[2], never, D07, 17)
        e2h = event_time(Y, I100, never, D07, 17)
        ser = lambda e: {str(k): [r(v[0]), v[1], v[2]] for k, v in e.items()}  # noqa: E731
        et[y] = {"wave1_vs_unchanged": ser(e1n), "wave1_vs_unchanged_and_not_yet": {k: v for k, v in ser(e1y).items() if int(k) < D07 - D29},
                 "wave2_vs_unchanged": ser(e2), "wave2_100x_vs_unchanged": ser(e2h)}
        # pre-trends
        o = {}
        if y in wald:
            o["paper_wald"], o["paper_wald_p"], o["paper_pre_coefs"] = r(wald[y][0], 2), r(wald[y][1]), wald[y][2]
        for nme, tr, pl, g in [("wave1_vs_unchanged", IW[1], IW[1] + IW[0], D29), ("wave1_vs_unchanged_and_not_yet", IW[1], list(range(17)), D29), ("wave2_vs_unchanged", IW[2], IW[2] + IW[0], D07)]:
            t0, p, n = pre_rms_ri(Y, tr, pl, g)
            o["rms_" + nme] = {"rms": r(t0), "p_randomization": r(p), "p_min": r(1 / n)}
        x = nm(Y[:, (DAYS >= D0 + 10) & (DAYS < D29)], 1) - nm(Y[:, DAYS < D0 + 10], 1)
        tr14 = IW[1] + IW[2]
        t0, p, _ = diffmeans_ri(x, tr14, range(17))
        se, q = welch(x[tr14], x[IW[0]])
        o["split_half"] = {"est": r(t0), "p_randomization": r(p), "ci95": [r(t0 - q * se), r(t0 + q * se)] if q else None}
        sl = np.array([np.polyfit(pday[np.isfinite(Y[i, :len(pday)])] - D0, Y[i, :len(pday)][np.isfinite(Y[i, :len(pday)])], 1)[0] for i in range(17)])
        t0, p, _ = diffmeans_ri(sl, tr14, range(17))
        se, q = welch(sl[tr14], sl[IW[0]])
        gap = float(np.mean([np.mean(DAYS[np.isin(WIN_OF_DAY, [1, 2])]) - pday.mean()] * 4 + [qday.mean() - np.mean(DAYS[np.isin(WIN_OF_DAY, [0, 1])])] * 10))
        att = gt[y]["daily_mean"]["all14_vs_unchanged"]["att"]
        o["slope_per_day"] = {"est": r(t0, 6), "p_randomization": r(p), "ci95": [r(t0 - q * se, 6), r(t0 + q * se, 6)] if q else None,
                              "mean_gap_days": r(gap, 2), "implied_drift": r(t0 * gap), "implied_drift_ci95": [r((t0 - q * se) * gap), r((t0 + q * se) * gap)] if q else None,
                              "att_all14": att, "att_minus_drift": r(att - t0 * gap)}
        pt[y] = o
    OUT["5_group_time"], OUT["6_pretrends"], OUT["5_event_time"] = gt, pt, et
    lv = {}
    for y in OUTS:
        Y = cube(dd, y)
        ch = window_changes(Y)
        m01 = nm(Y[:, np.isin(WIN_OF_DAY, [0, 1])], 1)
        m0 = nm(Y[:, WIN_OF_DAY == 0], 1)
        lv[y] = {"wave1": {"W0": r(m0[IW[1]].mean()), "change": r(ch["w1_never"][IW[1]].mean()), "unchanged_W0": r(m0[IW[0]].mean()), "unchanged_change": r(ch["w1_never"][IW[0]].mean())},
                 **{k: {"W0_W1": r(m01[ix].mean()), "change": r(ch["w2_never"][ix].mean()), "unchanged_W0_W1": r(m01[IW[0]].mean()), "unchanged_change": r(ch["w2_never"][IW[0]].mean())}
                    for k, ix in [("wave2_100x", I100), ("wave2_60x75x", IPART)]}}
    OUT["5_levels"] = lv
    OUT["5_event_time_note"] = "each entry: [estimate (base day -1), raised markets, comparison markets]; every event day of one wave is one calendar date"
    OUT["5_risk_sets"] = {"wave1_event_days": [-(D29 - D0), 26], "wave2_event_days": [-(D07 - D0), 17], "dates_per_event_day_and_wave": 1,
                          "pooled_event_days_seen_by_both_waves": [-(D29 - D0), 17], "not_yet_raised_available_for_wave1_until_tau": D07 - D29 - 1}
    print("group-time done", flush=True)

    # ---------------- 7 prediction
    pr = {}
    mdf = pd.DataFrame(oos["market_summary_table"])
    wq = wp.merge(mdf[["market", "w0_ret_vol", "w0_abs_basis", "w0_basis_ar1", "w0_log_vol"]], on="market", how="left")
    wq["y"] = (wq.post_gt55 > 0).astype(float)
    w0 = df[(df.window == 0) & df.valid_lev.notna()]
    ext = w0.groupby(["account", "market"]).agg(nn=("id", "sum"), vv=("size_delta_usd", "sum"), lg=("is_long", "mean")).reset_index()
    wq = wq.merge(ext, on=["account", "market"], how="left")
    wq["nmk"] = wq.account.map(w0.groupby("account").market.nunique())
    wq["ln"], wq["lv"] = np.log(wq.nn), np.log1p(wq.vv)
    for a_, b_ in [("d_x_pre_max", "pre_max_lev"), ("d_x_pre_mean", "pre_mean_lev"), ("d_x_retvol", "w0_ret_vol"), ("d_x_basis", "w0_abs_basis"), ("d_ln", "ln"), ("d_lv", "lv")]:
        wq[a_] = wq.dosage * wq[b_]
    wq["d_x_pre_H"] = wq.dosage * (wq.pre_max_lev >= 35)
    F = {"market_level": ["dosage", "w0_ret_vol", "w0_abs_basis", "w0_basis_ar1", "w0_log_vol", "d_x_retvol", "d_x_basis"],
         "wallet_leverage": ["dosage", "pre_max_lev", "pre_mean_lev", "d_x_pre_max", "d_x_pre_mean", "d_x_pre_H"],
         "wallet_no_leverage": ["dosage", "ln", "lv", "lg", "nmk", "d_ln", "d_lv"]}
    # timing: rebuild features from a data set without any record from 29 May on
    cut = df[df.ts < base.W0_END]
    c0 = cut[(cut.window == 0) & cut.valid_lev.notna()].groupby(["account", "market"]).valid_lev.agg(["max", "mean"]).reset_index()
    chk = wq.merge(c0, on=["account", "market"])
    pr["features_unchanged_when_records_from_29_May_are_deleted"] = bool(len(chk) == len(wq) and np.allclose(chk["max"], chk.pre_max_lev) and np.allclose(chk["mean"], chk.pre_mean_lev))
    uw = np.sort(wq.account.unique())
    def foldmap(seed):
        pm = np.random.default_rng(seed).permutation(len(uw))
        return wq.account.map({uw[i]: k % 5 for k, i in enumerate(pm)}).to_numpy()
    fold = foldmap(20261210)
    pr["max_folds_per_wallet"] = int(pd.Series(fold).groupby(wq.account.to_numpy()).nunique().max())
    pr["fitted_preprocessing_or_tuning"] = "none (least squares on raw features; no scaling, selection or tuning)"
    y, mk, acc = wq.y.to_numpy(), wq.market.to_numpy(), wq.account.to_numpy()
    wv, dose = wq.wave.to_numpy(), wq.dosage.to_numpy()
    X = {k: wq[c].to_numpy(float) for k, c in F.items()}
    raised = wv > 0
    pr["n"] = {"pairs": len(wq), "raised": int(raised.sum()), "adopters": int(y.sum()), "wallets": len(uw)}

    def ev(s, m=None):
        m = np.ones(len(y), bool) if m is None else m
        return {"auroc": r(auroc(y[m], s[m]), 4), "auroc_within_market": r(auroc_within(y[m], s[m], mk[m]), 4)}

    def cv(XX, tag):
        s = np.empty(len(y))
        for k in np.unique(tag):
            s[tag == k] = ols_pred(XX, y, tag != k, tag == k)
        return s
    kf = {k: cv(X[k], fold) for k in F}
    pr["five_fold_wallet"] = {k: {"all_17": ev(s), "raised_14": ev(s, raised), "raised_to_100x_10": ev(s, raised & (dose == 1))} for k, s in kf.items()}
    pr["five_fold_wallet"]["note"] = "within-market value of the market-level model differs from 0.5 only because its score changes across folds"
    pr["single_feature_pre_max_leverage"] = {"raised_14": ev(wq.pre_max_lev.to_numpy(), raised), "raised_to_100x_10": ev(wq.pre_max_lev.to_numpy(), raised & (dose == 1))}
    seeds = {k: [cv(X[k], foldmap(SEED + i)) for i in range(20)] for k in F}
    pr["twenty_fold_seeds_auroc_range"] = {k: [r(min(auroc(y, s) for s in v), 4), r(max(auroc(y, s) for s in v), 4)] for k, v in seeds.items()}
    # leave one market out, with and without that market's wallets in the training set
    lo = {}
    for strict in (False, True):
        for k in F:
            s = np.empty(len(y))
            for m in np.unique(mk):
                te = mk == m
                tr = ~te
                if strict:
                    tr = tr & ~np.isin(acc, acc[te])
                s[te] = ols_pred(X[k], y, tr, te)
            q = {"all_17": ev(s), "raised_14": ev(s, raised)}
            per = {m: auroc(y[mk == m], s[mk == m]) for m in np.unique(mk) if WAVE[m] > 0}
            q["per_market_auroc"] = {m: r(v, 3) for m, v in per.items()}
            q["adopters_per_market"] = {m: int(y[mk == m].sum()) for m in per}
            ms = pd.DataFrame({"m": mk, "y": y, "s": s}).groupby("m").mean()
            q["market_mean_adoption_r2_17"] = r(1 - ((ms.y - ms.s) ** 2).sum() / ((ms.y - ms.y.mean()) ** 2).sum(), 4)
            m14 = ms[[WAVE[m] > 0 for m in ms.index]]
            q["market_mean_adoption_r2_14_raised"] = r(1 - ((m14.y - m14.s) ** 2).sum() / ((m14.y - m14.y.mean()) ** 2).sum(), 4)
            lo.setdefault(k, {})["wallets_of_held_out_market_removed" if strict else "plain"] = q
    pr["leave_one_market_out"] = lo
    hw = {}
    for nme, trw, tew in [("train_wave1_and_unchanged_test_wave2", (0, 1), 2), ("train_wave2_and_unchanged_test_wave1", (0, 2), 1)]:
        te = wv == tew
        hw[nme] = {"n_test": int(te.sum()), "adopters_test": int(y[te].sum())}
        for strict in (False, True):
            tr = np.isin(wv, trw)
            if strict:
                tr = tr & ~np.isin(acc, acc[te])
            for k in F:
                s = np.zeros(len(y))
                s[te] = ols_pred(X[k], y, tr, te)
                hw[nme][k + ("_wallets_removed" if strict else "")] = {**ev(s, te), "n_train": int(tr.sum())}
    pr["hold_out_wave"] = hw
    rng = np.random.default_rng(SEED)
    idx = {w: np.flatnonzero(acc == w) for w in uw}
    bs = {k: [] for k in ["wallet_leverage", "wallet_within", "wallet_no_leverage", "market_level"]}
    for _ in range(999):
        ii = np.concatenate([idx[w] for w in rng.choice(uw, len(uw))])
        bs["wallet_leverage"].append(auroc(y[ii], kf["wallet_leverage"][ii]))
        bs["wallet_within"].append(auroc_within(y[ii], kf["wallet_leverage"][ii], mk[ii]))
        bs["wallet_no_leverage"].append(auroc(y[ii], kf["wallet_no_leverage"][ii]))
        bs["market_level"].append(auroc(y[ii], kf["market_level"][ii]))
    pr["wallet_bootstrap_ci95_fixed_scores"] = {k: [r(np.percentile(v, 2.5), 4), r(np.percentile(v, 97.5), 4)] for k, v in bs.items()}
    OUT["7_prediction"] = pr
    print("prediction done", flush=True)

    # ---------------- 8 addresses
    ad = {}
    w0m, pom = df.window == 0, is_post(df)
    full = pairs(df, w0m, pom, "left")
    full["back"] = full.post_mean.notna().astype(float)
    act_post = set(df[pom & df.valid_lev.notna()].account)
    act_post_r = set(df[pom & df.valid_lev.notna() & (df.wave > 0)].account)
    full["elsewhere"] = (full.account.isin(act_post) & (full.back == 0)).astype(float)
    full["coh"] = np.where(full.pre_max >= 35, "H", np.where(full.pre_max >= 15, "M", "L"))
    ret = {}
    for g, m in [("raised", full.wave > 0), ("unchanged", full.wave == 0)]:
        ret[g] = {c: {"pairs_in_W0": int((m & (full.coh == c)).sum()), "return_to_same_market": r(full[m & (full.coh == c)].back.mean(), 4),
                      "only_in_other_markets": r(full[m & (full.coh == c)].elsewhere.mean(), 4)} for c in "HML"}
    ad["return_rates"] = ret
    ad["return_rate_triple_difference"] = ddd(full, "back")
    u0 = full[(full.wave == 0) & (full.back == 0)]
    ad["unchanged_market_pairs_that_left"] = {"pairs": len(u0), "share_later_active_in_raised_markets": r(u0.account.isin(act_post_r).mean(), 4)}
    wi = df[df.valid_lev.notna()]
    sets = {"W0": set(wi[wi.window == 0].account), "post": set(wi[is_post(wi)].account)}
    ad["addresses_with_increase"] = {"W0": len(sets["W0"]), "after": len(sets["post"]), "both": len(sets["W0"] & sets["post"])}
    bl = pairs(df, w0m, pom)
    nmk = df.groupby("account").market.nunique()
    grp = df.assign(g=df.wave > 0).groupby("account").g.nunique()
    glob = df[w0m & df.valid_lev.notna()].groupby("account").valid_lev.max()
    bl["pre_glob"] = bl.account.map(glob)
    pre2 = w0m | ((df.wave != 1) & (df.window == 1))
    post2 = ((df.wave == 1) & df.window.isin([1, 2])) | ((df.wave != 1) & (df.window == 2))
    samples = {"baseline": bl, "at_least_2_each_side": bl[(bl.pre_n >= 2) & (bl.post_n >= 2)], "at_least_3_each_side": bl[(bl.pre_n >= 3) & (bl.post_n >= 3)],
               "single_market_addresses": bl[bl.account.map(nmk) == 1], "addresses_in_one_group_only": bl[bl.account.map(grp) == 1],
               "cohort_by_leverage_in_any_market": bl, "cohort_from_W0_and_W1_for_wave2_and_unchanged": pairs(df, pre2, post2),
               "only_100x_and_unchanged": bl[(bl.dosage == 1) | (bl.wave == 0)]}
    ad["triple_difference_samples"] = {k: {z: ddd(p, z, score="pre_glob" if k.startswith("cohort_by") else "pre_max") for z in ["d_mean", "d_max", "d55", "d45"]} for k, p in samples.items()}
    ex = full.copy()
    ex["d55"] = ex.post55.fillna(0) - ex.pre55
    ar = set(df[df.wave > 0].account)
    u = bl[bl.wave == 0]
    ad["unchanged_benchmark_overlap"] = {c: {"pairs": int(m.sum()), "addresses": int(u[m].account.nunique()), "also_active_in_raised_markets": int(u[m].account.isin(ar).sum())}
                                         for c, m in [("H", u.pre_max >= 35), ("M", (u.pre_max >= 15) & (u.pre_max < 35)), ("L", u.pre_max < 15)]}
    ad["exits_counted_as_zero_take_up_d55"] = ddd(ex, "d55")
    mid = int(dt.datetime(2024, 5, 20, tzinfo=dt.UTC).timestamp())
    pl = pairs(df, w0m & (df.ts < mid), w0m & (df.ts >= mid))
    ad["placebo_inside_W0"] = {z: ddd(pl, z) for z in ["d_mean", "d_max", "d55", "d45"]}
    ad["thresholds"] = {f"H{h}_L{l}": {z: ddd(bl, z, h, l) for z in ["d_mean", "d55"]} for h in (25, 30, 35, 40) for l in (10, 15, 20)}
    ptr = df[pom & (df.wave > 0)]
    g55 = ptr[ptr.sh55 == 1]
    gl = g55.account.map(glob)
    V = g55.size_delta_usd
    ad["volume_above_T_share_of_addresses_at_or_above_H"] = {
        f"T{t}": {**{f"H{h}": [r(gv[ga >= h].sum() / gv[ga.notna()].sum(), 4), r(gv[ga >= h].sum() / gv.sum(), 4)] for h in (25, 30, 35, 40, 45)},
                  "no_W0_record": r(gv[ga.isna()].sum() / gv.sum(), 4), "records": len(gv),
                  "largest_address_share": r(gv.groupby(x_.account).sum().max() / gv.sum(), 4),
                  "share_of_no_record_volume_from_largest_5": r(gv[ga.isna()].groupby(x_.account[ga.isna()]).sum().nlargest(5).sum() / gv[ga.isna()].sum(), 4)}
        for t in (51, 55, 60, 70) for x_ in [ptr[ptr[f"sh{t}"] == 1]] for gv in [x_.size_delta_usd] for ga in [x_.account.map(glob)]}
    ad["all_W0_volume_share_of_H35_in_raised_markets"] = r(df[w0m & (df.wave > 0) & df.valid_lev.notna() & (df.account.map(glob) >= 35)].size_delta_usd.sum() / df[w0m & (df.wave > 0) & df.valid_lev.notna()].size_delta_usd.sum(), 4)
    al = ptr[ptr.valid_lev.notna()]
    ga = al.account.map(glob)
    ad["all_post_increase_volume_raised"] = {"H35_share_among_addresses_with_record": r(al.size_delta_usd[ga >= 35].sum() / al.size_delta_usd[ga.notna()].sum(), 4),
                                             "no_W0_record": r(al.size_delta_usd[ga.isna()].sum() / al.size_delta_usd.sum(), 4)}
    # hourly coefficients on restricted records
    both = set(zip(bl.account, bl.market))
    key = pd.Series(list(zip(df.account, df.market)), index=df.index)
    thin = [m for m in MK if (df.market == m).sum() < 1500]
    ad["thin_markets_dropped"] = thin
    sub = {"all_records": hr, "addresses_with_W0_increase": panel(df[df.account.isin(sets["W0"])].copy(), "hour_bin"),
           "pairs_seen_on_both_sides": panel(df[key.isin(both)].copy(), "hour_bin"),
           "without_zero_size_increases": panel(df[~((df.type == "increase") & (df.size_delta_usd == 0))].copy(), "hour_bin"),
           "without_thin_markets": hr[~hr.market.isin(thin)]}
    ad["hourly_pooled_by_sample"] = {k: {z: r(quick_beta(p, z, CTRL)[0]) for z in LEVOUT} for k, p in sub.items()}
    OUT["8_addresses"] = ad

    OUT["meta"] = {"script": "exploratory_dex_shock/gmx_robustness_1212.py", "seed": SEED, "status": "post hoc, exploratory, unregistered",
                   "numpy": np.__version__, "pandas": pd.__version__}
    p = base.OUT_DIR / "gmx_robustness_1212.json"
    p.write_text(json.dumps(OUT, indent=1, allow_nan=False) + "\n")
    print("wrote", p, sha(p), flush=True)


if __name__ == "__main__":
    main()
