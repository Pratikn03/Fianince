"""Frozen analysis. usage: python -I run.py RAWDIR DEVCACHE OUT.json [DRY]
DRY moves the event to 28 October 2016 and opens no file after 27 April 2017; it only checks that the code runs."""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import pandas as pd
import scipy.stats as ss
from core import LIMIT, adjust, dealers, files, group, hac, monthly, num, panel, placebo, ranges, read, step, turnover

RAW, CACHE, OUT = sys.argv[1:4]
FIRST, EVENT, EVENT2 = map(pd.Timestamp, ("2015-06-01", "2017-04-28", "2018-04-28"))
LAST = LIMIT
if sys.argv[4:] == ["DRY"]:
    LAST, EVENT, EVENT2 = "20170427", pd.Timestamp("2016-10-28"), pd.Timestamp("2016-10-28")
N, REF, DF = 120, -7.5, 10
T = float(ss.t.ppf(0.975, DF))

y, stock, raw = panel(RAW, CACHE, LAST)
y, stock = y[y.index >= FIRST], stock[stock.date >= FIRST]
assert y.index.max() <= pd.Timestamp(LIMIT)
PRE = y.index[y.index < EVENT]
res = {"status": "exploratory, plan frozen, NOT registered", "days": len(y), "first": str(y.index.min().date()),
       "last": str(y.index.max().date()), "n": N, "ref_bp": REF}


def test(v, ev=EVENT, n=N, last_placebo=EVENT, scale=1.0):
    """difference of window means at ev; the standard error is the largest of three estimates (see PLAN)"""
    v = v.dropna()
    k = int(v.index.searchsorted(ev))
    if k < n or len(v) - k < n:
        return None
    e = step(v.to_numpy(), k, n) * scale
    u = v[v.index < last_placebo].to_numpy() * scale
    p = placebo(u, n)
    m = max(len(u) // (2 * n), 1)
    w = v.to_numpy() * scale
    se1 = np.sqrt(2 * hac(u, 10) / n)
    se2 = np.sqrt((hac(w[k - n:k], 10) + hac(w[k:k + n], 10)) / n)
    se3 = p.std(ddof=1)
    se = float(max(se1, se2, se3))
    return {"est": e, "se": se, "lo": e - T * se, "hi": e + T * se, "p_t": float(2 * ss.t.sf(abs(e) / se, DF)),
            "se_pre_hac": float(se1), "se_window_hac": float(se2), "se_placebo": float(se3), "placebos": len(p),
            "placebo_nonoverlapping": m, "placebo_max_abs": float(np.abs(p).max()),
            "p_rank": float((1 + (np.abs(p) >= abs(e)).sum()) / (1 + len(p))), "mde80": float((T + ss.t.ppf(0.8, DF)) * se),
            "pre_mean": float(np.mean(w[k - n:k])), "post_mean": float(np.mean(w[k:k + n]))}


def sig(r):
    return bool((r["lo"] > 0 or r["hi"] < 0) and r["p_rank"] < 0.05)


# primary
a, b = adjust(y, PRE)
y["adj"] = a
r = res["primary"] = test(y.adj)
res["coef"] = [float(q) for q in b]
k0 = int(y.index.searchsorted(EVENT))
res["windows"] = [str(y.index[i].date()) for i in (k0 - N, k0 - 1, k0, k0 + N - 1)]
# checks
lead = res["C1_lead"] = test(y.adj[y.index < EVENT], ev=y.index[k0 - 60], n=60, last_placebo=y.index[k0 - 60])
C1 = not (lead["lo"] > 0 or lead["hi"] < 0)
z = ranges(CACHE, "20160701", "20161230")
z = z[(z.n > 100) & np.array([group(c) == "TAXED" for c in z.index])]
q = z.range.quantile([1 / 3, 2 / 3]).to_numpy()
z["g"] = np.where(z.range <= q[0], "lo", np.where(z.range > q[1], "hi", "mid"))
s = stock[stock.code.isin(z.index)].copy()
s["g"] = s.code.map(z.g)
g = s.groupby(["date", "g"])[["b", "s"]].sum().unstack().reindex(y.index)
res["by_range"] = {}
for c in ("lo", "mid", "hi"):
    w = y[["r", "absr", "rng"]].assign(m=(g["s"][c] / g["b"][c] - 1) * 1e4)
    res["by_range"][c] = {"margin": test(adjust(w, PRE)[0]), "log_value": test(np.log(g["b"][c]))}
tv = turnover([CACHE, RAW], z.g.to_dict(), "20150601", min(LAST, "20171031")).reindex(y.index)
ls = np.log(pd.DataFrame({c: (g["b"][c] + g["s"][c]) / 2 / tv[c] for c in ("lo", "mid", "hi")}))
res["share_by_range"] = {**{c: test(ls[c]) for c in ls}, "hi_minus_lo": test(ls.hi - ls.lo)}
C2 = sum(v["margin"]["est"] < 0 for v in res["by_range"].values()) >= 2
pre, post = y.adj[PRE].to_numpy(), y.adj.to_numpy()[k0:k0 + N]
e, se = post.mean() - pre.mean(), float(np.sqrt(hac(pre, 10) * (1 / len(pre) + 1 / N)))
res["C3_all_pre_days"] = {"est": float(e), "se": se, "lo": float(e - T * se), "hi": float(e + T * se)}
C3 = bool(e + T * se < 0)
S = sig(r)
if S and r["est"] < 0 and C1 and C2 and C3:
    v = "SUPPORTS"
elif S and r["est"] > 0 and C1:
    v = "AGAINST"
elif not S and r["lo"] > REF:
    v = "NULL"
else:
    v = "UNINFORMATIVE"
res.update(C1=C1, C2=C2, C3=C3, significant=S, verdict=v)

# replication (volume) and prices only
res["replication"] = {c: test(w) for c, w in (("log_value", y.lv), ("log_share", np.log(y.share)))}
res["prices_only"] = {"return_bp": test(y.cc), "log_range": test(np.log(y.rng)), "log_absret": test(np.log(y.absr.clip(lower=1))),
                      "log_turnover": test(y.lmkt)}
res["prices_only_detects"] = {k: sig(w) for k, w in res["prices_only"].items()}

# implied margin of added volume: change in gross profit over change in value, window totals
A, B = y.iloc[k0 - N:k0], y.iloc[k0:k0 + N]
v0, v1 = np.exp(A.lv).sum(), np.exp(B.lv).sum()
p0, p1 = (A.m * np.exp(A.lv)).sum(), (B.m * np.exp(B.lv)).sum()
res["added_volume"] = {"pre_value": v0, "post_value": v1, "margin_pre_bp": p0 / v0, "margin_post_bp": p1 / v1,
                       "margin_added_bp": (p1 - p0) / (v1 - v0)}

# robustness of the primary
fixed = set(stock[(stock.date >= A.index[0]) & (stock.date < pd.Timestamp("2016-11-15"))].code)
f = stock[stock.code.isin(fixed) & np.array([group(c) == "TAXED" for c in stock.code])].groupby("date")[["b", "s"]].sum()
w = y[["r", "absr", "rng"]].assign(m=(f.s / f.b - 1) * 1e4)
eq = stock[np.array([group(c) == "TAXED" for c in stock.code]) & (stock.b > 1e6)]
eq = ((eq.s / eq.b - 1) * 1e4).clip(-500, 500).groupby(eq.date).mean()
top = stock[np.array([group(c) == "TAXED" for c in stock.code])].copy()
top["rk"] = top.groupby("date").b.rank(ascending=False)
top = top[top.rk > 10].groupby("date")[["b", "s"]].sum()
rob = {"unadjusted": test(y.m), "n40": test(y.adj, n=40), "n60": test(y.adj, n=60), "n80": test(y.adj, n=80),
       "stocks_eligible_before_20161115": test(adjust(w, PRE)[0]),
       "equal_weight_stocks": test(adjust(y.assign(m=eq), PRE)[0]),
       "without_10_largest_each_day": test(adjust(y.assign(m=(top.s / top.b - 1) * 1e4), PRE)[0]),
       "margin_over_index_range": test(y.m / y.rng), "skip_april_2017": None}
u = y.adj[(y.index < "2017-04-01") | (y.index >= EVENT)]
rob["skip_april_2017"] = test(u, last_placebo=pd.Timestamp("2017-04-01"))
res["robustness"] = rob

# relabelling: day trades settled through margin accounts (offset lots), as shares, against cash day trades in the same stocks
off = {}
for d, p in files(RAW, "MARGN", LAST):
    j = read(p)
    if j.get("stat") == "OK":
        assert j["date"] == d and d <= LIMIT
        off[pd.Timestamp(d)] = 1000 * sum(num(x[14]) for t in j["tables"][1:] for x in t.get("data", []) if group(x[0]) == "TAXED")
off = pd.Series(off).sort_index()
cash = stock[np.array([group(c) == "TAXED" for c in stock.code])].groupby("date").q.sum()
if set(A.index) | set(B.index) <= set(off.index):
    res["relabelling"] = {"margin_offset_shares": [float(off[A.index].mean()), float(off[B.index].mean())],
                          "cash_daytrade_shares": [float(cash[A.index].mean()), float(cash[B.index].mean())]}

# second step, 28 April 2018: dealers' own round trips become eligible
d = dealers(RAW, LAST)
d = d[d.index >= FIRST]
mk = monthly([CACHE, RAW], "FMTQIK", LAST)[1].reindex(d.index)
ps = np.log((d.PROP_B + d.PROP_S) / (2 * mk))
ph = np.log((d.PROP_B + d.PROP_S) / (d.HEDGE_B + d.HEDGE_S))
res["dealers"] = {"prop_share_2017": test(ps), "prop_share_2018": test(ps, ev=EVENT2),
                  "prop_vs_hedge_2017": test(ph), "prop_vs_hedge_2018": test(ph, ev=EVENT2),
                  "margin_2018": test(y.adj, ev=EVENT2)}
# exempt group (exchange-traded funds, receipts; tax 0.1% unchanged)
ex = y.lvx.replace(-np.inf, np.nan)
res["exempt"] = {"zero_days": int(ex.isna().sum()), "log_value": test(ex), "taxed_minus_exempt": test(y.lv - ex)}
json.dump(res, open(OUT, "w"), indent=1)
print(json.dumps(res, indent=1))
