"""Shared pieces for the Hong Kong stamp-duty test."""
import json, os
import numpy as np, pandas as pd
EV = {"2021": ("2021-08-01", +1), "2023": ("2023-11-17", -1)}      # effective dates; +0.03 and -0.03 point per side = 6 bp round trip
TR, PRE, GAP, POST = 120, 60, 21, 60                                # trading days
def load(d, last):
    """HK$ turnover and split-adjusted close, bars dated after `last` are discarded while parsing"""
    C, V, tax = {}, {}, {}; lim = pd.Timestamp(last)
    for code, cat, sub, duty in json.load(open(d + "/universe.json")):
        p = f"{d}/yahoo/{str(int(code)).zfill(4)}.json"
        if not os.path.exists(p): continue
        try: r = json.load(open(p))["chart"]["result"][0]; q = r["indicators"]["quote"][0]; ts = r["timestamp"]
        except Exception: continue
        i = (pd.to_datetime(ts, unit="s") + pd.Timedelta(hours=8)).normalize(); m = i <= lim
        c = pd.Series(q["close"], i, dtype=float)[m]; v = pd.Series(q["volume"], i, dtype=float)[m]
        c = c[~c.index.duplicated()]; v = v[~v.index.duplicated()]
        if len(c) < 200: continue
        C[code], V[code] = c, c * v; tax[code] = "taxed" if (cat == "Equity" and duty == "Y") else ("exempt" if duty != "Y" and sub == "Exchange Traded Funds" else "other")
    C, V = pd.DataFrame(C).sort_index(), pd.DataFrame(V).sort_index()
    ok = (V > 0).sum(axis=1) > 0.3 * V.notna().sum(axis=1).rolling(60, min_periods=1).median()
    return C[ok], V[ok], pd.Series(tax)
def cross(C, V, t0):
    """one event-shaped window with first post day t0 (position); returns the stock table"""
    a = t0 - GAP - PRE; tr = slice(a - TR, a); pre = slice(a, t0 - GAP); post = slice(t0, t0 + POST)
    r = np.log(C.iloc[a - TR - 1:a]).diff().iloc[1:]; vt = V.iloc[tr]
    s = pd.DataFrame({"sd": r.std(), "tr": vt.fillna(0).median(), "act": (vt > 0).mean(), "pre": V.iloc[pre].fillna(0).mean(), "post": V.iloc[post].fillna(0).mean()})
    s = s[(s.act >= .8) & (s.tr >= 1e6) & (s.sd > 0) & (s.pre > 0)]
    s = s[s.post > 0]                                                # suspended for the whole post window: dropped
    s["z"] = 0.0006 / s.sd; s["dy"] = np.log(s.post / s.pre); s["ltr"] = np.log(s.tr)
    return s
def slope(s):
    z = s.z.clip(s.z.quantile(.01), s.z.quantile(.99)); dy = s.dy.clip(s.dy.quantile(.01), s.dy.quantile(.99))
    X = np.column_stack([np.ones(len(s)), z, s.ltr]); return np.linalg.lstsq(X, dy.values, rcond=None)[0][1]
def tercile(s):
    q = s.sd.rank(pct=True); return s.dy[q <= 1/3].mean() - s.dy[q > 2/3].mean()
def pos(C, date): return int(C.index.searchsorted(pd.Timestamp(date)))
def stats(C, V, tax, t0):
    s = cross(C, V, t0); a, e = s[s.index.map(tax) == "taxed"], s[s.index.map(tax) == "exempt"]
    lo = a.sd <= a.sd.quantile(1/3)
    return dict(slope=slope(a), terc=tercile(a), n=len(a), n_ex=len(e), slope_ex=slope(e) if len(e) >= 15 else np.nan,
                agg=float(np.log(a.post.sum() / a.pre.sum()) - np.log(e.post.sum() / e.pre.sum())) if len(e) else np.nan,
                share_low=float(a.post[lo].sum() / a.post.sum() - a.pre[lo].sum() / a.pre.sum()))
