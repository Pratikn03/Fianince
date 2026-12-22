"""Shared loaders and window statistics for the Taiwan 2017 day-trading tax test.
Every loader takes `last` and does not open files dated after it; nothing after 2018-12-28 is ever accepted."""
import glob
import gzip
import json
import os

import numpy as np
import pandas as pd

LIMIT = "20181228"


def num(s):
    s = str(s).replace(",", "").strip()
    return float(s) if s not in ("", "--", "---") else 0.0


def roc(s):
    y, m, d = s.split("/")
    return f"{int(y) + 1911}{m}{d}"


def read(path):
    with gzip.open(path) as f:
        return json.load(f)


def files(raw, kind, last):
    assert last <= LIMIT, "date limit"
    for p in sorted(glob.glob(f"{raw}/{kind}/*.json.gz")):
        d = os.path.basename(p)[:8]
        if d <= last:
            assert d <= LIMIT, "date limit"
            yield d, p


def group(code):
    """TAXED = ordinary and preferred shares; EXEMPT = exchange-traded funds and depositary receipts (0.1% tax, not changed)"""
    c = code.strip()
    if c.startswith("00") or c.startswith("91"):
        return "EXEMPT"
    return "TAXED"


def daytrades(raw, last):
    """one row per day: matched shares, buy value, sell value of day trades, by group; and a stock-level frame"""
    day, stock = [], []
    for d, p in files(raw, "TWTB4U", last):
        j = read(p)
        if j.get("stat") != "OK" or len(j.get("tables", [])) < 2 or not j["tables"][0].get("data"):
            continue
        assert j["date"] == d and d <= LIMIT, "date"
        t = j["tables"][0]["data"][0]
        rec = {"date": d, "B_all": num(t[2]), "S_all": num(t[4]), "share": (num(t[3]) + num(t[5])) / 2}
        for g in ("TAXED", "EXEMPT"):
            rec["B_" + g] = rec["S_" + g] = 0.0
        for r in j["tables"][1]["data"]:
            b, s = num(r[4]), num(r[5])
            g = group(r[0])
            rec["B_" + g] += b
            rec["S_" + g] += s
            if b > 0:
                stock.append((d, r[0].strip(), num(r[3]), b, s))
        day.append(rec)
    x = pd.DataFrame(day).set_index("date")
    x.index = pd.to_datetime(x.index)
    st = pd.DataFrame(stock, columns=["date", "code", "q", "b", "s"])
    st["date"] = pd.to_datetime(st["date"])
    return x, st


def monthly(raws, kind, last):
    """rows of the monthly TWSE reports (index OHLC or market totals) up to `last`"""
    assert last <= LIMIT, "date limit"
    out = {}
    for raw in raws:
        for p in sorted(glob.glob(f"{raw}/{kind}/*.json.gz")):
            if os.path.basename(p)[:6] > last[:6]:
                continue
            for r in read(p).get("data", []):
                if roc(r[0]) <= last:
                    out[roc(r[0])] = [num(v) for v in r[1:]]
    x = pd.DataFrame(out).T.sort_index()
    x.index = pd.to_datetime(x.index)
    return x


def dealers(raw, last):
    out = []
    for d, p in files(raw, "BFI82U", last):
        j = read(p)
        if j.get("stat") != "OK":
            continue
        assert j["date"] == d and d <= LIMIT, "date"
        rec = {"date": d}
        for r in j["data"]:
            k = {"自營商(自行買賣)": "PROP", "自營商(避險)": "HEDGE", "投信": "TRUST"}.get(r[0].strip())
            if k is None and r[0].startswith("外資及陸資"):
                k = "FOREIGN"
            if k:
                rec[k + "_B"], rec[k + "_S"] = num(r[1]), num(r[2])
        out.append(rec)
    x = pd.DataFrame(out).set_index("date")
    x.index = pd.to_datetime(x.index)
    return x


def panel(raw, cache, last):
    x, st = daytrades(raw, last)
    i = monthly([raw], "IDX", last)
    i.columns = ["O", "H", "L", "C"]
    f = monthly([cache, raw], "FMTQIK", last)
    y = pd.DataFrame(index=x.index)
    y["m"] = (x.S_TAXED / x.B_TAXED - 1) * 1e4
    y["mx"] = (x.S_EXEMPT / x.B_EXEMPT - 1) * 1e4
    y["lv"] = np.log((x.B_TAXED + x.S_TAXED) / 2)
    y["lvx"] = np.log((x.B_EXEMPT + x.S_EXEMPT) / 2)
    y["share"] = x.share
    y["r"] = np.log(i.C / i.O) * 1e4
    y["absr"] = y.r.abs()
    y["rng"] = np.log(i.H / i.L) * 1e4
    y["cc"] = np.log(i.C).diff() * 1e4
    y["lmkt"] = np.log(f[1])
    return y, st, x


COV = ["r", "absr", "rng"]


def adjust(y, fit, col="m"):
    """subtract what the same day's index move predicts; coefficients from the days in `fit` (all before the event)"""
    z = y.loc[fit, [col, *COV]].dropna()
    a = np.column_stack([np.ones(len(z)), z[COV].to_numpy()])
    b = np.linalg.lstsq(a, z[col].to_numpy(), rcond=None)[0]
    return y[col] - y[COV].to_numpy() @ b[1:], b


def step(v, k, n):
    """mean of the n sessions from position k minus mean of the n sessions before it"""
    return float(np.mean(v[k:k + n]) - np.mean(v[k - n:k]))


def placebo(v, n, stride=5):
    return np.array([step(v, k, n) for k in range(n, len(v) - n + 1, stride)])


def hac(e, lags):
    """Newey-West long-run variance of a series of residuals"""
    e = np.asarray(e) - np.mean(e)
    s = np.mean(e * e)
    for h in range(1, lags + 1):
        s += 2 * (1 - h / (lags + 1)) * np.mean(e[h:] * e[:-h])
    return s


def ranges(cache, first, last):
    """pre-event exposure by stock: mean log(high/low) and mean closing price over [first, last], from the 2013-2016 cache"""
    acc = {}
    for d, p in files(cache, "MI", last):
        if d < first:
            continue
        for t in read(p).get("tables", []):
            h = t.get("fields") or []
            if "最高價" in h and "證券代號" in h:
                a, b, c = h.index("最高價"), h.index("最低價"), h.index("收盤價")
                for r in t["data"]:
                    hi, lo, cl = num(r[a]), num(r[b]), num(r[c])
                    if lo > 0:
                        acc.setdefault(r[0].strip(), []).append((np.log(hi / lo) * 1e4, cl))
    z = pd.DataFrame({k: [len(v), *np.mean(v, axis=0)] for k, v in acc.items()}, index=["n", "range", "price"]).T
    return z


def turnover(raws, codes, first, last):
    """traded value by day and group of stocks; `codes` maps stock code to group"""
    out = {}
    for raw in raws:
        for d, p in files(raw, "MI", last):
            if d < first:
                continue
            for t in read(p).get("tables", []):
                h = t.get("fields") or []
                if "成交金額" in h and "證券代號" in h:
                    k = h.index("成交金額")
                    a = {}
                    for r in t["data"]:
                        g = codes.get(r[0].strip())
                        if g:
                            a[g] = a.get(g, 0.0) + num(r[k])
                    out[pd.Timestamp(d)] = a
    return pd.DataFrame(out).T.sort_index()
