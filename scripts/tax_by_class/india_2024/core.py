"""Shared pieces for the test of India's 1 October 2024 tax rise. The loader and outcome series come from ../india_core.py, unchanged."""
import os
import sys

import numpy as np
import pandas as pd
import scipy.stats as st

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from india_core import CH, load, series  # noqa: E402

EVENT = pd.Timestamp("2024-10-01")
LAST = pd.Timestamp("2024-11-13")  # last trading day before weekly index options are cut (Bank Nifty's last weekly expiry)
BLIND = (pd.Timestamp("2024-07-01"), pd.Timestamp("2024-12-31"))  # placebo windows may not touch these days
TAX = [pd.Timestamp(c + "-01") for c in CH]
COLS = ["D", "I", "S", "F", "O", "DFII"]


def outcomes(folder, last):
    x, bad, short = load(folder, last)
    return x, series(x), bad, short


def windows(idx, day, n_post, n_pre=None, gap=0):
    """positions of the n_pre trading days ending `gap` days before `day`, and the n_post days starting at `day`"""
    n_pre = n_post if n_pre is None else n_pre
    i = int(idx.searchsorted(day))
    a, b, c, d = i - gap - n_pre, i - gap, i, i + n_post
    return None if a < 0 or d > len(idx) else (a, b, c, d)


def estimate(y, w):
    return y.iloc[w[2] : w[3]].mean() - y.iloc[w[0] : w[1]].mean()


def placebos(y, n_post, n_pre=None, gap=0, avoid=BLIND):
    """same-shape windows at every month start, no tax change inside, no day inside the blinded half-year"""
    rows, spans = {}, []
    for m in pd.period_range("2012-02", "2026-01", freq="M"):
        w = windows(y.index, m.to_timestamp(), n_post, n_pre, gap)
        if w is None:
            continue
        first, last = y.index[w[0]], y.index[w[3] - 1]
        if (last - first).days > 1.6 * (w[3] - w[0]) + 15 or any(first < t <= last for t in TAX):
            continue
        if avoid and first <= avoid[1] and last >= avoid[0]:
            continue
        rows[str(m)] = estimate(y, w)
        spans.append((w[0], w[3]))
    k, end = 0, -1
    for a, d in spans:
        if a >= end:
            k, end = k + 1, d
    return pd.DataFrame(rows).T, k


def precision(p, k):
    se = float(p.std(ddof=1) * np.sqrt(1 + 1 / k))
    t = float(st.t.ppf(0.975, k - 1))
    return {"se": se, "half_width": t * se, "mde80": (t + float(st.t.ppf(0.8, k - 1))) * se, "windows": len(p), "blocks": k}


def interval(est, p, k):
    q = precision(p, k)
    p_t = float(2 * st.t.sf(abs(est / q["se"]), k - 1))
    p_rank = float((1 + (p.abs() >= abs(est)).sum()) / (1 + len(p)))
    return {"est": float(est), "lo": float(est - q["half_width"]), "hi": float(est + q["half_width"]), "p_t": p_t, "p_rank": p_rank, **q}


def reference():
    """predicted D under unit elasticity of class volume to round-trip cost (assumptions listed in PLAN.md, section 3), all in basis points"""
    fut = {"PRO": (4.25, 0.75), "OTH": (9.25, 0.75)}  # futures: cost before, tax rise
    f = np.log(1 + fut["OTH"][1] / fut["OTH"][0]) - np.log(1 + fut["PRO"][1] / fut["PRO"][0])
    out = {"F": float(f)}
    for name, (pro, oth) in {"low": (20, 40), "mid": (40, 80), "high": (100, 200)}.items():
        for fee, (dp, do) in {"tax_only": (0, 0), "tax_and_fee": (1.07, -2.89)}.items():
            o = np.log(1 + (3.75 + do) / oth) - np.log(1 + (3.75 + dp) / pro)
            out[f"D_{name}_{fee}"] = float(f - o)
    return out
