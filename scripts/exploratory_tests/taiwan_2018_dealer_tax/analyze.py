"""Exploratory test, NOT registered: Taiwan, 28 April 2018, day-trade tax halved for securities firms' own trades.
usage: python -I analyze.py OUT.json        full run; needs FREEZE.txt to match this file and PLAN.md
       python -I analyze.py OUT.json DESIGN  opens nothing dated after 27 April 2018 (used to write the plan)"""
import glob
import gzip
import hashlib
import json
import os
import sys

import numpy as np
import scipy.stats as ss

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.expanduser("~/Downloads/Machine_Markets_Local_Backups/")
LIMIT, LASTPRE, EVENT, FIRST = "20181228", "20180427", "20180428", "20141201"
OUT, DESIGN = sys.argv[1], sys.argv[2:] == ["DESIGN"]
LAST = LASTPRE if DESIGN else LIMIT
N, STRIDE, LAGS = 60, 5, 10
KEYS = ("own", "hedge", "foreign", "trust")


def num(s):
    s = str(s).replace(",", "").strip()
    return float(s) if s not in ("", "--") else 0.0


def cols(fields):
    """positions of (buy, sell) share columns by class; foreign = all foreign, with foreign dealers added back when split out"""
    def f(*names):
        return [fields.index(n) for n in names if n in fields]
    c = {"own": (f("自營商買進股數(自行買賣)"), f("自營商賣出股數(自行買賣)")),
         "hedge": (f("自營商買進股數(避險)"), f("自營商賣出股數(避險)")),
         "trust": (f("投信買進股數"), f("投信賣出股數")),
         "foreign": (f("外資買進股數", "外陸資買進股數(不含外資自營商)", "外資自營商買進股數"),
                     f("外資賣出股數", "外陸資賣出股數(不含外資自營商)", "外資自營商賣出股數"))}
    return c


def load():
    """day -> {(class, group): (matched, gross)} in shares; group S = ordinary shares (0.3% tax), E = funds (0.1% tax, unchanged)"""
    out, bad = {}, []
    for d, p in sorted((os.path.basename(p)[:8], p) for r in ("P1T_raw_dev_2013_2016", "taiwan_2018_dealers") for p in glob.glob(f"{BASE}{r}/T86/*.json.gz")):
        if d > LAST or d < FIRST:
            continue
        assert d <= LIMIT, "date limit"
        j = json.load(gzip.open(p))
        if j.get("stat") != "OK" or not j.get("data"):
            bad.append(d)
            continue
        assert j["date"] == d and j["date"] <= LIMIT, "date"
        c = cols([x.strip() for x in j["fields"]])
        if not all(b and s for b, s in c.values()):
            bad.append(d)
            continue
        a = {(k, g): [0.0, 0.0] for k in KEYS for g in "SE"}
        for r in j["data"]:
            code = str(r[0]).strip().strip('="')
            if len(code) == 4 and code.isdigit() and code[0] != "0" and code[:2] != "91":
                g = "S"
            elif code[:2] == "00":
                g = "E"
            else:
                continue
            for k, (b, s) in c.items():
                x, y = sum(num(r[i]) for i in b), sum(num(r[i]) for i in s)
                a[k, g][0] += 2 * min(x, y)
                a[k, g][1] += x + y
        out[d] = a
    return out, bad


def values():
    """day -> own-account and foreign traded value (NT$), report BFI82U"""
    out = {}
    for p in sorted(glob.glob(BASE + "taiwan_2017/BFI82U/*.json.gz")):
        d = os.path.basename(p)[:8]
        if d > LAST:
            continue
        assert d <= LIMIT, "date limit"
        j = json.load(gzip.open(p))
        if j.get("stat") == "OK":
            own = sum(num(r[1]) + num(r[2]) for r in j["data"] if r[0].startswith("自營商(自行"))
            out[d] = (own, sum(num(r[1]) + num(r[2]) for r in j["data"] if r[0].startswith("外資")))
    return out


def lr(m, g):
    """log of the pooled ratio, and daily influence values (mean zero) of that log ratio"""
    q = m.sum() / g.sum()
    return np.log(q), (m - q * g) / (q * g.mean())


def lrv(e):
    s = np.mean(e * e)
    for h in range(1, LAGS + 1):
        s += 2 * (1 - h / (LAGS + 1)) * np.mean(e[h:] * e[:-h])
    return max(s, 0.0)


def step(pairs, k, n):
    """change in sum of sign * log pooled ratio, n sessions from k against the n before; and its Newey-West variance"""
    est, ia, ib = 0.0, 0.0, 0.0
    for sg, m, g in pairs:
        a, ea = lr(m[k - n:k], g[k - n:k])
        b, eb = lr(m[k:k + n], g[k:k + n])
        est, ia, ib = est + sg * (b - a), ia + sg * ea, ib + sg * eb
    return est, (lrv(ia) + lrv(ib)) / n


def test(pairs, k, n, kpre):
    """placebo steps use sessions before position kpre only; the standard error is the larger of placebo RMS and Newey-West"""
    if k < n or len(pairs[0][1]) - k < n:
        return None
    est, v = step(pairs, k, n)
    pl = np.array([step(pairs, i, n)[0] for i in range(n, kpre - n + 1, STRIDE)])
    rms = float(np.sqrt(np.mean(pl ** 2)))
    se, df = max(rms, float(np.sqrt(v))), max(kpre // (2 * n), 1)
    t = float(ss.t.ppf(0.975, df))
    return {"est": float(est), "se": se, "se_placebo_rms": rms, "se_newey_west": float(np.sqrt(v)), "df": df, "lo": est - t * se, "hi": est + t * se,
            "p_t": float(2 * ss.t.sf(abs(est) / se, df)), "p_rank": float((1 + (np.abs(pl) >= abs(est)).sum()) / (1 + len(pl))),
            "placebos": len(pl), "placebo_max": float(np.abs(pl).max()), "mde80": float((t + ss.t.ppf(0.8, df)) * rms),
            "pre_level": [float(np.exp(lr(m[k - n:k], g[k - n:k])[0])) for _, m, g in pairs],
            "post_level": [float(np.exp(lr(m[k:k + n], g[k:k + n])[0])) for _, m, g in pairs]}


def out0(r):
    return bool(r["lo"] > 0 or r["hi"] < 0)


def main():
    if not DESIGN:
        want = dict(reversed(x.split()[:2]) for x in open(HERE + "/FREEZE.txt") if len(x.split()) == 2 and len(x.split()[0]) == 64)
        for n in ("PLAN.md", "analyze.py"):
            assert hashlib.sha256(open(f"{HERE}/{n}", "rb").read()).hexdigest() == want[n], "not the frozen " + n
    X, bad = load()
    days = sorted(X)
    assert days[-1] <= LAST <= LIMIT
    A = {(k, g): np.array([X[d][k, g] for d in days]) for k in KEYS for g in "SE"}
    P = {k: (A[k][:, 0], A[k][:, 1]) for k in A}
    pos = {e: int(np.searchsorted(days, e)) for e in (EVENT, "20170428", "20160428", "20150428")}
    k0 = pos[EVENT]
    own = [(1, *P["own", "S"])]
    dif = own + [(-1, *P["foreign", "S"])]
    specs = {"own": own, "own_minus_foreign": dif, "foreign": [(1, *P["foreign", "S"])], "hedge": [(1, *P["hedge", "S"])],
             "own_minus_hedge": own + [(-1, *P["hedge", "S"])], "own_funds_untaxed_change": [(1, *P["own", "E"])],
             "own_shares_minus_own_funds": own + [(-1, *P["own", "E"])]}
    V = values()
    vd = [d for d in days if d in V]
    w = np.array([V[d] for d in vd])
    kv = int(np.searchsorted(vd, EVENT))
    vol = [(1, w[:, 0], w[:, 1])]
    res = {"status": "exploratory, NOT registered", "mode": "DESIGN" if DESIGN else "FULL", "sessions": len(days), "first": days[0], "last": days[-1],
           "sessions_before_event": k0, "sessions_from_event": len(days) - k0, "unusable_files": bad, "value_sessions_before_event": kv}
    own_m0 = lr(P["own", "S"][0][k0 - N:k0], P["own", "S"][1][k0 - N:k0])[0]
    m0, f = np.exp(own_m0), np.exp(0.97 / 2)
    res["reference_R"] = R = float(np.log(m0 * f / (m0 * f + 1 - m0) / m0))
    # precision and placebos, pre-event data only
    res["precision"] = {f"{s}_{n}": {"rms": float(np.sqrt(np.mean([step(q, i, n)[0] ** 2 for i in range(n, k0 - n + 1, STRIDE)]))),
                                     "mean": float(np.mean([step(q, i, n)[0] for i in range(n, k0 - n + 1, STRIDE)])), "pairs": k0 // (2 * n)}
                        for s, q in specs.items() for n in (40, 60, 120)}
    res["precision"]["value_own_over_foreign_60"] = {"rms": float(np.sqrt(np.mean([step(vol, i, N)[0] ** 2 for i in range(N, kv - N + 1, STRIDE)]))), "pairs": kv // (2 * N)}
    res["placebo_dates"] = {e: {s: step(q, pos[e], N)[0] for s, q in specs.items()} for e in ("20150428", "20160428", "20170428") if pos[e] >= N}
    lead = res["C1_lead"] = test(own, k0 - N, N, k0 - N)
    if not DESIGN:
        r = res["primary"] = test(own, k0, N, k0)
        res["windows"] = [days[k0 - N], days[k0 - 1], days[k0], days[k0 + N - 1]]
        d = res["dealers_minus_foreign"] = test(dif, k0, N, k0)
        long = res["primary_120"] = test(own, k0, 120, k0)
        C1, C2, C3 = not out0(lead), d["est"] * r["est"] > 0 and abs(d["est"]) >= abs(r["est"]) / 2, long["est"] * r["est"] > 0
        S = out0(r) and r["p_rank"] < 0.05
        if S and r["est"] > 0 and C1 and C2 and C3:
            v = "SUPPORTS"
        elif S and r["est"] < 0 and C1 and C2 and C3:
            v = "AGAINST"
        elif not S and r["hi"] < R:
            v = "NULL"
        else:
            v = "UNINFORMATIVE"
        res.update(C1=C1, C2=bool(C2), C3=bool(C3), significant=S, verdict=v)
        res["secondary"] = {s: test(q, k0, N, k0) for s, q in specs.items() if s not in ("own", "own_minus_foreign")}
        res["secondary"]["value_own_over_foreign"] = test(vol, kv, N, kv)
        res["secondary"]["shares_own_over_foreign"] = test([(1, P["own", "S"][1], P["foreign", "S"][1])], k0, N, k0)
        res["robustness"] = {"n40": test(own, k0, 40, k0), "all_sessions_after": float(lr(P["own", "S"][0][k0:], P["own", "S"][1][k0:])[0] - own_m0),
                             "skip_10_after": float(lr(P["own", "S"][0][k0 + 10:k0 + 10 + N], P["own", "S"][1][k0 + 10:k0 + 10 + N])[0] - own_m0)}
        res["levels_by_20_sessions"] = {days[i]: [float(np.exp(lr(P[c, "S"][0][i:i + 20], P[c, "S"][1][i:i + 20])[0])) for c in ("own", "foreign", "hedge")]
                                        for i in range(k0 - 120, len(days) - 19, 20)}
    json.dump(res, open(OUT, "w"), indent=1)
    print(json.dumps(res, indent=1))


main()
