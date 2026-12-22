"""Frozen analysis of one Indian futures-tax change. usage: python -I india_run.py 2026|2013 NSEDIR PYLIB OUT.json"""
import sys, os, json, glob; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, pandas as pd, scipy.stats as st
from india_core import *
ev, D, L, OUT = sys.argv[1:5]; sys.path.insert(0, L)
E = EV[ev]; REF = {"2026": -0.20, "2013": 0.08}[ev]; sg = np.sign(REF); gap = E["gap"]
x, bad, short = load(D, "20260630"); y = series(x)
def prices():
    r = []
    for f in sorted(glob.glob(D + "/idx/*.csv")):
        if os.path.basename(f)[:8] > "20260630": break
        for q in csv.reader(open(f, encoding="latin-1")):
            if q and q[0].strip().upper() in ("CNX NIFTY", "NIFTY 50", "S&P CNX NIFTY"):
                try: r.append((os.path.basename(f)[:8], float(q[5]), float(q[9])))
                except ValueError: pass
                break
    p = pd.DataFrame(r, columns=["d", "c", "tv"]).set_index("d"); p.index = pd.to_datetime(p.index); ret = np.log(p.c).diff()
    return pd.DataFrame({"P_ret": ret * 1e4, "P_vol": np.nan, "absr": ret.abs() * 1e4, "P_turn": np.log(p.tv)})
px = prices(); y = y.join(px[["P_ret", "absr", "P_turn"]]); y["P_futvol"] = np.log(x["TOTAL", "FI"] + x["TOTAL", "FS"])
res = {"event": ev, "days": len(x), "unreadable": bad, "short_sessions": short}
def ci(est, pl, length):
    k = blocks(pl.to_frame(), length); s = pl.std(ddof=1) * np.sqrt(1 + 1 / k); t = st.t.ppf(.975, k - 1)
    return dict(est=float(est), se=float(s), k=int(k), n=int(len(pl)), lo=float(est - t * s), hi=float(est + t * s), p_t=float(2 * st.t.sf(abs(est / s), k - 1)),
                p_rank=float((1 + (pl.abs() >= abs(est)).sum()) / (1 + len(pl))), placebo_mean=float(pl.mean()), mde80=float((t + st.t.ppf(.8, k - 1)) * s))
P = placebos(y, gap, "2026-01"); d = delta(y, E["pre"], E["post"]); n6 = 6 + gap
for c in ("D", "I", "S", "F", "O", "FI", "FS", "OI", "OS", "DFII", "VFI", "VFS", "VOI", "VOS", "P_ret", "P_turn", "P_futvol"):
    q = P[c].dropna(); res[c] = ci(d[c], q, n6)
def lv(a): return np.log(win(px, a).absr.mean())                                  # volatility: log mean absolute return of the window
pv = pd.Series({s: lv(M(s)) - lv(M(s) - 3 - gap) for s in P.index if M(s) - 3 - gap > M("2012-01")}).replace([np.inf, -np.inf], np.nan).dropna()
res["P_vol"] = ci(lv(E["post"]) - lv(E["pre"]), pv, n6)
# checks
P0 = placebos(y, 0, "2026-01"); lead = win(y, E["pre"]).mean() - win(y, M(E["pre"]) - 3).mean() if M(E["pre"]) - 3 >= M("2012-01") else None
res["C1_lead"] = ci(lead.D, P0.D, 6); res["C1"] = bool(res["C1_lead"]["p_t"] > .05)
res["C2_legs"] = bool(np.sign(d.I) == sg and np.sign(d.S) == sg); res["C3_futures"] = bool(np.sign(d.F) == sg)
r = res["D"]; sig = (r["lo"] > 0 or r["hi"] < 0) and r["p_rank"] < .05
if sig and np.sign(r["est"]) == sg and res["C1"] and res["C2_legs"] and res["C3_futures"]: v = "SUPPORTS"
elif sig and np.sign(r["est"]) == -sg and res["C1"]: v = "AGAINST"
elif not sig and ((REF < 0 and r["lo"] > REF) or (REF > 0 and r["hi"] < REF)): v = "AGAINST"; res["against_kind"] = "size: effects as large as the reference are excluded"
else: v = "UNINFORMATIVE"
res["verdict"] = v; res["REF"] = REF
det = {c: bool((res[c]["lo"] > 0 or res[c]["hi"] < 0) and res[c]["p_rank"] < .05) for c in ("P_ret", "P_vol", "P_turn", "P_futvol")}
res["P4"] = dict(class_detects=bool(sig), aggregates=det, reading=("consistent with P4" if sig and not any(det.values()) else "aggregates also move" if sig else "not testable: class records show no change"))
# secondary
res["shares_pre_post"] = {p: {c: [float((win(x, a)[c, p].sum()) / win(x, a)["TOTAL", p].sum()) for a in (E["pre"], E["post"])] for c in ("PRO", "FII", "CLIENT", "DII")} for p in ("FI", "FS", "OI", "OS")}
res["monthly"] = {str(m): {c: float(g[c].mean()) for c in ("D", "I", "S", "F", "O")} for m, g in y.groupby(y.index.to_period("M")) if M(E["pre"]) - 6 <= m <= M(E["post"]) + 2}
a0, g0 = ANN[ev]; res["pre_announcement"] = ci(delta(y, a0, E["post"]).D, placebos(y, g0, "2026-01").D, 6 + g0)
res["one_month"] = ci(delta(y, M(E["pre"]) + 2, E["post"], 1).D, placebos(y, gap, "2026-01", n=1).D, 2 + gap)
res["dose"] = {}
for k, e in EV.items():
    pl = P if e["gap"] == gap else placebos(y, e["gap"], "2026-01"); res["dose"][k] = dict(bp=e["dose"], **ci(delta(y, e["pre"], e["post"]).D, pl.D, 6 + e["gap"]))
b = np.array([v["bp"] for v in res["dose"].values()]); g = np.array([v["est"] for v in res["dose"].values()]); s = np.array([v["se"] for v in res["dose"].values()])
sl = (b * g / s**2).sum() / (b**2 / s**2).sum(); se = (b**2 / s**2).sum() ** -.5; res["dose_slope"] = dict(est=float(sl), lo=float(sl - 1.96 * se), hi=float(sl + 1.96 * se))
if ev == "2013":                                                                   # untaxed-change control: proprietary share in cash equities
    import xlrd
    c = {}
    for f in sorted(glob.glob(D + "/cat/*.xls")):
        try:
            sh = xlrd.open_workbook(f, logfile=open(os.devnull, "w")).sheet_by_index(0); a = {"PRO": 0, "ALL": 0}
            for i in range(sh.nrows):
                w = sh.row_values(i)
                if len(w) >= 4 and isinstance(w[2], float) and isinstance(w[3], float) and isinstance(w[1], str) and w[1].strip():
                    a["ALL"] += w[2] + w[3]; a["PRO"] += (w[2] + w[3]) if w[1].strip().upper().startswith("PRO") else 0
            if a["PRO"] > 0: c[os.path.basename(f)[:8]] = np.log(a["PRO"] / (a["ALL"] - a["PRO"]))
        except Exception: pass
    c = pd.Series(c); c.index = pd.to_datetime(c.index); z = pd.DataFrame({"DC": y.F - c, "CASH": c}).dropna(); res["cash_days"] = len(z)
    if len(win(z, E["pre"])) > 30 and len(win(z, E["post"])) > 30:
        pc = placebos(z, gap, str(z.index[-1].to_period("M") - 1)); dc = delta(z, E["pre"], E["post"])
        res["cash_control"] = {k: ci(dc[k], pc[k], n6) for k in ("DC", "CASH")}
json.dump(res, open(OUT, "w"), indent=1)
print(json.dumps({k: v for k, v in res.items() if k != "unreadable"}, indent=1))
