"""Post-hoc checks for the 2026 event (see AMENDMENTS.md A1). usage: python -I posthoc.py NSEDIR OUT.json"""
import sys, os, json; sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from india_core import *
x, bad, _ = load(sys.argv[1], "20261218"); y = series(x); R = {}
P = placebos(y, 0, "2026-01"); d = delta(y, "2026-01", "2026-04")
ap = P[P.index.str.endswith("-04")]; R["april_placebos_D"] = ap.D.round(3).to_dict(); R["april_placebos_F"] = ap.F.round(3).to_dict()
rec = P[P.index >= "2021-02"]; R["recent"] = {c: dict(n=len(rec), sd=float(rec[c].std()), min=float(rec[c].min()), max=float(rec[c].max()), est=float(d[c])) for c in ("D", "F", "I", "S")}
z = y[(y.index >= "2026-02-01") & (y.index < "2026-06-01")]; q = {}
for i in range(20, len(z) - 20): q[str(z.index[i].date())] = float(z.D.iloc[i:i + 20].mean() - z.D.iloc[i - 20:i].mean())
R["break_scan_20d"] = {k: round(v, 3) for k, v in sorted(q.items(), key=lambda t: t[1])[:6]}
R["daily_F"] = {str(k.date()): round(float(v), 3) for k, v in y.F["2026-03-16":"2026-04-17"].items()}
lv = {}
for p in ("FI", "FS", "OI", "OS"):
    for c in ("PRO", "FII", "CLIENT", "DII"):
        l = np.log(x[c, p].replace(0, np.nan)).to_frame("v"); pl = placebos(l, 0, "2026-01").v; e = delta(l, "2026-01", "2026-04").v
        lv[f"{p}_{c}"] = dict(dlog=round(float(e), 3), placebo_sd=round(float(pl.std()), 3))
R["levels"] = lv
R["fii_client_share_logodds"] = {}
for c in ("FII", "CLIENT", "DII"):
    l = pd.DataFrame({"v": sum(np.log(x[c, a] / (x["TOTAL", a] - x[c, a])) for a in ("FI", "FS")) / 2}); pl = placebos(l, 0, "2026-01").v
    R["fii_client_share_logodds"][c] = [round(float(delta(l, "2026-01", "2026-04").v), 3), round(float(pl.std()), 3)]
# proprietary against clients and foreign investors separately, futures minus options
for c in ("CLIENT", "FII"):
    f = lambda p: np.log(x["PRO", p] / x[c, p]); l = pd.DataFrame({"v": (f("FI") - f("OI") + f("FS") - f("OS")) / 2, "f": (f("FI") + f("FS")) / 2}); pl = placebos(l, 0, "2026-01")
    R["pro_vs_" + c] = {k: [round(float(delta(l, "2026-01", "2026-04")[k]), 3), round(float(pl[k].std()), 3)] for k in ("v", "f")}
R["monthly_2026"] = {str(m): [round(float(g.D.mean()), 3), round(float(g.F.mean()), 3), round(float(g.O.mean()), 3), len(g)] for m, g in y["2026":].groupby(y["2026":].index.to_period("M"))}
b = win(y, "2026-01").D.mean(); R["leave_one_month_out"] = {f"{a}/{c}": round(float(win(y, "2026-04").D[lambda s: s.index.month != c].mean() - win(y, "2026-01").D[lambda s: s.index.month != a].mean()), 3) for a in (1, 2, 3) for c in (4, 5, 6)}
json.dump(R, open(sys.argv[2], "w"), indent=1); print(json.dumps(R))
