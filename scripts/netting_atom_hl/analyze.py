"""Netting-atom measures and the Theorem 2.26 slopes (see PLAN.md).
Usage: python analyze.py DATA_DIR OUT_JSON | python analyze.py --selftest"""
import glob, gzip, json, sys
from decimal import Decimal
from pathlib import Path
import numpy as np
MIN, DAY, SEED = 60_000, 86_400_000, 20261221
BS = (1, 5, 15, 60, 240)
def firm_arrays(firm, start, end, skip):
    """{coin: (pods, minute, signed integer size)}, price per coin; minutes counted from the firm's window start."""
    cut = [min(f[0] for f in d["fills"]) for d in firm.values() if len(d["fills"]) >= 9900] + [d["cut"] for d in firm.values() if d.get("cut")]   # AMENDMENTS.md A1
    t0 = max([start] + cut); t0 = -(-t0 // (240 * MIN)) * 240 * MIN      # whole 4-hour windows
    rows = {}
    for k, d in enumerate(firm.values()):
        for t, c, side, sz, px, _ in d["fills"]:
            if t < t0 or t >= end or c[0] in "@#" or "/" in c or c in skip: continue
            q = int(Decimal(sz).scaleb(8)); rows.setdefault(c, []).append((k, (t - t0) // MIN, q if side == "B" else -q, float(px)))
    out = {}
    for c, r in rows.items():
        a = np.array([x[:3] for x in r], dtype=np.int64); out[c] = (a, float(np.median([x[3] for x in r])) / 1e8)
    return out, int((end - t0) // MIN), bool(cut)
def flow(a, pods, n_min, B):
    """pods x windows matrices of net flow and of trading indicators."""
    ix = {p: i for i, p in enumerate(pods)}; n = n_min // B; F = np.zeros((len(pods), n), np.int64); T = np.zeros((len(pods), n), bool)
    i = np.array([ix[p] for p in a[:, 0]]); w = a[:, 1] // B
    np.add.at(F, (i, w), a[:, 2]); T[i, w] = True
    return F, T
def firm_measures(coins, n_min):
    r = {}
    for B in BS:
        num = dict(p=0., act=0., act_w=0., z=0., s=0., net=0., gross=0.); wt = 0.
        for a, px in coins.values():
            pods = np.unique(a[:, 0]); F, T = flow(a, pods, n_min, B); tot, ntr = F.sum(0), T.sum(0); A = np.abs(F).astype(float) * px
            for i in range(len(pods)):
                w = A[i].sum() if A[i].any() else 0.
                if w == 0: continue
                z = (tot - F[i]) == 0; oth = (ntr - T[i]) > 0
                num["p"] += w * z.mean(); num["z"] += A[i][z].sum(); num["s"] += w; wt += w
                if oth.any(): num["act"] += w * z[oth].mean(); num["act_w"] += w
            num["net"] += np.abs(tot).sum() * px; num["gross"] += A.sum()
        r[B] = dict(p_atom=num["p"] / wt, kink_share=num["z"] / num["s"], active_atom=num["act"] / num["act_w"] if num["act_w"] else np.nan,
                    cross_pod_netting=1 - num["net"] / num["gross"]) if wt else None
    return r
def m_curve(coins, n_min, rng, B=15, draws=20):
    act = np.unique(np.concatenate([a[:, 0] for a, _ in coins.values()])); C = []
    for a, px in coins.values():
        F, T = flow(a, act, n_min, B); C.append((F, T, np.abs(F).sum() * px))
    W = sum(c[2] for c in C); m, out = 1, {}
    while m <= len(act) and W > 0:
        p, q, qw = [], [], []
        for _ in range(draws if m < len(act) else 1):
            s = rng.choice(len(act), m, replace=False); pp = qq = ww = 0.
            for F, T, w in C:
                S, tr = F[s].sum(0) == 0, T[s].any(0); pp += w * S.mean()
                if tr.any(): qq += w * S[tr].mean(); ww += w
            p.append(pp / W)
            if ww: q.append(qq / ww)
        out[m] = (float(np.mean(p)), float(np.mean(q)) if q else np.nan); m *= 2
    return out, len(act)
def fe_slope(groups):
    x = [np.asarray(g[0]) - np.mean(g[0]) for g in groups]; y = [np.asarray(g[1]) - np.mean(g[1]) for g in groups]
    return sum((a * b).sum() for a, b in zip(x, y)) / sum((a * a).sum() for a in x)
def boot(f, items, rng, n=2000):
    b = [f([items[i] for i in rng.integers(0, len(items), len(items))]) for _ in range(n)]
    return [float(v) for v in np.nanpercentile(b, [2.5, 97.5])]
def analyse(firms, start, end, skip):
    rng, res, drop = np.random.default_rng(SEED), [], dict(short=0, one_pod=0)
    for firm in firms:
        coins, n_min, cut = firm_arrays(firm, start, end, skip)
        act = {p for a, _ in coins.values() for p in np.unique(a[:, 0])}
        if n_min < 1440: drop["short"] += 1; continue
        if len(act) < 2: drop["one_pod"] += 1; continue
        c, k = m_curve(coins, n_min, rng)
        res.append(dict(pods=len(firm), active_pods=len(act), hours=n_min / 60, cut=cut, fills=int(sum(len(a) for a, _ in coins.values())), n_min=n_min, B=firm_measures(coins, n_min), M=c))
    out = dict(firms=len(res), dropped=drop, truncated=sum(r["cut"] for r in res), fills=sum(r["fills"] for r in res), active_pods=sorted(r["active_pods"] for r in res), median_hours=float(np.median([r["hours"] for r in res])), by_window={}, slopes={})
    for B in BS:
        out["by_window"][B] = {}
        for k in ("p_atom", "kink_share", "active_atom", "cross_pod_netting"):
            v = np.array([r["B"][B][k] for r in res]); v = v[~np.isnan(v)]
            out["by_window"][B][k] = dict(n=len(v), median=float(np.median(v)), mean=float(v.mean()), median_ci=boot(np.median, list(v), rng), mean_ci=boot(np.mean, list(v), rng))
        v = [r["B"][B]["kink_share"] / r["B"][B]["p_atom"] for r in res if r["B"][B]["p_atom"] > 0]
        out["by_window"][B]["ratio_kink_to_atom"] = dict(n=len(v), median=float(np.median(v)), median_ci=boot(np.median, v, rng))
    def L(v, n): return np.log(v if v > 0 else 1 / (2 * n))
    S = {}
    for name, k in (("B_all_windows", "p_atom"), ("B_active_windows", "active_atom")):
        S[name] = [([np.log(B) for B in BS], [L(r["B"][B][k], r["n_min"] // B) for B in BS]) for r in res if not np.isnan(r["B"][BS[0]][k])]
        out["slopes"][name + "_zeros"] = int(sum(r["B"][B][k] == 0 for r in res for B in BS))
    for name, j in (("M_all_windows", 0), ("M_active_windows", 1)):
        S[name] = [([np.log(m) for m in r["M"]], [L(v[j], r["n_min"] // 15) for v in r["M"].values()]) for r in res if len(r["M"]) >= 2 and not any(np.isnan(v[j]) for v in r["M"].values())]
        out["slopes"][name + "_zeros"] = int(sum(v[j] == 0 for r in res for v in r["M"].values()))
    for k, g in S.items():
        ci = boot(fe_slope, g, rng); out["slopes"][k] = dict(n_firms=len(g), slope=float(fe_slope(g)), ci=ci, prediction=-.5, reading="consistent" if ci[0] <= -.5 <= ci[1] else "rejected")
    return out
def selftest():
    rng = np.random.default_rng(1); end = 7 * DAY
    def firm(M, conditioning=False):                       # every pod trades one lot +/-1 or 0 every minute
        F = rng.choice([-1, 0, 1], (M, 10080), p=[.25, .5, .25])
        if conditioning: F[0] = np.where(F[1:].sum(0) != 0, F[0], 0)
        return {k: {"fills": [[int(t) * MIN, "X", "B" if F[k, t] > 0 else "A", "1", "1", 0] for t in np.nonzero(F[k])[0]]} for k in range(M)}
    r = analyse([firm(8) for _ in range(6)], 0, end, set())
    b, m = r["slopes"]["B_all_windows"], r["slopes"]["M_all_windows"]
    print("i.i.d. pods: B slope %.3f, M slope %.3f (theory -0.5; M=1 atom is above its asymptote)" % (b["slope"], m["slope"])); assert abs(b["slope"] + .5) < .05 and abs(m["slope"] + .5) < .12
    q = r["by_window"][1]; print("kink/atom ratio, independent pods %.3f" % q["ratio_kink_to_atom"]["median"]); assert abs(q["ratio_kink_to_atom"]["median"] - 1) < .05
    c, n, _ = firm_arrays(firm(4, True), 0, end, set()); a, px = c["X"]; F, _ = flow(a, np.arange(4), n, 1); z = F[1:].sum(0) == 0
    print("conditioning pod keeps kink share", np.abs(F[0])[z].sum() / np.abs(F[0]).sum()); assert np.abs(F[0])[z].sum() == 0
    print("selftest PASS")
if __name__ == "__main__":
    if sys.argv[1] == "--selftest": selftest(); sys.exit()
    D = Path(sys.argv[1]); M = json.loads((D / "meta.json").read_text()); st = json.loads((D / "state.json").read_text())
    skip = set(json.loads((Path(__file__).resolve().parents[2] / "thesis/evidence/H1_universe.json").read_text())["symbols"])
    firms = [json.load(gzip.open(f)) for f in sorted(glob.glob(str(D / "firm_*.json.gz")))]
    if "--no-probe" not in sys.argv:
        cuts = json.loads((D / "truncation.json").read_text())                    # AMENDMENTS.md A1
        for firm in firms:
            for p, d in firm.items(): d["cut"] = cuts[p]
    R = analyse(firms, M["start"], M["end"], skip)
    R["sample"] = dict(frame=M["frame"], walked=st["i"], fewer_than_3_pods=st["few_pods"], no_fill=st["no_fill"], kept=len(st["kept"]), start_ms=M["start"], end_ms=M["end"], h1_coins_excluded=len(skip))
    Path(sys.argv[2]).write_text(json.dumps(R, indent=1) + "\n"); print(json.dumps(R, indent=1))
