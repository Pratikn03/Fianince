"""Second implementation of the atom counts, plain Python (Decimal, dicts), from raw files, 10 random days per market.
Shares no function with core.py/extract.py. Usage: second.py RAWDIR EXTRACTDIR OUTJSON"""
import sys, csv, io, glob, json, random, zipfile, datetime as dt
from decimal import Decimal as Dc
from collections import defaultdict
raw, ex, outp = sys.argv[1:4]
def lab(n): return "1" if n == 1 else "2" if n == 2 else "3-5" if n < 6 else "6-10" if n < 11 else "11-25" if n < 26 else "26+"
def count(net, act):
    """net[(who, period)][loc]; act = same keys, set of locations with an award"""
    T = defaultdict(lambda: [0, 0, 0, 0])
    for k, L in net.items():
        b = T[lab(len(act[k]))]; b[2] += 1; b[3] += sum(L.values()) == 0
        for l, v in L.items():
            if v != 0: b[0] += 1; b[1] += sum(x for m, x in L.items() if m != l) == 0
    return {k: v for k, v in sorted(T.items())}
def add(net, act, who, per, loc, v): net[who, per][loc] += v; act[who, per].add(loc)
def ercot(path):
    H, A, HD, AD = defaultdict(lambda: defaultdict(Dc)), defaultdict(set), defaultdict(lambda: defaultdict(Dc)), defaultdict(set)
    with zipfile.ZipFile(path) as z:
        for n in z.namelist():
            sg = 1 if "EnergyOnlyOfferAwards" in n else -1 if "EnergyBidAwards" in n else 0
            if not sg: continue
            r = csv.reader(io.TextIOWrapper(z.open(n), "utf-8")); next(r)
            for row in r:
                v = abs(Dc(row[4])) * sg; day = row[0]
                if v == 0: continue
                add(H, A, row[3].strip(), row[1], row[2].strip(), v); add(HD, AD, row[3].strip(), 0, row[2].strip(), v)
    return dt.datetime.strptime(day, "%m/%d/%Y").date(), count(H, A), count(HD, AD)
def isone(path):
    k = path[-12:-4]; P = {}
    for r in csv.reader(open(f"{raw}/isone_lmp/{k}.csv")):
        if r[0] == "D" and r[4] == ".H.INTERNAL_HUB": P[r[2]] = Dc(r[6])
    H, A, HD, AD = defaultdict(lambda: defaultdict(Dc)), defaultdict(set), defaultdict(lambda: defaultdict(Dc)), defaultdict(set)
    for r in csv.reader(open(path)):
        if r[0] != "D" or r[6] not in ("INC", "DEC"): continue
        for j in range(8, len(r) - 1, 2):
            if r[j + 1] == "" or Dc(r[j + 1]) == 0: continue
            if (Dc(r[j]) <= P[r[2]]) if r[6] == "INC" else (Dc(r[j]) >= P[r[2]]):
                v = Dc(r[j + 1]) * (1 if r[6] == "INC" else -1); add(H, A, r[3], r[2], r[4], v); add(HD, AD, r[3], 0, r[4], v)
    return dt.date(int(k[:4]), int(k[4:6]), int(k[6:])), count(H, A), count(HD, AD)
if __name__ == "__main__":
    import numpy as np, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import core   # used only for the comparison side
    out = json.load(open(outp)); random.seed(20261221); skip = {dt.date(2024, 11, 3), dt.date(2025, 3, 9), dt.date(2025, 11, 2), dt.date(2026, 3, 8)}
    for src, fn, F in (("ercot", ercot, sorted(glob.glob(f"{raw}/ercot/*.zip"))[5:-5]), ("isone", isone, sorted(glob.glob(f"{raw}/isone_bids/*.csv")))):
        Z = np.load(f"{ex}/{src}.npz"); res = []; dd, ii, ll, hh, qq = (Z[c] for c in ("day", "i", "l", "h", "q")); act = (Z["s"] + Z["d"]) > 0
        for f in random.sample(F, 10):
            d, h, dy = fn(f)
            if d in skip: continue
            m = (dd == (d - dt.date(2024, 8, 1)).days) & act; i, l, t, q = (x[m].astype(np.int64) for x in (ii, ll, hh, qq)); mine = []
            for a_, (I, L, C, Q) in (("h", (i, l, t, q)), ("d", core.aggregate(i, l, t * 0, q))):
                a = core.atoms(I, C, Q); T = {}
                for n, p, zr, tot in zip(a["n"], a["npos"], a["nzero"], a["tot"]): b = T.setdefault(lab(n), [0, 0, 0, 0]); b[0] += int(p); b[1] += int(zr); b[2] += 1; b[3] += int(tot == 0)
                mine.append(T)
            res.append(dict(day=str(d), hour_equal=mine[0] == h, day_equal=mine[1] == dy, positions=sum(v[0] for v in h.values()), zeros=sum(v[1] for v in h.values()), whole_zero=sum(v[3] for v in h.values())))
        out[src]["second_implementation"] = dict(days=len(res), all_equal=all(r["hour_equal"] and r["day_equal"] for r in res), positions=sum(r["positions"] for r in res), atoms=sum(r["zeros"] for r in res), whole_zero=sum(r["whole_zero"] for r in res)); print(src, out[src]["second_implementation"], [r for r in res if not (r["hour_equal"] and r["day_equal"])])
    json.dump(out, open(outp, "w"), indent=1)
