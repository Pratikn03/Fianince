"""Independent second implementation of the primary estimate, standard library only, straight from the raw files.
Day-by-day regression form: with day weights equal inside each window the OLS coefficient on Post x Futures equals the DiD of means.
usage: python -I india_second.py 2026|2013 NSEDIR"""
import sys, re, math, pathlib, statistics as S
ev, D = sys.argv[1:3]
W = {"2026": (["202601", "202602", "202603"], ["202604", "202605", "202606"]), "2013": (["201303", "201304", "201305"], ["201306", "201307", "201308"])}[ev]
def day(p):
    pro = tot = None
    for ln in p.read_text(encoding="latin-1").splitlines():
        a = [t.strip().strip('"') for t in ln.split(",")]
        if a[0].upper() == "PRO": pro = [float(t or 0) for t in a[1:13]]
        if a[0].upper() == "TOTAL": tot = [float(t or 0) for t in a[1:13]]
    return pro, tot
allv = {}
for p in sorted(pathlib.Path(D, "pv").glob("*.csv")):
    if W[0][0] <= p.stem[:6] <= "202607" and abs(int(p.stem[:4]) - int(ev)) <= 1:
        r = day(p)
        if r[0] and r[1]: allv[p.stem] = r
ds = sorted(allv); fs = [allv[d][1][2] + allv[d][1][3] for d in ds]
good = {d for i, d in enumerate(ds) if fs[i] >= .2 * S.median(fs[max(0, i - 20): i + 21])}
def did(d):
    p, t = allv[d]; g = lambda *k: math.log(sum(p[i] for i in k) / (sum(t[i] for i in k) - sum(p[i] for i in k)))
    return .5 * (g(0, 1) - g(4, 5, 6, 7)) + .5 * (g(2, 3) - g(8, 9, 10, 11))
m = [[did(d) for d in ds if d[:6] in w and d in good] for w in W]
print(ev, "days", len(m[0]), len(m[1]), "D =", repr(S.fmean(m[1]) - S.fmean(m[0])))
