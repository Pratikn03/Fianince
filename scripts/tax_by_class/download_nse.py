"""Download NSE daily archive files (public, no login). Writes raw bytes only; prints counts, never contents.
usage: python -I download_nse.py OUTDIR"""
import sys, os, time, datetime as dt, urllib.request, urllib.error
from concurrent.futures import ThreadPoolExecutor
OUT = sys.argv[1]; H = "https://nsearchives.nseindia.com"
UA = {"User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36"}
def jobs():
    d = dt.date(2012, 1, 2)
    while d <= dt.date(2026, 12, 18):
        if d.weekday() < 5:
            s = d.strftime("%Y%m%d")
            yield f"{H}/content/nsccl/fao_participant_vol_{d:%d%m%Y}.csv", f"{OUT}/pv/{s}.csv"
            yield f"{H}/content/indices/ind_close_all_{d:%d%m%Y}.csv", f"{OUT}/idx/{s}.csv"
            if d <= dt.date(2016, 12, 31):
                yield f"{H}/archives/equities/cat/cat_turnover_{d:%d%m%y}.xls", f"{OUT}/cat/{s}.xls"
        d += dt.timedelta(1)
def get(j):
    u, p = j
    if os.path.exists(p) or os.path.exists(p + ".404"): return "have"
    for k in range(5):
        try:
            b = urllib.request.urlopen(urllib.request.Request(u, headers=UA), timeout=40).read()
            if b[:200].lstrip().lower().startswith(b"<!doctype"): raise ValueError("html")
            open(p, "wb").write(b); time.sleep(0.35); return "ok"
        except urllib.error.HTTPError as e:
            if e.code == 404: open(p + ".404", "w").close(); time.sleep(0.35); return "404"
        except Exception: pass
        time.sleep(4 * (k + 1))
    return "FAIL " + u
if __name__ == "__main__":
    n = {}
    with ThreadPoolExecutor(6) as ex:
        for i, r in enumerate(ex.map(get, jobs())):
            if r.startswith("FAIL"): print(r, flush=True); r = "FAIL"
            n[r] = n.get(r, 0) + 1
            if i % 1000 == 0: print(i, n, flush=True)
    print("done", n)
