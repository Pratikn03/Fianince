"""Daily bars 2014-01-01..2024-12-31 for current HKEX main-board equities and exchange-traded products (HKD counters).
Raw JSON only; prints counts, never contents. usage: python -I download_hk.py HKDIR PYLIB"""
import sys, os, time, json, urllib.request, urllib.error
D, L = sys.argv[1:3]; sys.path.insert(0, L)
import openpyxl
from concurrent.futures import ThreadPoolExecutor
rows = list(openpyxl.load_workbook(D + "/ListOfSecurities.xlsx").active.iter_rows(values_only=True))[3:]
S = [(r[0], r[2], r[3], r[7]) for r in rows if r[0] and r[16] == "HKD" and
     ((r[2] == "Equity" and r[3] == "Equity Securities (Main Board)") or r[2] == "Exchange Traded Products")]
json.dump(S, open(D + "/universe.json", "w")); print(len(S), flush=True)
UA = {"User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36"}
def get(s):
    c = str(int(s[0])).zfill(4); p = f"{D}/yahoo/{c}.json"
    if os.path.exists(p): return "have"
    u = f"https://query1.finance.yahoo.com/v8/finance/chart/{c}.HK?period1=1388534400&period2=1735660800&interval=1d&events=split"
    for k in range(6):
        try:
            b = urllib.request.urlopen(urllib.request.Request(u, headers=UA), timeout=40).read()
            open(p, "wb").write(b); time.sleep(.6); return "ok"
        except urllib.error.HTTPError as e:
            if e.code in (400, 404): open(p, "w").write("{}"); time.sleep(.6); return str(e.code)
        except Exception: pass
        time.sleep(10 * (k + 1))
    return "FAIL"
n = {}
with ThreadPoolExecutor(2) as ex:
    for i, r in enumerate(ex.map(get, S)):
        n[r] = n.get(r, 0) + 1
        if i % 300 == 0: print(i, n, flush=True)
print("done", n)
