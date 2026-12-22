"""Download raw files. Usage: download.py {ercot|isone} RAWDIR. Window: delivery days 2024-08-01 to 2026-07-31.
Generic user agent, 4 parallel connections per source, skips files already complete."""
import sys, os, json, time, zipfile, datetime as dt, subprocess
from concurrent.futures import ThreadPoolExecutor
src, raw = sys.argv[1:3]; UA = "Mozilla/5.0"
D0, D1 = dt.date(2024, 8, 1), dt.date(2026, 7, 31)
days = [D0 + dt.timedelta(i) for i in range((D1 - D0).days + 1)]
def get(url, out, ok):
    if os.path.exists(out): return "have"
    for k in range(5):
        subprocess.run(["curl", "-sL", "-A", UA, "-m", "300", "-o", out + ".part", url])
        try:
            if ok(out + ".part"): os.replace(out + ".part", out); time.sleep(.3); return "ok"
        except Exception: pass
        time.sleep(5 * (k + 1))
    return "FAIL"
def zok(p):
    with zipfile.ZipFile(p) as z: return any("EnergyBidAwards" in n for n in z.namelist())
def cok(p):
    with open(p, "rb") as f: h = f.read(100); f.seek(-200, 2); t = f.read()
    return h.startswith(b'"C"') and b'"T"' in t
jobs = []
if src == "ercot":
    u = "https://www.ercot.com/misapp/servlets/IceDocListJsonWS?reportTypeId=13051"
    L = json.loads(subprocess.run(["curl", "-sL", "-A", UA, u], capture_output=True).stdout)["ListDocsByRptTypeRes"]["DocumentList"]
    json.dump(L, open(f"{raw}/ercot_list.json", "w"))
    for a in L:   # delivery day is 60 days before publication; +-3 days of slack, exact day read from the file
        d = a["Document"]; p = dt.date.fromisoformat(d["PublishDate"][:10])
        if D0 + dt.timedelta(57) <= p <= D1 + dt.timedelta(63):
            jobs.append((f"https://www.ercot.com/misdownload/servlets/mirDownload?doclookupId={d['DocID']}", f"{raw}/ercot/{p}_{d['DocID']}.zip", zok))
else:
    b = "https://www.iso-ne.com/static-transform/csv/histRpts/"
    for d in days:
        s = d.strftime("%Y%m%d")
        jobs.append((f"{b}da-dmd-bid/hbdayaheaddemandbid_{s}.csv", f"{raw}/isone_bids/{s}.csv", cok))
        jobs.append((f"{b}da-lmp/WW_DALMP_ISO_{s}.csv", f"{raw}/isone_lmp/{s}.csv", cok))
print(src, len(jobs), "jobs", flush=True); n = {}
with ThreadPoolExecutor(4) as ex:
    for (u, o, _), r in zip(jobs, ex.map(lambda j: get(*j), jobs)):
        n[r] = n.get(r, 0) + 1
        if r == "FAIL": print("FAIL", os.path.basename(o), flush=True)
        if sum(n.values()) % 100 == 0: print(n, flush=True)
print("done", n)
