"""Download MISO monthly archives with resume and a sha256 manifest. Usage: python -I download.py OUTDIR"""
import sys, os, subprocess, hashlib, json, zipfile, datetime
from concurrent.futures import ThreadPoolExecutor
out = sys.argv[1]; os.makedirs(out, exist_ok=True)
B = "https://docs.misoenergy.org/marketreports/"
months = [f"{y}{m:02d}" for y in range(2009, 2013) for m in range(1, 13) if (y, m) >= (2009, 8)]
jobs = [m + s for s in ("_bids_cb_csv.zip", "_da_lmp_csv.zip", "_rt_lmp_final_csv.zip") for m in months]
def get(f):
    p = os.path.join(out, f)
    for _ in range(6):
        if not os.path.exists(p):
            r = subprocess.run(["curl", "-sSfL", "-C", "-", "--retry", "3", "-m", "900", "-o", p + ".part", B + f],
                               capture_output=True, text=True)
            if r.returncode: err = r.stderr.strip(); continue
            os.rename(p + ".part", p)
        try:
            with zipfile.ZipFile(p) as z:
                if z.testzip() is None: break
        except zipfile.BadZipFile: pass
        err = "bad zip"; os.remove(p)
    else:
        print("FAILED", f, err, flush=True); return dict(file=f, url=B + f, error=err)
    h = hashlib.sha256(open(p, "rb").read()).hexdigest()
    return dict(file=f, url=B + f, bytes=os.path.getsize(p), sha256=h)
with ThreadPoolExecutor(3) as ex: res = list(ex.map(get, jobs))
json.dump(dict(finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), files=res),
          open(os.path.join(out, "MANIFEST.json"), "w"), indent=1)
print("done", sum("sha256" in r for r in res), "of", len(res), sum(r.get("bytes", 0) for r in res) / 1e9, "GB")
