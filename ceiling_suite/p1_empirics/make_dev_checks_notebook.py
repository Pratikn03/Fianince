"""Builds P1_Dev_Checks_Colab.ipynb: the development-period checks of p1_dev_checks.py on the cached TWSE responses
in the author's Drive folder P1T_raw (2013-01-02 to 2016-12-30 only; nothing after 2016 is read or requested)."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = {name: (HERE / name).read_text() for name in ("p1t_executor.py", "p1m_core.py", "p1_dev_checks.py")}
SHA = {name: hashlib.sha256(s.encode()).hexdigest() for name, s in SRC.items()}

INTRO = """# Paper 1: development-period checks for the AI referee reports (28 November 2026)

**Not registered. Development data 2013-01-02 to 2016-12-30 only.** The notebook reads only the cached TWSE
responses for 2013-2016 in your Drive folder `P1T_raw` (it downloads a file only if it is missing, and refuses any
request after 2016-12-30). The validation and holdout periods are not read.

It computes, with `p1_dev_checks.py` (embedded below with its SHA-256):
1. the test of equal lagged-flow impacts across the three classes, with intervals for the class-specific impacts and
   contributions (mean block 20 and 60);
2. the estimates and information measures under the baseline, limit-excluded and first-differenced specifications;
3. Table 3's bootstrap intervals with mean block 60.

**Run:** Runtime -> Run all, allow Drive access. It takes about 10-20 minutes. At the end it saves
`p1_dev_checks_results.json` and `.zip` in `P1T_raw` and downloads the zip. Send the zip back (or leave it in Drive).
"""

CODE = r'''import os, io, json, gzip, time, zipfile, hashlib, datetime, re, sys, calendar, shutil
import urllib.request, urllib.parse
import numpy as np

SOURCES = __SOURCES__
SHAS = __SHAS__
for name, src in SOURCES.items():
    assert hashlib.sha256(src.encode()).hexdigest() == SHAS[name], name + " sha mismatch"
    open(name, "w").write(src)
sys.path.insert(0, ".")
import p1t_executor as ex, p1m_core as pm, p1_dev_checks as dc

try:
    from google.colab import drive
    drive.mount("/content/drive")
    ROOT = "/content/drive/MyDrive/P1T_raw"
except Exception:
    ROOT = os.environ.get("P1T_RAW_DIR", "P1T_raw")
for sub in ("T86", "MI", "TWT49U", "FMTQIK"):
    os.makedirs(os.path.join(ROOT, sub), exist_ok=True)

START, END = "20130102", "20161230"
H = {"User-Agent": "Mozilla/5.0 (academic research; P1 development checks)"}
MAN = os.path.join(ROOT, "manifest.jsonl")

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def fetch(path, url, params, want_date=None):
    assert all(str(v) <= "20161231" for v in params.values() if str(v)[:2] == "20"), "request after 2016"
    fn = os.path.join(ROOT, path + ".json.gz")
    if os.path.exists(fn):
        return json.loads(gzip.open(fn).read())
    print("not on Drive, downloading", path, flush=True)
    for attempt in range(6):
        try:
            full_url = url + "?" + urllib.parse.urlencode(params)
            with urllib.request.urlopen(urllib.request.Request(full_url, headers=H), timeout=60) as resp:
                raw = resp.read()
                if resp.status == 200:
                    j = json.loads(raw.decode("utf-8"))
                    if want_date is not None and j.get("stat") == "OK" and j.get("date") != want_date:
                        raise SystemExit(f"DATE MISMATCH {path}: asked {want_date}, got {j.get('date')}")
                    gzip.open(fn, "wb").write(raw)
                    with open(MAN, "a") as m:
                        m.write(json.dumps({"path": path, "url": full_url, "sha256": hashlib.sha256(raw).hexdigest(), "utc": now()}) + "\n")
                    time.sleep(3.5)
                    return j
        except SystemExit:
            raise
        except Exception as e:
            print("retry", path, repr(e))
        time.sleep(30 * (attempt + 1))
    raise RuntimeError("failed " + path)

def load(sub, d):
    return json.loads(gzip.open(os.path.join(ROOT, sub, d + ".json.gz")).read())

days = []
for y in range(2013, 2017):
    for mth in range(1, 13):
        j = fetch(f"FMTQIK/{y}{mth:02d}", "https://www.twse.com.tw/rwd/zh/afterTrading/FMTQIK",
                  {"date": f"{y}{mth:02d}01", "response": "json"})
        for row in j.get("data", []):
            dg = re.sub(r"[^0-9]", "", row[0]); d = str(int(dg[:-4]) + 1911) + dg[-4:]
            if START <= d <= END:
                days.append(d)
days = sorted(set(days))
assert days[0] >= START and days[-1] <= END
print(len(days), "trading days", days[0], days[-1], flush=True)
for k, d in enumerate(days):
    fetch(f"T86/{d}", "https://www.twse.com.tw/rwd/zh/fund/T86", {"date": d, "selectType": "ALLBUT0999", "response": "json"}, d)
    fetch(f"MI/{d}", "https://www.twse.com.tw/rwd/zh/afterTrading/MI_INDEX", {"date": d, "type": "ALLBUT0999", "response": "json"}, d)
    if k % 200 == 0:
        print("verified cached day", k, "/", len(days), d, flush=True)
ev = set()
for y in range(2013, 2017):
    for mth in range(1, 13):
        a = f"{y}{mth:02d}01"; b = f"{y}{mth:02d}{calendar.monthrange(y, mth)[1]:02d}"
        ev |= ex.parse_twt49u(fetch(f"TWT49U/{y}{mth:02d}", "https://www.twse.com.tw/rwd/zh/exRight/TWT49U",
                                    {"startDate": a, "endDate": b, "response": "json"}))

P = ex.build_panel(((d, load("T86", d), load("MI", d)) for d in days), ev)
assert max(P.dates) <= END
mask = np.ones(len(P.dates), bool)
prep = ex.prepare(P, mask)
t0 = time.time()
res = dc.run_all(prep, mask)
out = {"spec": "P1 development-period checks (28 November 2026; not registered)", "computed_utc": now(),
       "period": [P.dates[0], P.dates[-1]], "n_days": len(P.dates), "seconds": time.time() - t0,
       "source_sha256": SHAS, **res}
OUT = "p1_dev_checks_results"
json.dump(out, open(OUT + ".json", "w"), indent=1, ensure_ascii=False, default=float)
with zipfile.ZipFile(OUT + ".zip", "w", zipfile.ZIP_DEFLATED) as z:
    z.write(OUT + ".json")
shutil.copy(OUT + ".json", os.path.join(ROOT, OUT + ".json"))
shutil.copy(OUT + ".zip", os.path.join(ROOT, OUT + ".zip"))

print("\n=== SUMMARY ===")
ei = out["equal_impact"]["block20"]
print("kappa by class:", {c: ei["ci"][f"kappa_{c}"]["est"] for c in pm.CLASSES}, "Wald p:", ei["p_chi2"], "bootstrap p:", ei["p_bootstrap"])
for s, r in out["specs"].items():
    print(s, "tag rate", r["Q1"]["tag_rate_per_stock_day"], "price rate", r["Q1"]["price_rate_per_stock_day"],
          "ratio", r["Q1"]["information_ratio_tags_to_prices"])
try:
    from google.colab import files
    files.download(OUT + ".zip")
except Exception:
    print("Saved", OUT + ".zip locally and in", ROOT)
'''

code = CODE.replace("__SOURCES__", json.dumps(SRC)).replace("__SHAS__", json.dumps(SHA))
nb = {"cells": [{"cell_type": "markdown", "metadata": {}, "source": INTRO.splitlines(keepends=True)},
                {"cell_type": "code", "metadata": {}, "execution_count": None, "outputs": [],
                 "source": code.splitlines(keepends=True)}],
      "metadata": {"kernelspec": {"display_name": "Python 3", "language": "python", "name": "python3"},
                   "language_info": {"name": "python"}},
      "nbformat": 4, "nbformat_minor": 5}
(HERE / "P1_Dev_Checks_Colab.ipynb").write_text(json.dumps(nb, indent=1))
print("wrote P1_Dev_Checks_Colab.ipynb", SHA)
