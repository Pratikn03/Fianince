"""Builds P1_Stationarity_Colab.ipynb: the data part (Part B) of p1_stationarity_checks.py on the cached TWSE
responses in the authors' Drive folder P1T_raw (2013-01-02 to 2016-12-30 only; nothing after 2016 is read or
requested). Post hoc, not registered (master plan of 4 December 2026, Fix 11)."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
NAMES = ("p1t_executor.py", "p1m_core.py", "p1_dev_checks.py", "p1_stationarity_checks.py")
SRC = {name: (HERE / name).read_text() for name in NAMES}
SHA = {name: hashlib.sha256(s.encode()).hexdigest() for name, s in SRC.items()}

INTRO = """# Paper 1: stationarity and horizon checks on the development period (4 December 2026)

**Post hoc, not registered. Development data 2013-01-02 to 2016-12-30 only.** The notebook reads only the cached
TWSE responses for 2013-2016 in your Drive folder `P1T_raw` (it downloads a file only if it is missing, and refuses
any request after 2016-12-30). The validation and holdout periods are not read. The registered pipeline is used as
it is.

It computes, with `p1_stationarity_checks.py` (embedded below with its SHA-256; the pass rules are fixed in that
file):
1. per stock and class, the augmented Dickey-Fuller and KPSS tests on the class flow and the stock's own
   persistence estimate, with the share of stocks that pass (rule T11.2);
2. the pooled rules under the registered proxy, its first difference and its innovations (rule T11.3);
3. a pooled rule with the level and the last change together;
4. local projections of each class's flow at lags 0, 1, 2, 3 and 5.

**Run:** Runtime -> Run all, allow Drive access. It takes about 10-20 minutes. At the end it saves
`p1_stationarity_results.json` and `.zip` in `P1T_raw` and downloads the zip. Send the zip back (or leave it in
Drive). The run is made once: if the results file is already in `P1T_raw`, the notebook loads it and computes nothing.
"""

LOADER = r'''import os, io, json, gzip, time, zipfile, hashlib, datetime, re, sys, calendar, shutil
import urllib.request, urllib.parse
import numpy as np

SOURCES = __SOURCES__
SHAS = __SHAS__
for name, src in SOURCES.items():
    assert hashlib.sha256(src.encode()).hexdigest() == SHAS[name], name + " sha mismatch"
    open(name, "w").write(src)
sys.path.insert(0, ".")
import p1t_executor as ex, p1m_core as pm, p1_dev_checks as dc, p1_stationarity_checks as sc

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
'''

ANALYSIS = r'''OUT = "p1_stationarity_results"
saved = os.path.join(ROOT, OUT + ".json")
if os.path.exists(saved):
    out = json.load(open(saved))
    print("results file already in", ROOT, "- loaded, nothing computed (the run is made once)")
else:
    assert max(days) <= "20161230" and min(days) >= "20130102", "dates outside the development period"
    P = ex.build_panel(((d, load("T86", d), load("MI", d)) for d in days), ev)
    assert max(P.dates) <= "20161230"
    mask = np.ones(len(P.dates), bool)
    prep = ex.prepare(P, mask)
    t0 = time.time()
    res = sc.run_part_b(prep, mask)
    out = {"spec": "P1 stationarity and horizon checks, development period (4 December 2026; post hoc, not registered)",
           "computed_utc": now(), "period": [P.dates[0], P.dates[-1]], "n_days": len(P.dates),
           "seconds": time.time() - t0, "source_sha256": SHAS, **res}
    json.dump(out, open(OUT + ".json", "w"), indent=1, ensure_ascii=False, default=float)
    with zipfile.ZipFile(OUT + ".zip", "w", zipfile.ZIP_DEFLATED) as z:
        z.write(OUT + ".json")
    shutil.copy(OUT + ".json", os.path.join(ROOT, OUT + ".json"))
    shutil.copy(OUT + ".zip", os.path.join(ROOT, OUT + ".zip"))

print("\n=== SUMMARY ===")
ps = out["per_stock"]
print("stocks tested:", ps["stocks"])
for c in pm.CLASSES:
    print(c, "ADF p < 0.05:", round(ps["series"][c]["share_adf_p_below_0_05"], 3),
          "| KPSS p > 0.05:", round(ps["series"][c]["share_kpss_p_above_0_05"], 3),
          "| own |r| < 1 and ADF, first-differenced rule:", round(ps["rules"]["differenced"][c]["share_abs_r_below_1_and_adf"], 3))
print("T11.2", "PASS" if ps["T11_2_passed"] else "FAIL")
t3 = out["T11_3"]
print("foreign response: level", t3["foreign_w_level"]["est"], t3["foreign_w_level"]["ci95"],
      "| innovations", t3["foreign_w_innovations"]["est"], t3["foreign_w_innovations"]["ci95"],
      "| first-differenced", t3["foreign_w_first_differenced"]["est"], t3["foreign_w_first_differenced"]["ci95"])
print("T11.3", "PASS" if t3["passed"] else "FAIL")
en = out["encompassing"]["Foreign"]
print("foreign, both horizons: response to the level", en["response_to_level"]["est"], en["response_to_level"]["ci95"],
      "| to the last change", en["response_to_last_change"]["est"], en["response_to_last_change"]["ci95"])
print("foreign local projections (lag: estimate):", {h: round(v["est"], 4) for h, v in out["local_projections"]["Foreign"].items()})
try:
    from google.colab import files
    if os.path.exists(OUT + ".zip"):
        files.download(OUT + ".zip")
except Exception:
    print("Saved", OUT + ".zip in", ROOT)
'''


def build(path=None):
    code = LOADER.replace("__SOURCES__", json.dumps(SRC)).replace("__SHAS__", json.dumps(SHA)) + "\n" + ANALYSIS
    nb = {"cells": [{"cell_type": "markdown", "metadata": {}, "source": INTRO.splitlines(keepends=True)},
                    {"cell_type": "code", "metadata": {}, "execution_count": None, "outputs": [],
                     "source": code.splitlines(keepends=True)}],
          "metadata": {"kernelspec": {"display_name": "Python 3", "language": "python", "name": "python3"},
                       "language_info": {"name": "python"}},
          "nbformat": 4, "nbformat_minor": 5}
    path = Path(path) if path else HERE / "P1_Stationarity_Colab.ipynb"
    path.write_text(json.dumps(nb, indent=1))
    return path


if __name__ == "__main__":
    print("wrote", build(), SHA)
