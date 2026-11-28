"""Ranges (P1M Q2/Q3) under the development-period specifications of p1_dev_checks.py. Not registered.

Input: results/p1_dev_checks_results.json (the Colab run of p1_dev_checks.py on 2013-2016 development data). The
ranges depend on the data only through the estimates, so no data are read here. The computation is P1M-A1 part A
(p1m_a1_core.constrained_ranges) and P1M Q2 (p1m_core.ranges), imported unchanged, with the P1M box rule
hbar = 1 - sum_j a_j (floor 0.01) and the indistinguishability threshold J0 of P1M.

Configurations, for each specification:
  P_panel   every weight nonnegative (the positive class of the lower bounds), memories in [0, 0.99], whole panel;
  P_stock   the same for one stock (median stock-days);
  T_panel   each weight has the sign of that specification's tagged estimate, whole panel;
  free      P1M's unconstrained search (memories in (-0.99, 0.99), weights of either sign), whole panel.
Under first differencing the tagged signs are (-, +, -), so T_panel uses that sign pattern (variant "TD").

Run: python p1_dev_ranges.py   (writes results/p1_dev_ranges_results.json; finished configurations are kept in
results/p1_dev_ranges_partial/ and a restart computes only the missing ones)
"""
import datetime
import hashlib
import json
import multiprocessing as mp
import os
import sys
import time
from pathlib import Path

import numpy as np

import p1m_a1_core as a1
import p1m_core as pm

HERE = Path(__file__).resolve().parent
SRC = HERE / "results/p1_dev_checks_results.json"
OUT = HERE / "results/p1_dev_ranges_results.json"
PART = HERE / "results/p1_dev_ranges_partial"
SPECS = ("baseline", "limit_excluded", "first_differenced")
a1.VARIANTS["TD"] = (-1, 1, -1)
WORKERS = 2


def _theta(spec):
    R = json.loads(SRC.read_text())["specs"][spec]
    t = R["theta"]
    th = {"a": np.array(t["a"]), "kappa": float(t["kappa"]), "r": np.array(t["r"]), "w": np.array(t["w"]),
          "delay": int(t.get("delay", pm.DELAY))}
    return th, R["records"]


def configs():
    out = []
    for spec in SPECS:
        th, rec = _theta(spec)
        hb, floored = pm.hbar_of(th)
        tv = "TD" if spec == "first_differenced" else "T"
        out += [{"key": f"{spec}__P_panel", "spec": spec, "kind": "constrained", "variant": "P", "n_rec": rec["pooled_stock_days"]},
                {"key": f"{spec}__P_stock", "spec": spec, "kind": "constrained", "variant": "P", "n_rec": rec["median_stock_days"]},
                {"key": f"{spec}__T_panel", "spec": spec, "kind": "constrained", "variant": tv, "n_rec": rec["pooled_stock_days"]},
                {"key": f"{spec}__free_panel", "spec": spec, "kind": "free", "variant": None, "n_rec": rec["pooled_stock_days"]}]
        for c in out[-4:]:
            c["hbar"], c["hbar_floored"] = float(hb), bool(floored)
    return out


def _one(c):
    a1.VARIANTS["TD"] = (-1, 1, -1)
    th, _ = _theta(c["spec"])
    t0 = time.time()
    if c["kind"] == "constrained":
        res = a1.constrained_ranges(th, c["n_rec"], c["hbar"], c["variant"], 0.0)
    else:
        res = pm.ranges(th, c["n_rec"], c["hbar"])
        res["empty"] = False
    res.update({k: c[k] for k in ("spec", "kind", "variant", "hbar_floored")})
    res["estimate_H"] = pm.effects(th)["H"].tolist()
    res["estimate_U"] = float(pm.effects(th)["U"])
    res["seconds"] = time.time() - t0
    res["finished_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    tmp = PART / (c["key"] + ".json.tmp")
    tmp.write_text(json.dumps(res, indent=1, default=float))
    os.replace(tmp, PART / (c["key"] + ".json"))
    return c["key"], res


def main():
    if OUT.exists():
        sys.exit(f"{OUT.name} exists; not recomputed.")
    PART.mkdir(exist_ok=True)
    cfgs = configs()
    done = {p.stem: json.loads(p.read_text()) for p in PART.glob("*.json")}
    todo = [c for c in cfgs if c["key"] not in done]
    print(f"{len(done)} finished, {len(todo)} to compute", flush=True)
    with mp.get_context("fork").Pool(WORKERS) as pool:
        for key, res in pool.imap_unordered(_one, todo):
            done[key] = res
            if res.get("empty"):
                s = "empty"
            else:
                s = f"H_F [{res['H_Foreign']['min']:.4g}, {res['H_Foreign']['max']:.4g}]  U [{res['U']['min']:.4g}, {res['U']['max']:.4g}]"
            print(f"{key:34s} {s}  {res['seconds']:.0f}s", flush=True)
    out = {"what": "P1M Q2/Q3 ranges under the p1_dev_checks specifications (development data 2013-2016; not registered)",
           "source": SRC.name, "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
           "a1_core_sha256": hashlib.sha256((HERE / "p1m_a1_core.py").read_bytes()).hexdigest(),
           "core_sha256": hashlib.sha256((HERE / "p1m_core.py").read_bytes()).hexdigest(),
           "runner_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
           "J0": pm.J0, "computed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
           "configs": {c["key"]: done[c["key"]] for c in cfgs}}
    OUT.write_text(json.dumps(out, indent=1, default=float))
    print("wrote", OUT.name)


if __name__ == "__main__":
    main()
