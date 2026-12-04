"""Runs the analysis code of P1_Stationarity_Colab.ipynb end to end on the simulated TWSE responses of
test_p1m_notebook.py (real 2013-2016 calendar dates, both T86 schema eras). Checks: the run completes, the results
file is written, a rerun loads it without recomputing, every block is present and finite, a date after 2016 is
refused, and the notebook cell compiles. Simulated data only; no download.

test_p1m_notebook.py imports make_p1m_notebook.py, which pins the hash the executor had at the P1M run of 21 November
2026 and refuses to import under the executor's later recorded version. Only fake() of that test file is used here,
so a stub stands in for that module."""
import datetime
import gzip
import hashlib
import json
import os
import shutil
import sys
import tempfile
import time
import types
import zipfile

import numpy as np

import make_stationarity_notebook as mk
import p1_dev_checks as dc
import p1_stationarity_checks as sc
import p1m_core as pm
import p1t_executor as ex

sys.modules.setdefault("make_p1m_notebook", types.ModuleType("make_p1m_notebook"))
from test_p1m_notebook import fake  # noqa: E402


def run(cal, store, root):
    g = {"np": np, "json": json, "os": os, "zipfile": zipfile, "gzip": gzip, "time": time, "hashlib": hashlib,
         "shutil": shutil, "ex": ex, "pm": pm, "dc": dc, "sc": sc, "days": list(cal), "ev": set(), "ROOT": root,
         "SHAS": mk.SHA, "now": lambda: datetime.datetime.now(datetime.timezone.utc).isoformat(),
         "load": lambda sub, d: store[(sub, d)]}
    cwd = os.getcwd(); work = tempfile.mkdtemp(); os.chdir(work)
    try:
        exec(mk.ANALYSIS, g)
    finally:
        os.chdir(cwd)
    return g


if __name__ == "__main__":
    t0 = time.time()
    cal, store = fake()
    out = {"n_days": len(cal)}
    with tempfile.TemporaryDirectory() as root:
        g = run(cal, store, root)
        R = g["out"]
        out["check_saved"] = os.path.exists(os.path.join(root, "p1_stationarity_results.json")) and \
            os.path.exists(os.path.join(root, "p1_stationarity_results.zip"))
        stamp = R["computed_utc"]
        out["check_rerun_loads"] = run(cal, store, root)["out"]["computed_utc"] == stamp
        out["check_period"] = R["period"][0] >= "20130102" and R["period"][1] <= "20161230"
        out["check_blocks"] = all(k in R for k in ("per_stock", "rules_level", "rules_first_differenced",
                                                    "rules_innovations", "encompassing", "local_projections", "T11_3"))
        out["stocks_tested"] = R["per_stock"]["stocks"]
        out["check_stocks_tested"] = R["per_stock"]["stocks"] > 0
        vals = [R["rules_level"][c]["w"]["est"] for c in pm.CLASSES] + \
               [R["rules_innovations"][c]["w"]["est"] for c in pm.CLASSES] + \
               [R["encompassing"][c]["response_to_level"]["est"] for c in pm.CLASSES] + \
               [R["local_projections"][c][str(h)]["est"] for c in pm.CLASSES for h in sc.LAGS_LP]
        out["check_finite"] = bool(np.all(np.isfinite(vals)))
        out["check_rules_are_booleans"] = isinstance(R["per_stock"]["T11_2_passed"], bool) and \
            isinstance(R["T11_3"]["passed"], bool)
    with tempfile.TemporaryDirectory() as root:
        try:
            run(list(cal) + ["20170103"], store, root)
            out["check_refuses_2017"] = False
        except AssertionError:
            out["check_refuses_2017"] = True
    with tempfile.TemporaryDirectory() as tmp:
        nb = json.load(open(mk.build(os.path.join(tmp, "nb.ipynb"))))
        compile("".join(nb["cells"][1]["source"]), "cell", "exec")
        out["check_notebook_compiles"] = True
        out["check_request_guard_in_notebook"] = '"request after 2016"' in "".join(nb["cells"][1]["source"])
    out["seconds"] = time.time() - t0
    out["all_pass"] = all(v for k, v in out.items() if k.startswith("check_"))
    print(json.dumps(out, indent=1, default=float))
    json.dump(out, open("test_p1_stationarity_notebook_results.json", "w"), indent=1, default=float)
    sys.exit(0 if out["all_pass"] else 1)
