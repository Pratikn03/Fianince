"""POST-HOC (Amendment 2; no weight in any verdict). Usage: posthoc.py EXTRACTDIR OUTJSON
Is the steep slope a small-M effect? Same slope at larger M_rest, observed, sign placebo and permutation placebo; and the
difference observed minus sign placebo with a paired participant bootstrap."""
import sys, os, json; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
ex, outp = sys.argv[1:3]; out = json.load(open(outp))
import numpy as np, importlib
for src in ("ercot", "isone"):
    tmp = outp + ".tmp"; json.dump(out, open(tmp, "w")); sys.argv = ["analyze.py", src, ex, tmp, "none"]
    code = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "analyze.py")).read().split("rng = np.random.default_rng(SEED); names")[0]
    N = {"__file__": __file__}; exec(code, N); os.remove(tmp); b = N["b"]; core = importlib.import_module("core"); rng = np.random.default_rng(7); n = int(b["i"].max()) + 1; res = {}
    d1 = dict(b); d1["q"] = b["q"] * rng.choice([-1, 1], len(b["q"])); A = {k: core.atoms(x["i"], x["t"], x["q"]) for k, x in (("observed", b), ("d1", d1))}
    for lo in (3, 6, 11):
        C = {}
        for k, a in A.items():
            m = (a["n"] - 1 >= lo - 1) & (a["npos"] > 0) if lo == 3 else (a["n"] - 1 >= lo) & (a["npos"] > 0); ci, (cm,), sy, cn = core.cells(a["i"][m], [a["n"][m] - 1], a["nzero"][m] / a["npos"][m]); C[k] = (ci, np.log(cm), sy, cn)
        def f(w):
            o = []
            for fe in (False, True):
                v = [core.ppml(c[2] / c[3], c[1], c[0], w[c[0]] * c[3], fe)[0] for c in C.values()]; o += v + [v[0] - v[1]]
            return np.array(o)
        r = core.boot(f, n, 999, 20261221); r["order"] = ["a1 observed", "a1 d1", "a1 difference", "a2 observed", "a2 d1", "a2 difference"]; r["participants"] = int(len(np.unique(C["observed"][0]))); r["mean_atom"] = {k: float(c[2].sum() / c[3].sum()) for k, c in C.items()}; res[f"M_rest>={2 if lo == 3 else lo}"] = r
        print(src, lo, r["participants"], [f"{e:.2f}[{l:.2f},{h:.2f}]" for e, l, h in zip(r["est"], r["lo"], r["hi"])], r["mean_atom"], r["failed"], flush=True)
    out[src]["posthoc_large_M"] = res
json.dump(out, open(outp, "w"), indent=1)
