"""Rebuilt 200-seed benchmark. Protocol: SPEC.md. Run: python -I run.py   (writes results.json, tables.md)"""
import hashlib, json, os, sys, time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import numpy as np
from scipy import stats
import core as C

CAL = json.loads((HERE / "calibration.json").read_text())
W1 = {4: CAL["t4"]["w1"], 5: CAL["t5"]["w1"]}
LEARN = ("gradient", "mwu", "eps")
OLD = HERE.parents[1] / "v38_empirical_staging/scripts/posthoc_robustness"

def cp(k, n):
    lo = 0.0 if k == 0 else float(stats.beta.ppf(.025, k, n - k + 1))
    hi = 1.0 if k == n else float(stats.beta.ppf(.975, k + 1, n - k))
    return [lo, hi]

def boot(v, seed=12345, B=10_000):
    v = np.asarray(v); g = np.random.default_rng(seed)
    m = np.median(v[g.integers(0, len(v), (B, len(v)))], axis=1)
    return [float(z) for z in np.percentile(m, [2.5, 97.5])]

med = lambda v: float(np.median(v))

def compare(a, b):
    """Population A versus population B (same shocks, same rule)."""
    n = len(a["var"]); w = b["w_eval"]; dv = b["var"] - a["var"]
    o = {"n": n, "wakes": {str(h): int((w > h).sum()) for h in (.01, .05, .10)}}
    o["wake_cp95"] = cp(o["wakes"]["0.05"], n)
    o.update(med_w=med(w), pre_max_w=float(b["w_pre_max"].max()), abs_dvar=med(abs(dv)), abs_dvar_ci=boot(abs(dv)),
             signed_dvar=med(dv), n_dvar_positive=int((dv > 0).sum()), abs_diqr=med(abs(b["iqr"] - a["iqr"])),
             deadband_share=float(b["deadband"].mean()), per_seed_w=[round(float(z), 6) for z in w],
             per_seed_dvar=[round(float(z), 6) for z in dv])
    return o

def base(a, ref):
    return {"var_A": med(a["var"]), "iqr_A": med(a["iqr"]), "sd_dx_A": med(a["sd_dx"]),
            "fast_drop": float(1 - a["fast_abs"].mean() / ref["fast_abs"].mean()),
            "slow_unit_profit_A": {"median": med(a["g_unit"]), "max": float(a["g_unit"].max()),
                                    "n_positive": int((a["g_unit"] > 0).sum())}}

def endogenous(seeds, nu, w1):
    """Per-seed fast-desk scale alpha* on a 201-point grid: SPEC section 7."""
    e, u0 = C.shocks(seeds, nu); al = np.linspace(0, 1, 201)[None, :]; n = len(seeds)
    x = np.zeros((n, 201)); m1 = np.zeros((n, 201)); prev = None
    M, V, G, N = (np.zeros((n, 201)) for _ in range(4)); c = 0
    for t in range(C.T_EVAL):
        raw = -w1 * m1; a = al if t >= C.T_INT else 1.0
        xn = C.A * x + C.impact(u0[:, [t]] + a * raw) + e[:, [t]]
        if prev is not None and t > C.T_INT:
            M += prev * (xn - x); c += 1
        if t >= C.T_INT:
            V += raw ** 2; G += abs(raw)
            y = u0[:, [t]] + al * raw; N += np.where(y == 0, abs(raw), np.sign(y) * raw)
            prev = raw
        m1 = C.R1 * m1 + (1 - C.R1) * xn; x = xn
    k = C.T_EVAL - C.T_INT; M, V, G, N = M / c, V / k, G / k, N / k
    out = {}
    for name in ("none", "smooth_1.50", "smooth_2.75", "smooth_8.00", "net_0.50", "gross_0.25", "gross_0.50", "gross_0.75"):
        kind, par = C.RULES[name]
        net = M - {"none": 0 * M, "smooth": par * al * V, "gross": par * G, "net": par * N}[kind]
        ok = net >= 0
        out[name] = np.where(ok.any(axis=1), al[0][200 - np.argmax(ok[:, ::-1], axis=1)], 0.0)
    return out

def endo_table(seeds, nu):
    al = endogenous(seeds, nu, W1[nu]); d = C.shocks(seeds, nu); out = {}; ref = None
    for r, a in al.items():
        A = C.simulate(seeds, W1[nu], r, alpha=a, data=d); ref = ref or A
        out[r] = {"alpha_median": med(a), **base(A, ref)}
        for l in LEARN:
            out[r][l] = compare(A, C.simulate(seeds, W1[nu], r, l, alpha=a, data=d))
    return out

def sweep(seeds, nu):
    out = {}
    for p in (0., .25, .5, .75, 1.):
        d = C.shocks(seeds, nu, p); o = {}
        for nm, c in (("spread", False), ("conditioning", True)):
            A = C.simulate(seeds, W1[nu], "net_0.50", data=d, conditioning=c)
            o[nm] = compare(A, C.simulate(seeds, W1[nu], "net_0.50", "gradient", data=d, conditioning=c))
        out[f"{p:.2f}"] = o
    return out

def copycat(mu, lam, cells, noisy, var_cap=None, flow_cap=None, T=2000, burn=1000, n=200):
    out = {}
    for rule, par, N in cells:
        v = np.empty(n); f = np.empty(n)
        for i in range(n):
            g = np.random.default_rng(50_000 + i); z = g.random(T) < .5; eta = g.normal(size=T)
            lr = .40 / (par + .5 * N * lam) if rule == "smooth" else .25
            w = 0.0; ws = np.empty(T)
            for t in range(T):
                ws[t] = w
                if z[t]:                                    # the long-only copycat trades only when z=+1
                    r = mu - .5 * lam * N * w - (lam * eta[t] if noisy else 0.0)
                    w = max(0.0, w + lr * (r - (par * w if rule == "smooth" else par)))
            x = lam * (N * ws * z + eta)
            v[i] = x[burn:].var(); f[i] = N * ws[burn:].mean()
        wn = mu / (par + .5 * N * lam) if rule == "smooth" else max(0., mu - par) / (.5 * N * lam)
        b = int((v > var_cap).sum()) if var_cap else int((f > flow_cap).sum())
        out[f"{rule}_{par}_N{N}"] = {"theory_var": lam ** 2 * (1 + (N * wn) ** 2 / 4), "theory_flow": N * wn,
            "median_var": med(v), "median_var_ci": boot(v), "median_flow": med(f), "breaches": b, "breach_cp95": cp(b, n)}
    return out

def _cc(a):
    return copycat(*a[:4], **a[4])

# ---- companion economy: the 20 Dec 2026 code, imported unchanged
E2_RULES = {"none": ("none", {}), "smooth_1.50": ("smooth_quad", {"tau_q": 1.5}), "smooth_2.75": ("smooth_quad", {"tau_q": 2.75}),
            "smooth_8.00": ("smooth_quad", {"tau_q": 8.0}), "gross_0.10": ("gross_l1", {"tau_1": .10}),
            "gross_0.25": ("gross_l1", {"tau_1": .25}), "gross_0.50": ("gross_l1", {"tau_1": .50}),
            "gross_0.75": ("gross_l1", {"tau_1": .75}), "net_0.50": ("net_l1", {"tau_1": .50})}
def _e2(a):
    rule, learner, s = a
    os.environ["POSTHOC_OUT"] = "/private/tmp/claude-501/s/361076966714/scratchpad/bench_rebuild/unused"
    sys.path.insert(0, str(OLD)); sys.dont_write_bytecode = True
    import posthoc_benchmark as P
    reg, kw = E2_RULES[rule]
    if learner == "A":
        r = P.simulate_market(reg, "P_A", s, **kw)
    else:
        lk = {"gradient": {}, "mwu": {"learner": "mw"}, "eps": {"learner": "eps_greedy", "lparams": {"eps": .05}}}[learner]
        r = P.simulate_market(reg, "P_B", s, **kw, **lk)
    return r["post_var_x"], r["post_w2"], r["max_pre_w2"], r["post_w1"]

def companion(ex, n=200):
    keys = [(r, l, s) for r in E2_RULES for l in ("A",) + LEARN for s in range(n)]
    v = dict(zip(keys, ex.map(_e2, keys, chunksize=50))); out = {}
    for r in E2_RULES:
        A = np.array([v[r, "A", s] for s in range(n)]); out[r] = {"var_A": med(A[:, 0]), "mean_fast_exposure": float(A[:, 3].mean())}
        for l in LEARN:
            B = np.array([v[r, l, s] for s in range(n)]); k = int((B[:, 1] > .05).sum()); d = B[:, 0] - A[:, 0]
            out[r][l] = {"wakes": k, "wake_cp95": cp(k, n), "med_w": med(B[:, 1]), "pre_max_w": float(B[:, 2].max()),
                         "abs_dvar": med(abs(d)), "signed_dvar": med(d)}
    return out

def main(n=200, out=HERE / "results.json", quiet=False):
    t0 = time.time(); seeds = list(range(n)) if n == 200 else [900_001, 900_002]; R = {}
    d = C.shocks(seeds); ref = C.simulate(seeds, W1[4], data=d); main_ = {}
    for r in C.RULES:
        A = C.simulate(seeds, W1[4], r, data=d); main_[r] = base(A, ref)
        for l in LEARN:
            main_[r][l] = compare(A, C.simulate(seeds, W1[4], r, l, data=d))
        k0, k = main_["none"]["eps"]["wakes"]["0.05"], main_[r]["eps"]["wakes"]["0.05"]
        main_[r]["eps"]["fisher_p_vs_none"] = float(stats.fisher_exact([[k, len(seeds) - k], [k0, len(seeds) - k0]])[1])
    R["main_t4"] = main_
    R["p_atom_sweep_t4"] = sweep(seeds, 4)
    R["p_atom_sweep_t5"] = sweep(seeds, 5)
    R["endogenous_t5"] = endo_table(seeds, 5)
    R["endogenous_t4_50seeds"] = endo_table(seeds[:50], 4)
    Ns = (1, 2, 5, 10, 20, 50)
    cells = [("smooth", c, N) for c in (1.5, 10.0) for N in Ns] + [("kink", 1.0, N) for N in Ns]
    cells2 = [("smooth", 1.5, 9), ("smooth", 2.0, 9), ("smooth", 2.0, 15), ("smooth", 10.0, 25), ("smooth", 10.0, 50), ("kink", .1, 9)]
    with ProcessPoolExecutor() as ex:
        jobs = [(1., 1., cells, z, {"var_cap": 1.5}) for z in (False, True)] + [(.1, .5, cells2, z, {"flow_cap": .2}) for z in (False, True)]
        if n != 200:
            for j in jobs: j[4].update(n=2)
        R["copycat"] = dict(zip(("variance_cap_expected_return", "variance_cap_realised_return",
                                 "flow_cap_expected_return", "flow_cap_realised_return"), ex.map(_cc, jobs)))
        R["companion_economy_20dec"] = companion(ex, 200 if n == 200 else 2)
    files = ("SPEC.md", "core.py", "run.py", "calibration.json")
    R["inputs_sha256"] = {f: hashlib.sha256((HERE / f).read_bytes()).hexdigest() for f in files if (HERE / f).exists()}
    R["seeds"] = f"{seeds[0]}..{seeds[-1]}"; R["w1"] = {"t4": W1[4], "t5": W1[5]}
    R["sha256"] = hashlib.sha256(json.dumps(R, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    Path(out).write_text(json.dumps(R, indent=1, sort_keys=True) + "\n")
    print("done", round(time.time() - t0, 1), "s; sha256", R["sha256"])

if __name__ == "__main__":
    if "--smoke" in sys.argv:
        main(2, "/private/tmp/claude-501/s/361076966714/scratchpad/bench_rebuild/smoke.json")
    else:
        main()
