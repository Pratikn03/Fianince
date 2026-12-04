#!/usr/bin/env python3
"""Post hoc robustness analysis on the noise archive of the registered test. NOT registered. Run 3.

Runs 1 and 2 (posthoc_noise_robustness.py) used the January to March 2025 archive tracked in this repository, because
the 21 days of the registered test P1_injection were not on the local disk. Those 21 days were then found in the
authors' own archive of the registered run: the cache folder `data_injection` that injection_test.py wrote on
31 October 2026 (21 files `BTCUSDT-1m-<day>.npy`, the within-day log close-to-close changes, 1,439 per day). They are
now in `data_injection/` next to this file, with their SHA-256 in `data_injection/SHA256SUMS`. Nothing was downloaded
from the exchange again. The files are checked against the registered result before anything is drawn: the number of
changes must equal the registered 30,219 and the lag-one autocorrelations of the windows must equal the registered
values to 1e-12.

Design, fixed before this run and identical to run 2 except for the archive:
  arms      windows (independent draws of non-overlapping within-day windows), block12 and block60 (moving blocks
            of 12 and 60 consecutive windows); the simulated arms of runs 1 and 2 do not use the archive and are not
            repeated;
  centring  each pool's window-mean vector is subtracted, as in run 2 (the reason is in the docstring of
            posthoc_noise_robustness.py; the same deterministic diagnosis is recomputed here for this archive and
            saved);
  the rest  economies, noise levels, estimators, failure rule, grid, N* rule, 200 replications, 2,000 resamples for
            the intervals: as in runs 1 and 2, read from the registered specification.
One run with seed 20261206, saved to results/I1_posthoc_noise_registered_days.json and reported in full.

Smoke test (other seed, small): python3 posthoc_noise_registered_days.py --smoke OUT.json
Reproduction check:             python3 posthoc_noise_registered_days.py --reproduce OUT.json
Description of the archive (no random numbers; written after run 3 was read, to explain the lower kurtosis of the
moving-block draws):            python3 posthoc_noise_registered_days.py --describe
                                -> results/I1_posthoc_noise_registered_days_archive.json
"""
import os, sys, json, time, hashlib
from concurrent.futures import ProcessPoolExecutor
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import posthoc_noise_robustness as P                               # pools, scan and intervals of runs 1 and 2
from injection_core import slope, economy, impulse, prony_weights

DATA = os.path.join(HERE, "data_injection")
DAYS = [f"{y}-{m:02d}-06" for y in (2025, 2026) for m in range(1, 13) if (y, m) <= (2026, 9)]
SEED = 20261206
ARMS = ("windows", "block12", "block60")
REGISTERED = os.path.join(HERE, "results", "I1_injection_test.json")


def load_registered_days():
    sums = dict(reversed(line.split()) for line in open(os.path.join(DATA, "SHA256SUMS")).read().splitlines())
    days, shas = [], {}
    for d in DAYS:
        name = f"BTCUSDT-1m-{d}.npy"
        raw = open(os.path.join(DATA, name), "rb").read()
        sha = hashlib.sha256(raw).hexdigest()
        assert sums[name] == sha, f"{name} does not match SHA256SUMS"
        shas[name] = sha
        days.append(np.load(os.path.join(DATA, name), allow_pickle=False))
    return days, shas


def check_against_registered(raw_days):
    """The archive must be the one the registered test used: same days, same count, same window autocorrelations."""
    reg = json.load(open(REGISTERED))["metrics"]
    pooled = np.concatenate(raw_days)
    mu, sd = pooled.mean(), pooled.std()
    gaps = {}
    for T in (5, 6, 7):
        wins = []
        for x in raw_days:
            z = (x - mu) / sd
            n = len(z) // T
            wins.append(z[:n * T].reshape(n, T))
        C = np.corrcoef(np.vstack(wins).T)
        gaps[str(T)] = abs(float(np.mean(np.diag(C, 1))) - reg["window_lag1_autocorr"][str(T)])
    ok = reg["days"] == DAYS and reg["n_changes"] == int(len(pooled)) and max(gaps.values()) < 1e-12
    return dict(days_equal=reg["days"] == DAYS, n_changes=int(len(pooled)), registered_n_changes=reg["n_changes"],
                lag1_autocorr_gap=gaps, kurtosis=float(((pooled - mu) ** 4).mean() / sd ** 4), passed=bool(ok))


def diagnose(days):
    """No random numbers. For the uncentred pools of this archive: does the estimator fail when the averaged noise
    is replaced by the pool's window-mean vector (the limit of the resampled average as N grows)?"""
    E, sig = P.SPEC["economy"], P.SPEC["noise_levels"]["sigma"]
    out = {}
    for name in ARMS:
        for K, T in ((2, 5), (3, 7)):
            pool = P.BlockPool(days, T, P.BLOCK[name], T if name == "windows" else 1)
            fails = []
            for de in E[f"K{K}"]["d_eta"]:
                r, w = economy(K, de, E[f"K{K}"]["rc"], E["W"])
                hb = (impulse(E["a"], E["kappa"], w, r, T) + sig * pool.window_mean)[None, :].copy()
                hb[:, 0] = E["kappa"]
                est = prony_weights(hb, E["a"], E["kappa"], K)
                fails.append(bool((not np.isfinite(est).all()) or np.abs(est - w).max() > 0.25 * w.min()))
            out[f"{name}_K{K}"] = {"window_mean": pool.window_mean.tolist(), "d_eta": E[f"K{K}"]["d_eta"],
                                   "fails_at_limit": fails}
    return out


def describe():
    """No random numbers. A moving block of L minutes inside a day covers a minute near either end of the day in
    fewer block positions than a minute in the middle. This returns the archive's excess kurtosis with every minute
    weighted equally and with the coverage weights of the two block lengths, and where the largest changes sit."""
    raw_days, _ = load_registered_days()
    days, pool_kurt, n_changes = P.standardize(raw_days)
    out = {"analysis": "I1_posthoc_noise_registered_days_archive", "status": "descriptive; no random numbers",
           "days": len(days), "n_changes": n_changes, "excess_kurtosis_equal_weights": pool_kurt,
           "excess_kurtosis_coverage_weights": {}}
    for name in ("block12", "block60"):
        L = P.BLOCK[name] * 5                                       # block length in minutes for windows of five
        s4 = s2 = W = 0.0
        for x in days:
            n = len(x)
            u = np.arange(n)
            cov = np.minimum.reduce([u + 1, np.full(n, L), n - u, np.full(n, n - L + 1)]).astype(float)
            s4 += float((cov * x ** 4).sum()); s2 += float((cov * x ** 2).sum()); W += float(cov.sum())
        out["excess_kurtosis_coverage_weights"][name] = {"block_minutes": L, "value": (s4 / W) / (s2 / W) ** 2 - 3.0}
    big = sorted(((abs(float(v)), DAYS[i], int(u)) for i, x in enumerate(days) for u, v in enumerate(x)),
                 reverse=True)[:10]
    out["ten_largest_changes"] = [{"abs_sd": a, "day": d, "minute_of_day": u} for a, d, u in big]
    out["ten_largest_in_first_hour_of_one_day"] = max(
        sum(1 for a, d, u in big if d == day and u < 60) for day in DAYS)
    out["ten_largest_share_of_fourth_moment"] = float(sum(a ** 4 for a, _, _ in big)
                                                      / sum(float((x ** 4).sum()) for x in days))
    return out


def run_arm(job):
    name, smoke = job
    seed = SEED + (100 if smoke else 0)
    idx = ARMS.index(name)
    rng = np.random.default_rng(np.random.SeedSequence([seed, idx, 0]))
    rng_boot = np.random.default_rng(np.random.SeedSequence([seed, idx, 1]))
    rng_kurt = np.random.default_rng(np.random.SeedSequence([seed, idx, 2]))
    E, NL = P.SPEC["economy"], P.SPEC["noise_levels"]
    cfg = dict(a=E["a"], kappa=E["kappa"], W=E["W"], sigma=NL["sigma"], sigma_f=NL["sigma_f"],
               reps=40 if smoke else 200, eps_rel=0.25, tagged_taps=6, target_failure=0.25,
               n_grid=np.unique(np.round(2.0 ** (np.arange(60) / 2))).astype(float))
    raw_days, _ = load_registered_days()
    days, pool_kurt, n_changes = P.standardize(raw_days)
    B = P.BLOCK[name]
    pools = {T: P.BlockPool(days, T, B, T if name == "windows" else 1, centre=True) for T in (5, 6, 7)}
    out = dict(pool_excess_kurtosis=pool_kurt, n_changes=n_changes, block_windows=B, centred=True,
               block_starts={T: pools[T].M for T in (5, 6, 7)},
               window_mean={T: pools[T].window_mean.tolist() for T in (5, 6, 7)})
    t0 = time.time()
    g2 = E["K2"]["d_eta"][:3] if smoke else E["K2"]["d_eta"]
    g3 = E["K3"]["d_eta"][:3] if smoke else E["K3"]["d_eta"]
    grid = cfg["n_grid"]
    cfg["rc"] = E["K2"]["rc"]
    p2, t2 = [], []
    for de in g2:
        p2.append(P.scan("price", 2, de, pools[5], pools[6], cfg, rng))
        t2.append(P.scan("tagged", 2, de, pools[6], pools[6], cfg, rng))
    cfg["rc"] = E["K3"]["rc"]
    p3 = [P.scan("price", 3, de, pools[7], pools[6], cfg, rng) for de in g3]

    def pack(tag, d_etas, scans, with_slope=True):
        ns = [None if h is None else float(grid[h]) for h, _ in scans]
        out[f"{tag}_d_eta"] = list(d_etas)
        out[f"{tag}_N_star"] = ns
        out[f"{tag}_failure_paths"] = [fr for _, fr in scans]
        if with_slope:
            out[f"{tag}_slope"] = slope(d_etas, ns)
            if all(n is not None for n in ns):
                ci, cens = P.boot_slopes(d_etas, [fr for _, fr in scans], cfg, rng_boot)
                out[f"{tag}_slope_ci95"] = ci
                out[f"{tag}_boot_censored"] = cens
        return ns

    pack("K2_price", g2, p2)
    tg = pack("K2_tagged", g2, t2, with_slope=False)
    out["K2_tagged_max_over_min"] = (max(tg) / min(tg)) if all(n is not None for n in tg) else None
    pack("K3_price", g3, p3)
    out["draw_excess_kurtosis"] = {str(N): pools[5].draw_excess_kurtosis(N, rng_kurt) for N in P.KURT_N}
    out["seconds"] = round(time.time() - t0, 1)
    print(name, "done in", out["seconds"], "s", flush=True)
    return name, out


def main():
    if "--describe" in sys.argv[1:]:
        d = describe()
        json.dump(d, open(os.path.join(HERE, "results", "I1_posthoc_noise_registered_days_archive.json"), "w"), indent=1)
        print(json.dumps(d, indent=1))
        return
    smoke = "--smoke" in sys.argv[1:]
    reproduce = "--reproduce" in sys.argv[1:]
    dest = os.path.join(HERE, "results", "I1_posthoc_noise_registered_days.json")
    if smoke:
        dest = sys.argv[sys.argv.index("--smoke") + 1]
    if reproduce:
        dest = sys.argv[sys.argv.index("--reproduce") + 1]
    if not smoke and not reproduce and os.path.exists(dest):
        sys.exit("results file exists; this analysis is run once with its fixed seed")
    raw_days, shas = load_registered_days()
    check = check_against_registered(raw_days)
    if not check["passed"]:
        sys.exit("the files in data_injection/ are not the archive of the registered test: " + json.dumps(check))
    days, pool_kurt, n_changes = P.standardize(raw_days)
    with ProcessPoolExecutor(max_workers=len(ARMS)) as ex:
        arms = dict(ex.map(run_arm, [(a, smoke) for a in ARMS]))
    res = {
        "analysis": "I1_posthoc_noise_registered_days",
        "status": "post hoc; not registered; written and run after the registered test P1_injection was reported",
        "run": 3,
        "centred": True,
        "smoke": smoke,
        "seed": SEED + (100 if smoke else 0),
        "numpy": np.__version__,
        "registered_spec_sha256": hashlib.sha256(open(os.path.join(HERE, "prereg", "P1_injection.json")).read().encode()).hexdigest(),
        "noise_pool": {"source": "the 21 days of the registered test (Binance spot BTCUSDT one-minute klines on the "
                                 "6th of each month, January 2025 to September 2026), from the cache the registered "
                                 "run wrote on 31 October 2026",
                       "files_sha256": shas, "days": len(raw_days), "n_changes": n_changes,
                       "excess_kurtosis": pool_kurt, "check_against_registered_result": check},
        "design": {"reps": 40 if smoke else 200, "grid": "2^(j/2), j = 0..59, rounded", "n_boot": P.N_BOOT,
                   "extra_grid_points": P.EXTRA, "block_windows": {a: P.BLOCK[a] for a in ARMS},
                   "kurtosis_N": list(P.KURT_N)},
        "arms": arms,
        "diagnosis_uncentred_limit": diagnose(days),
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }
    json.dump(res, open(dest, "w"), indent=1)
    for a in ARMS:
        r = arms[a]
        print(a, "K2", r.get("K2_price_slope"), r.get("K2_price_slope_ci95"), "K3", r.get("K3_price_slope"),
              r.get("K3_price_slope_ci95"), "tagged", r.get("K2_tagged_N_star"), "kurt", r.get("draw_excess_kurtosis"))


if __name__ == "__main__":
    main()
