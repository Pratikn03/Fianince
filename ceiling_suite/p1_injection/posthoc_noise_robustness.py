#!/usr/bin/env python3
"""Post hoc robustness analysis for the Paper 1 noise-injection test. NOT registered.

The registered test P1_injection (prereg/P1_injection.json, results/I1_injection_test.json) was opened once and is
reported as it came out. Its specification resamples averages of N noise windows exactly only up to N = 4,096 and
draws them as covariance-matched Gaussian vectors above that, so its large-N points do not carry the heavy tails of
the noise. This script was written after that test was reported. It changes nothing in the registered files and
asks what happens without the Gaussian draw:

  windows   independent draws of non-overlapping within-day windows (the registered resampling scheme), exact at
            every N;
  block12   moving block bootstrap: blocks of 12 consecutive windows (60 to 84 minutes), any starting minute;
  block60   moving block bootstrap: blocks of 60 consecutive windows (5 to 7 hours);
  garch_t3, garch_t4, garch_t5
            a simulated GARCH(1,1) path with Student-t innovations (3, 4, 5 degrees of freedom) takes the place of
            the price archive and is resampled in blocks of 60 windows;
  gaussian  i.i.d. Gaussian control.

A draw of N windows is N // B blocks of B consecutive windows plus, when B does not divide N, the first N % B
windows of one more block. The sum over the full blocks is drawn through multinomial counts over all block starts,
which is the same distribution as drawing the blocks one by one, so the average is exact at every N.

Noise pool: Binance spot BTCUSDT one-minute klines, every day of January to March 2025 (90 days), from the three
monthly files tracked in this repository. The 21 days of the registered test are not on the local disk; three of
them (the 6th of January, February and March 2025) lie inside this pool. Economies, noise levels, estimators, failure
rule, grid and N* rule are those of the registered specification, read from it.

Intervals: at every grid point the 200 failure indicators are resampled (a binomial draw at the observed failure
rate), N* is found again and the slope refitted, 2,000 times; the interval is the 2.5 to 97.5 percentile range. It
reflects replication noise only; N* is still read off a grid with steps of sqrt(2).

Two runs, each made once with its own fixed seed, both reported in full:

  run 1   python3 posthoc_noise_robustness.py             results/I1_posthoc_noise_robustness.json
          The design above, as first written.
  run 2   python3 posthoc_noise_robustness.py --centred   results/I1_posthoc_noise_robustness_centred.json
          Added after run 1 was read. In run 1 the windows arm found no N* at the finest spacings (K = 2 at 0.125,
          K = 3 at 0.32 and 0.25). The cause is the finite archive, not the tails: the average of N resampled
          windows converges to the archive's window-mean vector, which is not zero position by position (about
          0.01 standard deviations for non-overlapping windows), and the estimator fails on that vector alone at
          exactly those spacings (diagnose() below; no random numbers). Moving blocks put every minute in every
          window position, so their mean vector is nearly constant and harmless. Run 2 subtracts each pool's
          window-mean vector, so that resampled noise has mean zero in every position, and changes nothing else.

Smoke test (other seed, small): python3 posthoc_noise_robustness.py --smoke OUT.json [--centred]
Reproduction check (same seed, written to OUT.json and compared with the saved file by the caller):
                                python3 posthoc_noise_robustness.py --reproduce OUT.json [--centred]
"""
import os, sys, json, time, zipfile, hashlib
from concurrent.futures import ProcessPoolExecutor
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from injection_core import failure_rate, slope                      # registered estimators and failure rule

ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
KLINES = os.path.join(ROOT, "research_extension", "data", "raw", "binance", "spot", "klines")
MONTHS = ("2025-01", "2025-02", "2025-03")
SPEC = json.load(open(os.path.join(HERE, "prereg", "P1_injection.json")))
SEED = 20261204                                                     # run 1
SEED_CENTRED = 20261205                                             # run 2
ARMS = ("gaussian", "windows", "block12", "block60", "garch_t3", "garch_t4", "garch_t5")
BLOCK = {"windows": 1, "block12": 12, "block60": 60, "garch_t3": 60, "garch_t4": 60, "garch_t5": 60}
GARCH = {"alpha": 0.05, "beta": 0.90, "days": 90, "per_day": 1440, "burn_in": 10000}
KURT_N = (10 ** 4, 10 ** 5, 10 ** 6)
EXTRA = 6                                                           # grid points scanned beyond N* for the bootstrap
N_BOOT = 2000


def load_days():
    """Within-day one-minute log close-to-close changes, one array per day, plus the files' SHA-256."""
    days, shas = [], {}
    for m in MONTHS:
        fp = os.path.join(KLINES, f"BTCUSDT-1m-{m}.zip")
        raw = open(fp, "rb").read()
        shas[os.path.basename(fp)] = hashlib.sha256(raw).hexdigest()
        with zipfile.ZipFile(fp) as z:
            rows = z.open(z.namelist()[0]).read().decode().strip().splitlines()
        ts, close = [], []
        for r in rows:
            c = r.split(",")
            if c[0].strip().isdigit():
                ts.append(int(c[0])); close.append(float(c[4]))
        ts, close = np.array(ts), np.array(close)
        unit = 10 ** (len(str(ts[0])) - 10)                         # open time in milli- or microseconds
        day = ts // (86400 * unit)
        for d in np.unique(day):
            days.append(np.diff(np.log(close[day == d])))
    return days, shas


def garch_days(nu, seed_seq):
    """One GARCH(1,1) path with unit-variance Student-t innovations, cut into days."""
    rng = np.random.default_rng(seed_seq)
    al, be = GARCH["alpha"], GARCH["beta"]
    n = GARCH["days"] * GARCH["per_day"] + GARCH["burn_in"]
    z = rng.standard_t(nu, size=n) * np.sqrt((nu - 2.0) / nu)
    x = np.empty(n); s2 = 1.0
    for t in range(n):
        x[t] = np.sqrt(s2) * z[t]
        s2 = (1.0 - al - be) + al * x[t] ** 2 + be * s2
    x = x[GARCH["burn_in"]:]
    return [x[i * GARCH["per_day"]:(i + 1) * GARCH["per_day"]] for i in range(GARCH["days"])]


def standardize(days):
    pooled = np.concatenate(days)
    mu, sd = pooled.mean(), pooled.std()
    return [(x - mu) / sd for x in days], float(((pooled - mu) ** 4).mean() / sd ** 4 - 3.0), int(len(pooled))


class GaussPool:
    def __init__(self, T):
        self.T = T

    def mean_of(self, N, R_, rng):
        return rng.standard_normal((R_, self.T)) / np.sqrt(N)       # exact for i.i.d. standard normal windows

    def draw_excess_kurtosis(self, N, rng):
        x = rng.standard_normal(N * self.T)
        x = x - x.mean()
        return float((x ** 4).mean() / (x ** 2).mean() ** 2 - 3.0)


class BlockPool:
    """Blocks of B consecutive windows of length T inside a day. stride = T with B = 1 gives the registered
    non-overlapping windows; stride = 1 gives moving blocks."""

    def __init__(self, days, T, B, stride, chunk=40, centre=False):
        self.T, self.B, self.chunk = T, B, chunk
        L = B * T
        self.days = days
        self.starts = [np.arange(0, len(x) - L + 1, stride) for x in days]
        self.csp = []
        for x in days:
            pad = (-len(x)) % T
            c = np.concatenate([x, np.zeros(pad)]).reshape(-1, T).cumsum(axis=0).reshape(-1)
            self.csp.append(np.concatenate([np.zeros(T), c]))       # csp[i + T] = sum of x[u], u <= i, u = i mod T
        self.mu = np.zeros(T)
        self.window_mean = self.head_sums(B).mean(axis=0) / B       # limit of the average of N windows as N grows
        if centre:
            self.mu = self.window_mean.copy()                       # subtracted from every window, position by position
        self.S = self.head_sums(B)
        self.M = len(self.S)
        self.p = np.full(self.M, 1.0 / self.M)

    def head_sums(self, m):
        """For every block start, the sum of the block's first m windows (a T-vector)."""
        j = np.arange(self.T)
        out = []
        for st, csp in zip(self.starts, self.csp):
            if len(st):
                idx = st[:, None] + j[None, :]
                out.append(csp[idx + m * self.T] - csp[idx])
        return np.vstack(out) - m * self.mu

    def head_powers(self, m):
        """For every block start, the sums of y, y^2, y^3, y^4 over the block's first m windows, where y is the
        change minus the centring shift of its window position."""
        T = self.T
        out = []
        for st, x in zip(self.starts, self.days):
            if not len(st):
                continue
            res = np.empty((len(st), 4))
            u = np.arange(len(x))
            for rho in range(T):                                    # starts with s = rho mod T share one alignment
                sel = np.flatnonzero(st % T == rho)
                if not len(sel):
                    continue
                y = x - self.mu[(u - rho) % T]
                pw = np.vstack([np.concatenate([[0.0], np.cumsum(y ** p)]) for p in (1, 2, 3, 4)])
                res[sel] = (pw[:, st[sel] + m * T] - pw[:, st[sel]]).T
            out.append(res)
        return np.vstack(out)

    def counts(self, n_full, R_, rng):
        return rng.multinomial(n_full, self.p, size=R_)

    def mean_of(self, N, R_, rng):
        n_full, m = divmod(int(N), self.B)
        tot = np.zeros((R_, self.T))
        if n_full:
            for a in range(0, R_, self.chunk):
                b = min(R_, a + self.chunk)
                if n_full * 8 <= self.M:
                    tot[a:b] = self.S[rng.integers(0, self.M, size=(b - a, n_full))].sum(axis=1)
                else:
                    tot[a:b] = self.counts(n_full, b - a, rng) @ self.S
        if m:
            tot += self.head_sums(m)[rng.integers(0, self.M, size=R_)]
        return tot / N

    def draw_excess_kurtosis(self, N, rng):
        """Sample excess kurtosis of the N*T one-minute changes in one draw of N windows."""
        n_full, m = divmod(int(N), self.B)
        s = np.zeros(4)
        if n_full:
            s += self.counts(n_full, 1, rng)[0] @ self.head_powers(self.B)
        if m:
            s += self.head_powers(m)[rng.integers(0, self.M)]
        n = N * self.T
        m1, r2, r3, r4 = s / n
        c2 = r2 - m1 ** 2
        c4 = r4 - 4 * m1 * r3 + 6 * m1 ** 2 * r2 - 3 * m1 ** 4
        return float(c4 / c2 ** 2 - 3.0)


def scan(arm, K, d_eta, pool_p, pool_f, cfg, rng):
    """Failure rates along the grid until N* (the registered rule) and EXTRA points beyond it."""
    grid, tf, fr, hit = cfg["n_grid"], cfg["target_failure"], [], None
    for N in grid:
        fr.append(failure_rate(arm, K, d_eta, int(N), pool_p, pool_f, cfg, rng))
        if hit is None and len(fr) >= 2 and fr[-2] <= tf and fr[-1] <= tf:
            hit = len(fr) - 2
        if hit is not None and len(fr) >= hit + 2 + EXTRA:
            break
    return hit, fr


def boot_slopes(d_etas, paths, cfg, rng):
    """Resample the failure indicators at every grid point, find N* again, refit the slope."""
    grid, tf, R_ = cfg["n_grid"], cfg["target_failure"], cfg["reps"]
    out, censored = [], 0
    for _ in range(N_BOOT):
        ns = []
        for fr in paths:
            f = rng.binomial(R_, np.array(fr)) / R_
            ok = np.flatnonzero((f[:-1] <= tf) & (f[1:] <= tf))
            if len(ok):
                ns.append(float(grid[ok[0]]))
            else:
                ns.append(float(grid[len(fr) - 1])); censored += 1
        out.append(slope(d_etas, ns))
    out = np.array(out)
    return [float(np.percentile(out, 2.5)), float(np.percentile(out, 97.5))], censored


def diagnose():
    """No random numbers. For the uncentred empirical pools: the window-mean vector, and whether the estimator fails
    when the averaged noise is replaced by that vector (the limit of the resampled average as N grows)."""
    from injection_core import economy, impulse, prony_weights
    raw, _ = load_days()
    days, _, _ = standardize(raw)
    E, sig = SPEC["economy"], SPEC["noise_levels"]["sigma"]
    out = {}
    for name in ("windows", "block12", "block60"):
        for K, T in ((2, 5), (3, 7)):
            pool = BlockPool(days, T, BLOCK[name], T if name == "windows" else 1)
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


def run_arm(job):
    name, smoke, centre = job
    seed = (SEED_CENTRED if centre else SEED) + (100 if smoke else 0)
    idx = ARMS.index(name)
    rng = np.random.default_rng(np.random.SeedSequence([seed, idx, 0]))
    rng_boot = np.random.default_rng(np.random.SeedSequence([seed, idx, 1]))
    rng_kurt = np.random.default_rng(np.random.SeedSequence([seed, idx, 2]))
    E, NL = SPEC["economy"], SPEC["noise_levels"]
    cfg = dict(a=E["a"], kappa=E["kappa"], W=E["W"], sigma=NL["sigma"], sigma_f=NL["sigma_f"],
               reps=40 if smoke else 200, eps_rel=0.25, tagged_taps=6, target_failure=0.25,
               n_grid=np.unique(np.round(2.0 ** (np.arange(60) / 2))).astype(float))
    info = {}
    if name == "gaussian":
        pools = {T: GaussPool(T) for T in (5, 6, 7)}
    else:
        if name.startswith("garch"):
            nu = int(name[-1])
            raw_days = garch_days(nu, np.random.SeedSequence([seed, idx, 3]))
            info["garch"] = dict(GARCH, nu=nu)
        else:
            raw_days, _ = load_days()
        days, pool_kurt, n_changes = standardize(raw_days)
        B = BLOCK[name]
        pools = {T: BlockPool(days, T, B, T if name == "windows" else 1, centre=centre) for T in (5, 6, 7)}
        info.update(pool_excess_kurtosis=pool_kurt, n_changes=n_changes, block_windows=B, centred=centre,
                    block_starts={T: pools[T].M for T in (5, 6, 7)},
                    window_mean={T: pools[T].window_mean.tolist() for T in (5, 6, 7)})
    t0 = time.time()
    out = dict(info)
    g2 = E["K2"]["d_eta"][:3] if smoke else E["K2"]["d_eta"]
    g3 = E["K3"]["d_eta"][:3] if smoke else E["K3"]["d_eta"]
    grid = cfg["n_grid"]
    cfg["rc"] = E["K2"]["rc"]
    p2, t2 = [], []
    for de in g2:
        p2.append(scan("price", 2, de, pools[5], pools[6], cfg, rng))
        t2.append(scan("tagged", 2, de, pools[6], pools[6], cfg, rng))
    cfg["rc"] = E["K3"]["rc"]
    p3 = [scan("price", 3, de, pools[7], pools[6], cfg, rng) for de in g3]

    def pack(tag, d_etas, scans, with_slope=True):
        ns = [None if h is None else float(grid[h]) for h, _ in scans]
        out[f"{tag}_d_eta"] = list(d_etas)
        out[f"{tag}_N_star"] = ns
        out[f"{tag}_failure_paths"] = [fr for _, fr in scans]
        if with_slope:
            out[f"{tag}_slope"] = slope(d_etas, ns)
            if all(n is not None for n in ns):
                ci, cens = boot_slopes(d_etas, [fr for _, fr in scans], cfg, rng_boot)
                out[f"{tag}_slope_ci95"] = ci
                out[f"{tag}_boot_censored"] = cens
        return ns

    pack("K2_price", g2, p2)
    tg = pack("K2_tagged", g2, t2, with_slope=False)
    out["K2_tagged_max_over_min"] = (max(tg) / min(tg)) if all(n is not None for n in tg) else None
    pack("K3_price", g3, p3)
    out["draw_excess_kurtosis"] = {str(N): pools[5].draw_excess_kurtosis(N, rng_kurt) for N in KURT_N}
    out["seconds"] = round(time.time() - t0, 1)
    print(name, "done in", out["seconds"], "s", flush=True)
    return name, out


def main():
    smoke = "--smoke" in sys.argv[1:]
    centre = "--centred" in sys.argv[1:]
    name = "I1_posthoc_noise_robustness_centred.json" if centre else "I1_posthoc_noise_robustness.json"
    dest = sys.argv[sys.argv.index("--smoke") + 1] if smoke else os.path.join(HERE, "results", name)
    reproduce = "--reproduce" in sys.argv[1:]                       # same seed, written elsewhere, for comparison only
    if reproduce:
        dest = sys.argv[sys.argv.index("--reproduce") + 1]
    if not smoke and not reproduce and os.path.exists(dest):
        sys.exit("results file exists; each run of this analysis is made once with its fixed seed")
    raw_days, shas = load_days()
    _, pool_kurt, n_changes = standardize(raw_days)
    with ProcessPoolExecutor(max_workers=len(ARMS)) as ex:
        arms = dict(ex.map(run_arm, [(a, smoke, centre) for a in ARMS]))
    res = {
        "analysis": "I1_posthoc_noise_robustness",
        "status": "post hoc; not registered; written and run after the registered test P1_injection was reported",
        "run": 2 if centre else 1,
        "centred": centre,
        "smoke": smoke,
        "seed": (SEED_CENTRED if centre else SEED) + (100 if smoke else 0),
        "numpy": np.__version__,
        "registered_spec_sha256": hashlib.sha256(open(os.path.join(HERE, "prereg", "P1_injection.json")).read().encode()).hexdigest(),
        "noise_pool": {"source": "Binance spot BTCUSDT one-minute klines, all days of January to March 2025",
                       "files_sha256": shas, "days": len(raw_days), "n_changes": n_changes,
                       "excess_kurtosis": pool_kurt},
        "design": {"reps": 40 if smoke else 200, "grid": "2^(j/2), j = 0..59, rounded", "n_boot": N_BOOT,
                   "extra_grid_points": EXTRA, "block_windows": BLOCK, "garch": GARCH, "kurtosis_N": list(KURT_N)},
        "arms": arms,
        "diagnosis_of_run_1_windows_arm": diagnose() if centre else None,
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }
    json.dump(res, open(dest, "w"), indent=1)
    for a in ARMS:
        r = arms[a]
        print(a, "K2", r.get("K2_price_slope"), r.get("K2_price_slope_ci95"), "K3", r.get("K3_price_slope"),
              r.get("K3_price_slope_ci95"), "tagged", r.get("K2_tagged_N_star"), "kurt", r.get("draw_excess_kurtosis"))


if __name__ == "__main__":
    main()
