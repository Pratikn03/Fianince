#!/usr/bin/env python3
"""Post hoc robustness analysis on the noise archive of the registered test. NOT registered. Run 4.

Why a fourth run. Run 3 (posthoc_noise_registered_days.py) resampled the 21 registered days in moving blocks that
stay inside a day. A minute near either end of a day lies in fewer block positions than a minute in the middle,
and seven of the ten largest changes of this archive fall in the first hour of one day, so the moving-block arms
drew an excess kurtosis of 11.0 to 14.1, below the archive's 16.4 and below the plan's threshold of 15. The
authors' instruction of 4 December 2026 names the stationary bootstrap. This run uses it. It was designed after
runs 1 to 3 had been read, and the paper says so. Runs 1 to 3 stay in the paper as they are.

Design, fixed before this run:
  resampling  the stationary bootstrap of Politis and Romano (1994): the 21 days are joined end to end on a circle
              (30,219 one-minute changes); a block starts at a minute drawn uniformly from the circle and holds a
              geometric number of consecutive windows with mean B; blocks are drawn until N windows are reached.
              Every minute is drawn with the same probability in every window position, so no window-mean vector
              is subtracted (it is constant) and no minute is under-weighted. 21 of the 30,219 joins between
              consecutive changes on the circle are joins between different days (20 inside the archive and the
              one that closes the circle; the results file records the 20).
  arms        sb12 (mean block of 12 windows) and sb60 (mean block of 60 windows), the block lengths of runs 1 to 3;
  the rest    economies, noise levels, estimators, failure rule, grid, N* rule, 200 replications, 2,000 resamples
              for the intervals: as in runs 1 to 3, read from the registered specification.
  exactness   up to 2^17 windows a draw is built block by block and the last block is cut so that the draw holds
              exactly N windows. Above 2^17 windows the number of blocks is 1 + Binomial(N - 1, 1 / B), the law of
              the number of blocks in a sequence of N windows, and the lengths are not conditioned on their sum:
              the draw then holds N windows up to a random factor whose standard deviation is at most
              sqrt(B / N) < 2.2%, and the average is taken over the windows actually drawn. The counts of windows
              by starting minute are generated exactly for that law (every window of a block is followed by the
              next one with probability 1 - 1 / B). No Gaussian draw is used at any N.
  T5.1        the excess kurtosis of one draw of N windows of five minutes, at N = 10^4, 10^5 and 10^6, built block
              by block; the plan's rule is a value above 15 at all three. Expected before the run, because every
              minute has the same weight: values near the archive's 16.4. The slopes were not known in advance.
One run with seed 20261207, saved to results/I1_posthoc_noise_stationary.json and reported in full.

Smoke test (other seed, small): python3 posthoc_noise_stationary.py --smoke OUT.json
Reproduction check:             python3 posthoc_noise_stationary.py --reproduce OUT.json
"""
import os, sys, json, time, hashlib
from concurrent.futures import ProcessPoolExecutor
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import posthoc_noise_robustness as P                               # scan and intervals of runs 1 and 2
import posthoc_noise_registered_days as R3                         # the archive and its check against the registered run
from injection_core import slope

SEED = 20261207
ARMS = ("sb12", "sb60")
BLOCK = {"sb12": 12, "sb60": 60}
SEQ_MAX = 2 ** 17


class StationaryPool:
    """Stationary bootstrap on the archive joined end to end on a circle; windows of T minutes; a block is a
    geometric number (mean B) of consecutive windows from a uniformly drawn starting minute."""

    def __init__(self, days, T, B, chunk=40):
        x = np.concatenate(days)
        self.T, self.B, self.q, self.chunk = T, B, 1.0 - 1.0 / B, chunk
        self.M = len(x)
        self.window_mean = np.full(T, float(x.mean()))             # the same in every window position
        self.x2 = np.concatenate([x, x])                           # a block runs on into the second copy: the circle
        # pre[i + T] = x2[i] + x2[i - T] + ...: sums along every T-th minute
        pad = (-len(self.x2)) % T
        c = np.concatenate([self.x2, np.zeros(pad)]).reshape(-1, T).cumsum(axis=0).reshape(-1)
        self.pre = np.concatenate([np.zeros(T), c])
        self.pw = [np.concatenate([[0.0], np.cumsum(self.x2 ** k)]) for k in (1, 2, 3, 4)]
        self.max_len = (self.M // T) - 1                           # a block longer than the circle is refused
        nwin = 2 * self.M - T + 1                                  # windows that fit in the two copies
        self.nb = -(-nwin // T)                                    # strides of T starting minutes
        self.W = np.zeros((self.nb * T, T))
        self.W[:nwin] = np.lib.stride_tricks.sliding_window_view(self.x2, T)

    def blocks(self, N, rng):
        """Starts and lengths (in windows) of the blocks of one draw of exactly N windows."""
        lens = np.empty(0, dtype=np.int64)
        tot = 0
        while tot < N:
            more = rng.geometric(1.0 / self.B, size=int((N - tot) / self.B * 1.2) + 16)
            lens = np.concatenate([lens, more])
            tot = int(lens.sum())
        cs = np.cumsum(lens)
        k = int(np.searchsorted(cs, N))
        lens = lens[:k + 1].copy()
        lens[k] -= cs[k] - N
        if lens.max() > self.max_len:
            raise RuntimeError("a block longer than the archive was drawn")
        return rng.integers(0, self.M, size=len(lens)), lens

    def _exact(self, N, R_, rng):
        j = np.arange(self.T)
        out = np.empty((R_, self.T))
        for i in range(R_):
            s, l = self.blocks(N, rng)
            a = s[:, None] + j[None, :]
            out[i] = (self.pre[a + l[:, None] * self.T] - self.pre[a]).sum(axis=0)
        return out / N

    def _bulk(self, N, R_, rng):
        T, M = self.T, self.M
        out = np.empty((R_, T))
        for a in range(0, R_, self.chunk):
            b = min(R_, a + self.chunk)
            nblocks = 1 + rng.binomial(N - 1, 1.0 / self.B, size=b - a)
            c = np.zeros((b - a, self.nb * T), dtype=np.int64)     # windows by starting minute
            c[:, :M] = rng.multinomial(nblocks, np.full(M, 1.0 / M))
            for k in range(1, self.nb):                            # a window is followed by the next with probability q
                c[:, k * T:(k + 1) * T] += rng.binomial(c[:, (k - 1) * T:k * T], self.q)
            if c[:, 2 * M - T + 1:].any():
                raise RuntimeError("a block ran past the second copy of the archive")
            out[a:b] = (c @ self.W) / c.sum(axis=1)[:, None]
        return out

    def mean_of(self, N, R_, rng):
        return self._exact(int(N), R_, rng) if N <= SEQ_MAX else self._bulk(int(N), R_, rng)

    def draw_excess_kurtosis(self, N, rng):
        """Sample excess kurtosis of the N*T one-minute changes in one draw of N windows, built block by block."""
        s, l = self.blocks(int(N), rng)
        n = int(N) * self.T
        m1, r2, r3, r4 = (float((p[s + l * self.T] - p[s]).sum()) / n for p in self.pw)
        c2 = r2 - m1 ** 2
        c4 = r4 - 4 * m1 * r3 + 6 * m1 ** 2 * r2 - 3 * m1 ** 4
        return float(c4 / c2 ** 2 - 3.0)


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
    raw_days, _ = R3.load_registered_days()
    days, pool_kurt, n_changes = P.standardize(raw_days)
    B = BLOCK[name]
    pools = {T: StationaryPool(days, T, B) for T in (5, 6, 7)}
    out = dict(pool_excess_kurtosis=pool_kurt, n_changes=n_changes, mean_block_windows=B, centred=False,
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
    smoke = "--smoke" in sys.argv[1:]
    reproduce = "--reproduce" in sys.argv[1:]
    dest = os.path.join(HERE, "results", "I1_posthoc_noise_stationary.json")
    if smoke:
        dest = sys.argv[sys.argv.index("--smoke") + 1]
    if reproduce:
        dest = sys.argv[sys.argv.index("--reproduce") + 1]
    if not smoke and not reproduce and os.path.exists(dest):
        sys.exit("results file exists; this analysis is run once with its fixed seed")
    raw_days, shas = R3.load_registered_days()
    check = R3.check_against_registered(raw_days)
    if not check["passed"]:
        sys.exit("the files in data_injection/ are not the archive of the registered test: " + json.dumps(check))
    days, pool_kurt, n_changes = P.standardize(raw_days)
    with ProcessPoolExecutor(max_workers=len(ARMS)) as ex:
        arms = dict(ex.map(run_arm, [(a, smoke) for a in ARMS]))
    res = {
        "analysis": "I1_posthoc_noise_stationary",
        "status": "post hoc; not registered; designed after runs 1 to 3 had been read",
        "run": 4,
        "centred": False,
        "smoke": smoke,
        "seed": SEED + (100 if smoke else 0),
        "numpy": np.__version__,
        "registered_spec_sha256": hashlib.sha256(open(os.path.join(HERE, "prereg", "P1_injection.json")).read().encode()).hexdigest(),
        "noise_pool": {"source": "the 21 days of the registered test, joined end to end on a circle",
                       "files_sha256": shas, "days": len(raw_days), "n_changes": n_changes,
                       "excess_kurtosis": pool_kurt, "joins_between_days": len(raw_days) - 1,
                       "check_against_registered_result": check},
        "design": {"reps": 40 if smoke else 200, "grid": "2^(j/2), j = 0..59, rounded", "n_boot": P.N_BOOT,
                   "extra_grid_points": P.EXTRA, "mean_block_windows": dict(BLOCK), "exact_up_to_windows": SEQ_MAX,
                   "kurtosis_N": list(P.KURT_N)},
        "arms": arms,
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }
    json.dump(res, open(dest, "w"), indent=1)
    for a in ARMS:
        r = arms[a]
        print(a, "K2", r.get("K2_price_slope"), r.get("K2_price_slope_ci95"), "K3", r.get("K3_price_slope"),
              r.get("K3_price_slope_ci95"), "tagged", r.get("K2_tagged_N_star"), "kurt", r.get("draw_excess_kurtosis"))


if __name__ == "__main__":
    main()
