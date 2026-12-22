"""Second implementation of a subset, written from SPEC.md without importing core.py: plain scalar loops,
un-normalised signal sums, fee marginals by case, softmax Hedge. Seeds 0-19, 3 rules x 3 learners, compared with results.json."""
import json, math
from pathlib import Path
import numpy as np
H = Path(__file__).resolve().parent
W1 = 9.53

def run(seed, rule, learner):
    rng = np.random.default_rng(seed)
    e = (rng.standard_t(4, 5800) * math.sqrt(0.5)).tolist()
    z = (0.45 * rng.standard_normal(5800)).tolist()
    r2 = np.random.default_rng(10_000_000 + seed)
    coin = r2.random(5800).tolist(); pick = r2.integers(0, 5, 5800).tolist()
    px = [0.0]                                     # px[t] = x_{t-1}
    Sf = Ss = 0.0                                  # sums r^j x_{t-1-j}
    w = 0.0; total = 0.0; seen = 0; expo = []; last = None
    grid = np.arange(41) / 10.0; cum = np.zeros(41)
    reward = [0.0] * 5; plays = [0] * 5
    for t in range(5800):
        fees = t >= 1450
        sig = -0.10 * Ss; big = -0.45 * Sf * W1
        if not fees: fast = big
        elif rule == "gross_0.50": fast = math.copysign(max(abs(big) - 0.775, 0.0), big)
        else: fast = big / 2.65
        a = None
        if learner == "eps" and fees:
            vals = [reward[i] / plays[i] if plays[i] else 0.0 for i in range(5)]
            a = pick[t] if coin[t] < 0.05 else vals.index(max(vals))
            w = 0.25 * a
        Q = z[t] + fast + w * sig
        new = 0.3 * px[-1] + math.copysign(0.3 * math.sqrt(abs(Q)), Q) + e[t]
        now = (w, sig, z[t], fees, a); expo.append(w)
        if last:
            w0, s, b, f, a0 = last; move = new - px[-1]
            if learner == "gradient":
                m = s * move - 0.1 * w0 * s * s
                if f:
                    if rule == "smooth_1.50": m -= 1.5 * w0 * s * s
                    elif rule == "gross_0.50": m -= 0.5 * abs(s)
                    else: m -= 0.5 * s * (1 if b + w0 * s > 0 else -1)
                total += m; seen += 1
                if seen == 250:
                    w = min(4.0, max(0.0, w + 0.35 * total / 250)); total = 0.0; seen = 0
            elif f and learner != "none":
                def pay(v):
                    u = v * s; g = u * move - 0.05 * u * u
                    if rule == "smooth_1.50": return g - 0.75 * u * u
                    if rule == "gross_0.50": return g - 0.5 * abs(u)
                    return g - 0.5 * (abs(b + u) - abs(b))
                if learner == "mwu":
                    cum = cum + pay(grid)
                    lw = cum - np.logaddexp.reduce(cum)
                    w = float(np.sum(np.exp(lw) * grid))
                else:
                    reward[a0] += pay(w0); plays[a0] += 1
        last = now
        Sf = new + 0.55 * Sf; Ss = new + 0.90 * Ss
        px.append(new)
    x = np.array(px[1:])
    return float(np.mean(expo[3250:])), float(np.var(x[3250:]))

if __name__ == "__main__":
    R = json.loads((H / "results.json").read_text())["main_t4"]; bad = 0
    for rule in ("smooth_1.50", "net_0.50", "gross_0.50"):
        off = [run(s, rule, "none")[1] for s in range(20)]
        for l in ("gradient", "mwu", "eps"):
            v = [run(s, rule, l) for s in range(20)]; ref = R[rule][l]
            dw = max(abs(v[s][0] - ref["per_seed_w"][s]) for s in range(20))
            dv = max(abs(v[s][1] - off[s] - ref["per_seed_dvar"][s]) for s in range(20))
            same = sum(a[0] > .05 for a in v) == sum(z > .05 for z in ref["per_seed_w"][:20])
            bad += not (dw < 2e-6 and dv < 2e-6 and same)
            print(f"{rule:12s} {l:9s} max|dw|={dw:.1e} max|d(dVar)|={dv:.1e} wakes/20 agree={same}")
    print("PASS" if not bad else f"FAIL ({bad} cells)")
