"""Core of the rebuilt benchmark. Every constant and formula is stated in SPEC.md.

All arrays are vectorised over seeds (axis 0). No constant here may be changed after SPEC.sha256
is written; later changes go to AMENDMENTS.md.
"""
from __future__ import annotations
import numpy as np

T, T_INT, T_EVAL, BATCH = 5800, 1450, 3250, 250
A, LAM = 0.30, 0.30                    # persistence of x, square-root impact coefficient
R1, R2 = 0.55, 0.90                    # memories of the fast and slow signals
SIG0 = 0.45                            # s.d. of background flow
C2, LR = 0.10, 0.35                    # slow sleeve's quadratic trading cost, gradient step
WMAX = 4.0
GRID = np.linspace(0.0, WMAX, 41)      # multiplicative-weights experts
ARMS = np.array([0.0, 0.25, 0.50, 0.75, 1.0])
EPS, ETA = 0.05, 1.0
OTR_FREE = SIG0 * np.sqrt(2.0 / np.pi)  # free allowance = mean absolute background flow
MT = (0.30 - 0.15) / 2.0               # maker-taker: half of the orders take, half make

# name -> (kind, parameter)
RULES = {
    "none": ("none", 0.0),
    "smooth_1.50": ("smooth", 1.50), "smooth_2.75": ("smooth", 2.75), "smooth_8.00": ("smooth", 8.00),
    "gross_0.10": ("gross", 0.10), "gross_0.25": ("gross", 0.25),
    "gross_0.50": ("gross", 0.50), "gross_0.75": ("gross", 0.75),
    "net_0.50": ("net", 0.50),
    "otr_1.50": ("otr", 1.50), "maker_taker": ("gross", MT), "batch_5": ("batch", 5),
}


def impact(q):
    return LAM * np.sign(q) * np.sqrt(np.abs(q))


def shocks(seeds, nu=4, p_atom=0.0, T=T):
    e, u = np.empty((len(seeds), T)), np.empty((len(seeds), T))
    for i, s in enumerate(seeds):
        g = np.random.default_rng(int(s))
        e[i] = g.standard_t(nu, size=T) / np.sqrt(nu / (nu - 2.0))
        z = g.normal(0.0, SIG0, size=T)
        u[i] = np.where(g.random(T) >= p_atom, z, 0.0)
    return e, u


def fast_flow(raw, kind, par, alpha=None):
    """Fast desk's flow under a rule. PRESCRIBED (fixed by construction), unless alpha is given."""
    if alpha is not None:
        return alpha * raw
    if kind == "smooth":
        return raw / (1.0 + 1.10 * par)
    if kind == "net":
        return raw / (1.0 + 1.10 * 1.50)
    if kind == "gross":
        return np.sign(raw) * np.maximum(np.abs(raw) - 1.55 * par, 0.0)
    if kind == "otr":
        a = np.abs(raw)
        return np.sign(raw) * (np.minimum(a, OTR_FREE) + np.maximum(a - OTR_FREE, 0.0) / (1.0 + 1.10 * par))
    return raw


def fee(w, s, u0, kind, par):
    """Slow sleeve's incremental fee at exposure w (broadcasts)."""
    if kind == "smooth":
        return 0.5 * par * (w * s) ** 2
    if kind == "gross":
        return par * np.abs(w * s)
    if kind == "net":
        return par * (np.abs(u0 + w * s) - np.abs(u0))
    if kind == "otr":
        return 0.5 * par * np.maximum(np.abs(w * s) - OTR_FREE, 0.0) ** 2
    return np.zeros(np.broadcast(w, s, u0).shape)


def fee_slope(w, s, u0, kind, par):
    """Right derivative of fee() in w at w >= 0."""
    if kind == "smooth":
        return par * w * s * s
    if kind == "gross":
        return par * np.abs(s)
    if kind == "net":
        n = u0 + w * s
        return par * np.where(n == 0.0, np.abs(s), np.sign(n) * s)
    if kind == "otr":
        return par * np.maximum(np.abs(w * s) - OTR_FREE, 0.0) * np.abs(s)
    return np.zeros(np.broadcast(w, s, u0).shape)


def simulate(seeds, w1, rule="none", learner=None, nu=4, p_atom=0.0, conditioning=False,
             alpha=None, data=None, T=T):
    """learner None = population A (no slow sleeve); else 'gradient' | 'mwu' | 'eps'.

    Order at t uses x up to t-1, trades at t (moves x_t), earns x_{t+1}-x_t. Returns per-seed statistics.
    """
    kind, par = RULES[rule]
    eps, u0 = data if data is not None else shocks(seeds, nu, p_atom, T)
    n = len(seeds)
    x = np.zeros(n); m1 = np.zeros(n); m2 = np.zeros(n)      # m_i = (1-r_i) sum r_i^j x_{t-1-j}
    w2 = np.zeros(n)
    acc = np.zeros(n); cnt = 0                                # gradient buffer
    score = np.zeros((n, len(GRID)))
    q, k = np.zeros((n, len(ARMS))), np.zeros((n, len(ARMS)))
    if learner == "eps":
        r = [np.random.default_rng(10_000_000 + int(s)) for s in seeds]
        U = np.stack([g.random(T) for g in r]); V = np.stack([g.integers(0, len(ARMS), T) for g in r])
    rows = np.arange(n); arm = np.zeros(n, int)
    B = par if kind == "batch" else 1
    q_acc = np.zeros(n); s_acc = np.zeros(n)
    X = np.empty((n, T)); W = np.empty((n, T)); F1 = np.empty((n, T))
    S2 = np.empty((n, T)); prev = None
    for t in range(T):
        on = t >= T_INT
        raw = -w1 * m1; s2 = -m2
        if conditioning:
            s2 = np.where(u0[:, t] != 0.0, s2, 0.0)
        u1 = fast_flow(raw, kind, par, alpha) if on else raw
        if learner == "eps" and on:
            greedy = np.argmax(q, axis=1)                     # ties -> smallest exposure
            arm = np.where(U[:, t] < EPS, V[:, t], greedy)
            w2 = ARMS[arm]
        w_t = w2                                              # exposure actually traded at t
        flow = u0[:, t] + u1 + w_t * s2
        traded, sig = True, s2
        if on and kind == "batch":                            # accumulate, clear every B periods
            q_acc += flow; s_acc += s2
            traded = (t - T_INT + 1) % B == 0
            if traded:
                flow, sig = q_acc, s_acc
                q_acc, s_acc = np.zeros(n), np.zeros(n)
            else:
                flow = np.zeros(n)
        xn = A * x + impact(flow) + eps[:, t]
        dx = xn - x
        if prev is not None and learner is not None:          # learn from the order of t-1
            pw, ps, pu, pon, ptr, parm = prev
            if learner == "gradient":
                if ptr:
                    g = ps * dx - C2 * pw * ps * ps
                    if pon:
                        g = g - fee_slope(pw, ps, pu, kind, par)
                    acc += g
                cnt += 1
                if cnt == BATCH:
                    w2 = np.clip(w2 + LR * acc / BATCH, 0.0, WMAX)
                    acc = np.zeros(n); cnt = 0
            elif pon and ptr:
                if learner == "mwu":
                    s, u = ps[:, None], pu[:, None]
                    score += GRID * s * dx[:, None] - 0.5 * C2 * (GRID * s) ** 2 - fee(GRID, s, u, kind, par)
                    p = np.exp(ETA * (score - score.max(axis=1, keepdims=True)))
                    w2 = (p @ GRID) / p.sum(axis=1)
                else:
                    rew = pw * ps * dx - 0.5 * C2 * (pw * ps) ** 2 - fee(pw, ps, pu, kind, par)
                    k[rows, parm] += 1
                    q[rows, parm] += (rew - q[rows, parm]) / k[rows, parm]
        X[:, t], W[:, t], F1[:, t], S2[:, t] = xn, w_t, u1, s2
        prev = (w_t, sig, u0[:, t], on, traded, arm)
        m1 = R1 * m1 + (1 - R1) * xn
        m2 = R2 * m2 + (1 - R2) * xn
        x = xn
    return summarise(X, W, F1, S2, u0)


def summarise(X, W, F1, S2, u0):
    ev = slice(T_EVAL, T)
    xe, dxe = X[:, ev], np.diff(X[:, T_EVAL - 1:T], axis=1)
    q75, q25 = np.percentile(xe, [75, 25], axis=1)
    s = S2[:, ev]; a = np.abs(s)
    nxt = np.diff(X[:, ev], axis=1)
    return {"var": xe.var(axis=1), "iqr": q75 - q25, "sd_dx": dxe.std(axis=1),
            "w_eval": W[:, ev].mean(axis=1), "w_pre_max": W[:, :T_INT].max(axis=1),
            "fast_abs": np.abs(F1[:, ev]).mean(axis=1),
            "deadband": (a * (u0[:, ev] == 0.0)).sum(axis=1) / np.maximum(a.sum(axis=1), 1e-300),
            "g_unit": (s[:, :-1] * nxt).mean(axis=1) / np.maximum(a.mean(axis=1), 1e-300)}
