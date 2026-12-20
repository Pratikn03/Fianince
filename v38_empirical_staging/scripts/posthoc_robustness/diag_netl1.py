"""POST HOC diagnostic: why do full-information grid learners not wake under netted L1 where the
gradient rule does? Re-simulates the P_A path (identical to P_B while w2 == 0) and evaluates, per
post-fee batch, (i) the original gradient rule's batch statistic and (ii) the counterfactual batch
payoff of small exposures under the netted fee."""
import sys, json, numpy as np
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import posthoc_benchmark as P

def path(seed, tau=0.45, regime="net_l1"):
    # instrumented replay: copy of dynamics, P_A (w2 == 0), store per-period quantities
    rng = np.random.default_rng(seed); T=5800; T_burn=200; T_pre=1450
    eps_F = rng.standard_t(df=4, size=T)/np.sqrt(2.0); xi = rng.standard_t(df=4, size=T)/np.sqrt(2.0)*0.35
    u0 = (rng.random(T) >= 0.0).astype(float) * (rng.standard_t(df=5, size=T)/np.sqrt(5.0/3.0)*0.55)
    g_F=F_prev=p_prev=x_prev=y1=y2=0.0; w1=2.85; c1=0.012
    rows=[]; prev=None
    for t in range(T):
        g_F = 0.72*g_F + 0.55*eps_F[t]; F_t = F_prev + g_F
        u1 = w1*y1; Q = xi[t]+u0[t]+u1
        x_t = 0.25*x_prev + P.sqrt_impact(Q) - 0.65*g_F; p_t = F_t + x_t; dp = p_t - p_prev
        if prev is not None and t >= T_burn:
            py1, py2, pu0, pu1, fee = prev
            un = pu0+pu1
            g1 = py1*dp - c1*w1*py1**2
            if fee and abs(un) > 1e-12: g1 -= tau*np.sign(un)*py1
            w1 = float(np.clip(w1 + 0.010*np.clip(g1,-1.5,1.5), 0, 3.2))
            rows.append((t, fee, py2, dp, un))
        prev = (y1, y2, u0[t], u1, t >= T_pre)
        y1 = 0.15*y1 + 0.85*dp; y2 = 0.85*y2 + 0.15*dp; F_prev=F_t; p_prev=p_t; x_prev=x_t
    return np.array(rows)

out = {}
for seed in range(5):
    r = path(seed); t, fee, y2, dp, n = r.T; fee = fee.astype(bool)
    s = fee & (t >= 1450 + 1800)
    grad_stat = np.clip(y2*dp - 0.45*np.sign(n)*y2, -1, 1)[s].mean()
    margin = np.clip(y2*dp, -1, 1)[s].mean()
    subsidy = (-0.45*np.sign(n)*y2)[s].mean()
    cf = {w: float(np.mean(w*np.clip(y2*dp,-1,1) - 0.0025*w**2*y2**2 - 0.45*(np.abs(n + w*y2) - np.abs(n)))[...] if False else
          np.mean((w*np.clip(y2*dp,-1,1) - 0.0025*w**2*y2**2 - 0.45*(np.abs(n + w*y2) - np.abs(n)))[s])) for w in [0.01, 0.1, 0.3]}
    out[seed] = {"gradient_batch_stat_mean": float(grad_stat), "clipped_margin_mean": float(margin), "netted_fee_first_order_term_mean": float(subsidy),
                 "corr_sign_n_y2": float(np.corrcoef(np.sign(n[s]), y2[s])[0,1]),
                 "counterfactual_per_period_payoff": {str(k): float(v) for k, v in cf.items()},
                 "mean_abs_n": float(np.abs(n[s]).mean()), "mean_abs_y2": float(np.abs(y2[s]).mean())}
print(json.dumps(out, indent=1))
json.dump(out, open(P.OUT / 'diag_netl1.json','w'), indent=1)
