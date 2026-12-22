"""Closed-loop tail check, Supp. rem:nonlinear_ar_sharpness (l.3251). The paper gives no (a, kappa, w, r),
seed or sample size, so the printed numbers cannot be recomputed. This script measures the same quantities at
stated parameter sets: x_t = a x_{t-1} + kappa S_theta(sum q_i) + eps_t, q_{i,t+1} = r_i q_{i,t} + w_i x_t, sigma=1."""
import json, os
import numpy as np
SETS = {   # name: (a, kappa, w, r); all satisfy a + sum kappa|w|/(1-r) < 1
 'worked instance of Supp. l.2470 (0.2,1,(0.2,0.5)), S=0.6': (.2, 1., [.2], [.5]),
 'one momentum group (0.2,1,(0.35,0.5)), S=0.9': (.2, 1., [.35], [.5]),
 'two groups, S=0.95': (.2, 1., [.15, .09], [.5, .8]),
 'contrarian w=-0.35, |S|=0.9': (.2, 1., [-.35], [.5]),
}
P, B, T = 20000, 1000, 1000          # independent paths, burn-in, kept dates
OUT = {}
for name, (a, k, w, r) in SETS.items():
    w, r = np.array(w), np.array(r); OUT[name] = {}
    for th in (.5, 1., 1.5, 2.):
        rng = np.random.default_rng(1); x = np.zeros(P); q = np.zeros((len(w), P))
        m2 = np.zeros(P); m4 = np.zeros(P); keep = []
        for t in range(B+T):
            Q = q.sum(0)
            if t >= B:
                m2 += Q*Q; m4 += Q**4
                if t % 10 == 0: keep.append(Q.astype(np.float32))
            x = a*x + k*np.sign(Q)*np.maximum(np.abs(Q)-th, 0) + rng.standard_normal(P)
            q = r[:, None]*q + w[:, None]*x
        V, F = m2.mean()/T, m4.mean()/T; ku = F/V**2-3
        g = P//20; js = np.array([m4[i*g:(i+1)*g].mean()/T/(m2[i*g:(i+1)*g].mean()/T)**2-3 for i in range(20)])
        z = np.abs(np.concatenate(keep))/np.sqrt(V); c = np.mean(np.abs(z-4) < .1)/.2/2
        OUT[name][th] = dict(SD_Q=V**.5, excess_kurtosis=ku, se=js.std(ddof=1)/20**.5, density_ratio_at_4sd=c/(np.exp(-8)/np.sqrt(2*np.pi)))
        print(name, th, OUT[name][th], flush=True)
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out_closed_loop_kurtosis.json'), 'w'), indent=1, default=float)
