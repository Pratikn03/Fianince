"""Two verified reports bought on one passive history: a lower bound on what they are worth (synthetic; reads no data).

Economies, losses and class costs of Main Section 7.9, fixed impact, equal priors, unit Gaussian news. The public record P
is T = 1,000 consecutive stationary pricing errors x_1..x_T. The reports V are the low-memory class's orders at dates T-1
and T plus independent Gaussian reporting noise of standard deviation tau. Both come from one path, so they share its
shocks. Timing: x_t = a x_{t-1} + kappa (u_{1,t} + u_{2,t}) + eps_t and u_{i,t+1} = r_i u_{i,t} + w_i x_t.

Lower bound on the price-only risk: R(P) >= min(b0,b1)/2 (1 - sqrt(KL/2)), KL = KL(P0 || P1) of the T prices.
Upper bound on the joint risk: the buyer may use only x_{T-4..T-1} and the two reports; min(b0 f0, b1 f1) is at most the
geometric mean, so R(P,V) <= sqrt(b0 b1) B / 2 with B the affinity of the two six-variable normal laws. Ignoring every
signal gives min(b0,b1)/2. These are floating-point evaluations with a conservative rounding margin, not certified bounds.

Writes same_history.json; --check compares.
"""
import json
import math
import sys
from pathlib import Path

import numpy as np

from fee_curve import A, KAPPA, POP, compute
from purchase import same

OUT = Path(__file__).with_name('same_history.json')
T = 1000
NOISE = (0.005, 0.01, 0.02, 0.04)
FEES = (0.001, 0.002, 0.003, 0.004, 0.005)


def system(pop):
    """State (x_t, u_{1,t+1}, u_{2,t+1}); transition F and loading G on eps_{t+1}."""
    (r1, w1), (r2, w2) = pop
    F = np.array([[A, KAPPA, KAPPA], [w1 * A, r1 + w1 * KAPPA, w1 * KAPPA], [w2 * A, w2 * KAPPA, r2 + w2 * KAPPA]])
    return F, np.array([1.0, w1, w2])


def stationary(F, G):
    assert max(abs(np.linalg.eigvals(F))) < 1
    n = len(F)
    P = np.linalg.solve(np.eye(n * n) - np.kron(F, F), np.outer(G, G).ravel()).reshape(n, n)
    assert np.abs(F @ P @ F.T + np.outer(G, G) - P).max() < 1e-14 and np.linalg.eigvalsh(P).min() > 0
    return (P + P.T) / 2


def covariances(pop, lags):
    """cross[h] = E[s_{t+h} s_t'] for the state s."""
    F, G = system(pop)
    out = [stationary(F, G)]
    for _ in range(lags):
        out.append(F @ out[-1])
    return out


def price_cov(pop):
    c = np.array([m[0, 0] for m in covariances(pop, T - 1)])
    return c[np.abs(np.subtract.outer(np.arange(T), np.arange(T)))]


def price_kl(pops):
    """KL(P0 || P1) of T consecutive pricing errors, through the eigenvalues of the whitened covariance difference."""
    S0, S1 = (price_cov(p) for p in pops)
    L = np.linalg.cholesky(S1)
    D = np.linalg.solve(L, np.linalg.solve(L, S0 - S1).T)
    lam = np.linalg.eigvalsh((D + D.T) / 2)
    return float(math.fsum(x - math.log1p(x) for x in lam) / 2)


def joint_cov(pop, tau, dates=(4, 3, 2, 1), reports=(2, 1), which=1):
    """Law of x at T - dates and of class `which`'s orders at T + 1 - reports (so reports (2, 1) are dates T-1 and T).

    An order at date s is a component of the state at date s - 1.
    """
    cross = covariances(pop, 12)
    items = [(-d, 0) for d in dates] + [(-r, which) for r in reports]   # (state date relative to T, component)
    n = len(items)
    C = np.zeros((n, n))
    for i, (s, p) in enumerate(items):
        for j, (t, q) in enumerate(items):
            C[i, j] = cross[s - t][p, q] if s >= t else cross[t - s][q, p]
    C[np.arange(len(dates), n), np.arange(len(dates), n)] += tau ** 2
    assert np.linalg.eigvalsh(C).min() > 0
    return C


def affinity(C0, C1):
    ld = [np.linalg.slogdet(M)[1] for M in (C0, C1, (C0 + C1) / 2)]
    return float(math.exp((ld[0] + ld[1]) / 4 - ld[2] / 2))


def fourier_gap(pop, n=4096):
    """Largest difference between the covariances above and those from the spectral density."""
    F, G = system(pop)
    om = 2 * np.pi * np.arange(n) / n
    H = np.array([np.linalg.solve(np.eye(3) - F * np.exp(-1j * x), G) for x in om])
    gap = 0.0
    cross = covariances(pop, 5)
    for h in range(6):
        C = np.einsum('k,ki,kj->ij', np.exp(1j * om * h), H, H.conj()).real / n
        gap = max(gap, float(np.abs(C - cross[h]).max()))
    return gap


def direct_simulation(pop, n=400000, seed=1212):
    """The timing of the model itself, simulated: largest standardized gap to the six-variable covariance at tau = 0.01."""
    rng = np.random.default_rng(seed)
    (r1, w1), (r2, w2) = pop
    u1 = np.zeros(n)
    u2 = np.zeros(n)
    xs, us = [np.zeros(n)], []
    for _ in range(80):
        x = A * xs[-1] + KAPPA * (u1 + u2) + rng.standard_normal(n)
        us.append(u1)
        xs.append(x)
        u1, u2 = r1 * u1 + w1 * x, r2 * u2 + w2 * x
    # date T is the last one: x_{T-4..T-1} and the first class's orders at T-1 and T
    data = np.column_stack([xs[-5], xs[-4], xs[-3], xs[-2], us[-2] + 0.01 * rng.standard_normal(n),
                            us[-1] + 0.01 * rng.standard_normal(n)])
    C = joint_cov(pop, 0.01)
    S = data.T @ data / n
    se = np.sqrt((C ** 2 + np.outer(np.diag(C), np.diag(C))) / n)
    return float(np.abs((S - C) / se).max())


def reports_alone(b0, b1, tau, n=2400):
    """Risk of the two reports without any price, by quadrature: zero-mean normal pairs in polar coordinates.

    In direction phi the two weighted densities are b_i exp(-r^2 q_i / 2) / (2 pi |C_i|^(1/2)), q_i = e' C_i^{-1} e, and cross at
    most once in r^2, so the radial integral of the smaller one is in closed form.
    """
    C = [joint_cov(p, tau, dates=()) for p in POP]
    inv = [np.linalg.inv(c) for c in C]
    k = [b / (2 * math.pi * math.sqrt(np.linalg.det(c))) for b, c in zip((b0, b1), C)]
    total = 0.0
    for j in range(n):
        phi = math.pi * (j + .5) / n
        e = np.array([math.cos(phi), math.sin(phi)])
        q = [float(e @ m @ e) for m in inv]
        # integral of min_i k_i exp(-q_i s) ds over s = r^2/2 in (0, infinity)
        tail = [a / x for a, x in zip(k, q)]
        if q[0] == q[1]:
            total += min(tail)
            continue
        s = math.log(k[0] / k[1]) / (q[0] - q[1])  # where the two are equal
        if s <= 0:
            total += tail[0] if q[0] > q[1] else tail[1]
        else:
            first = 0 if k[0] < k[1] else 1
            other = 1 - first
            total += tail[first] * (1 - math.exp(-q[first] * s)) + tail[other] * math.exp(-q[other] * s)
    return total * 2 * math.pi / n / 2


def up(x, k=6):
    return math.ceil(x * 10 ** k) / 10 ** k


def down(x, k=6):
    return math.floor(x * 10 ** k) / 10 ** k


def result():
    b0, b1 = compute()['regret_gaps']
    constant = min(b0, b1) / 2
    kl = price_kl(POP)
    floor = constant * (1 - math.sqrt(kl / 2))

    def row(tau, **kw):
        B = affinity(joint_cov(POP[0], tau, **kw), joint_cov(POP[1], tau, **kw))
        ceiling = min(math.sqrt(b0 * b1) * B / 2, constant)
        return dict(tau=tau, affinity=B, joint_risk_at_most=ceiling, gross_gain_at_least=max(floor - ceiling, 0.0))
    rows = [row(t) for t in NOISE]
    variants = {'one report (date T)': row(0.01, reports=(1,)), 'one report (date T-1), the last one missing': row(0.01, reports=(2,)),
                'reports of the other class': row(0.01, which=2), 'reports without prices': row(0.01, dates=())}
    # With probability e (independent of the market, unknown to the buyer) the reports are the other class's orders. The
    # record's law is then a mixture, and sqrt((x + y)(z + w)) is at most the sum of the four square roots.
    labels = []
    low, high = [joint_cov(p, 0.01) for p in POP], [joint_cov(p, 0.01, which=2) for p in POP]
    for e in (0.01, 0.02, 0.05, 0.10):
        B = (1 - e) * affinity(*low) + e * affinity(*high) + math.sqrt(e * (1 - e)) * (affinity(low[0], high[1]) + affinity(high[0], low[1]))
        hi = min(math.sqrt(b0 * b1) * B / 2, constant)
        labels.append(dict(error_rate=e, joint_risk_at_most=hi, gross_gain_at_least=max(floor - hi, 0.0)))
    prior = []
    for q in (0.2, 0.35, 0.5, 0.65, 0.8):       # prior probability of market 1
        B = rows[1]['affinity']
        c = min((1 - q) * b0, q * b1)
        lo = c * (1 - math.sqrt(kl / 2))
        hi = min(math.sqrt(q * (1 - q) * b0 * b1) * B, c)
        prior.append(dict(prior_of_market_1=q, no_record_risk=c, joint_risk_at_most=hi, gross_gain_at_least=max(lo - hi, 0.0)))
    alone = []
    for t in NOISE:
        risk, finer = reports_alone(b0, b1, t), reports_alone(b0, b1, t, 4800)
        assert abs(risk - finer) < 1e-10
        C = [joint_cov(p, t, dates=()) for p in POP]
        assert np.linalg.eigvalsh(C[0] - C[1]).min() > 0   # so f1/f0 is largest at the origin
        ratio = math.sqrt(np.linalg.det(C[0]) / np.linalg.det(C[1]))
        assert ratio < b0 / b1 and abs(constant - finer) < 1e-12   # b1 f1 < b0 f0 everywhere: the reports change no action
        alone.append(dict(tau=t, largest_density_ratio=ratio, ratio_needed_to_change_the_action=b0 / b1))
    return dict(reports_without_prices=alone, T=T, regret_gaps=[b0, b1], no_record_risk=constant, price_KL=kl, price_risk_at_least=floor, rows=rows,
                net_gain_at_least=[dict(fee=f, by_noise=[r['gross_gain_at_least'] - f for r in rows],
                                        fee_exceeds_no_record_risk=bool(f >= constant)) for f in FEES],
                variants=variants, label_errors=labels, prior=prior, fourier_gap=max(fourier_gap(p) for p in POP) < 2e-14)


def main():
    r = json.loads(json.dumps(result()))
    assert r['fourier_gap'] is True
    assert r['price_risk_at_least'] > 0.00480477 and r['rows'][1]['gross_gain_at_least'] > 0.0034
    if '--check' in sys.argv:
        old = json.loads(OUT.read_text())
        sim = old.pop('simulation_largest_z')
        assert max(sim) < 4.5
        # the KL is a difference of nearly equal matrices: compare it to four digits, the rest as stored
        assert math.isclose(old['price_KL'], r['price_KL'], rel_tol=1e-4)
        r['price_KL'] = old['price_KL']
        same(r, old, rel=1e-6)
        print('same_history.json: every field reproduced')
        return
    r['simulation_largest_z'] = [direct_simulation(p) for p in POP]
    OUT.write_text(json.dumps(r, indent=1) + '\n')
    print(json.dumps(r, indent=1))


if __name__ == '__main__':
    main()
