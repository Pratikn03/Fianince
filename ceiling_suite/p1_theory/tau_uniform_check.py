"""Numerical check of tau-uniformity for prop:passive (ii).

Model (as in Lean, PublicationRevision39e.passive_tau_pair_order):
  memories m_i = c + d * s_i, merged weights w_i (= q_i * rate_i),
  AR polynomial A(z) = 1 - a z - kappa z sum_i w_i / (1 - m_i z),
  spectral density f = sigma / |A(e^{ix})|^2,
  I = 1/2 * mean_x (rho - 1 - log rho), rho = f1/f0 = |A0|^2/|A1|^2.
  economy 0: s = (pp, -pm), w = (q pm, q pp)
  economy 1: s = (pm, -pp), w = (q pp, q pm),  pm/pp = 1/2 -/+ tau/q.
We report I / (tau^2 d^6) and the kernel l1 gap / (tau d^3).
"""
import mpmath as mp

mp.mp.dps = 80


def A(z, a, kappa, ws, ms):
    return 1 - a * z - kappa * z * sum(w / (1 - m * z) for w, m in zip(ws, ms))


def econs(q, tau, c, d):
    pm = mp.mpf(1) / 2 - tau / q
    pp = mp.mpf(1) / 2 + tau / q
    s0, w0 = (pp, -pm), (q * pm, q * pp)
    s1, w1 = (pm, -pp), (q * pp, q * pm)
    m0 = [c + d * s for s in s0]
    m1 = [c + d * s for s in s1]
    return (w0, m0), (w1, m1), pm, pp


def rate(a, kappa, q, tau, c, d, N=256):
    (w0, m0), (w1, m1), pm, pp = econs(q, tau, c, d)
    tot = mp.mpf(0)
    for k in range(N):
        x = 2 * mp.pi * k / N
        z = mp.exp(1j * x)
        r = abs(A(z, a, kappa, w0, m0)) ** 2 / abs(A(z, a, kappa, w1, m1)) ** 2
        u = r - 1
        tot += u - mp.log1p(u)
    return tot / N / 2


def kernel_l1(q, tau, c, d, M=4000):
    (w0, m0), (w1, m1), pm, pp = econs(q, tau, c, d)
    s = mp.mpf(0)
    for j in range(M):
        k1 = sum(w * m ** j for w, m in zip(w1, m1))
        k0 = sum(w * m ** j for w, m in zip(w0, m0))
        s += abs(k1 - k0)
    return s


def main():
    for (a, kappa, q, c) in [(0, 1, mp.mpf('0.1'), mp.mpf('0.5')),
                             (mp.mpf('0.2'), mp.mpf('0.5'), mp.mpf('0.4'), mp.mpf('0.3')),
                             (mp.mpf('-0.3'), mp.mpf('2'), mp.mpf('0.05'), mp.mpf('0.7'))]:
        print(f"== a={a}, kappa={kappa}, q={q}, c={c}  (tau range (0, q/2) = (0, {q/2}))")
        print(f"{'tau/q':>10} {'d':>8} {'I':>14} {'I/(tau^2 d^6)':>16} {'l1gap/(tau d^3)':>16}")
        for tq in ['0.45', '0.25', '0.1', '1e-2', '1e-3', '1e-5', '1e-8']:
            tau = q * mp.mpf(tq)
            for d in ['0.1', '0.03', '0.01', '0.001']:
                d = mp.mpf(d)
                if c + d >= 1:
                    continue
                I = rate(a, kappa, q, tau, c, d)
                L = kernel_l1(q, tau, c, d, M=600 if c < 0.6 else 1200)
                print(f"{float(tq):>10.1e} {float(d):>8.3f} {float(I):>14.4e} "
                      f"{float(I / (tau**2 * d**6)):>16.6f} {float(L / (tau * d**3)):>16.6f}")


if __name__ == '__main__':
    main()
