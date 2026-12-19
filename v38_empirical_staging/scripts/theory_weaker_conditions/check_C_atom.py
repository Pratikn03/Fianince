"""Checks for Proposition C (netting branch with an atom at zero).

Netted fee tau(u) = k|u| + c u^2 (k = tau_lin) on u0 + w s.  Right derivative at w=0 of
F(w) = E[tau(u0 + w s)] should equal
  M(s) = k E[sgn(u0) s 1{u0!=0}] + k E[|s| 1{u0=0}] + E[2 c u0 s].
(ii) spread twin: s independent of u0, E s = 0  =>  M(s) = k p_atom E|s|.
(iii) conditioning twin s~ = s 1{u0 != 0}         =>  atom term vanishes, M(s~) = k E[sgn(u0)s~] + E[2c u0 s~].
Exact evaluation: we use a finite-difference quotient at several small w with common random numbers
and also the exact closed form for comparison; dependent (u0, s) case included.
"""
import numpy as np

rng = np.random.default_rng(11)
N = 2_000_000
k, c = 0.45, 0.7


def make(p_atom, dep):
    cont = rng.standard_t(5, N)
    atom = rng.uniform(size=N) < p_atom
    u0 = np.where(atom, 0.0, cont)
    eps = rng.standard_t(4, N)
    if dep:   # dependent: s correlated with u0 and heteroskedastic on the atom
        s = 0.5 * np.tanh(u0) + eps * (1.0 + 0.5 * atom)
    else:
        s = eps - eps.mean()  # independent of u0, (sample) mean zero
    return u0, s


def fd(u0, s, w):
    tau = lambda u: k * np.abs(u) + c * u ** 2
    return np.mean(tau(u0 + w * s) - tau(u0)) / w


def M(u0, s):
    nz = u0 != 0
    return (k * np.mean(np.sign(u0) * s * nz) + k * np.mean(np.abs(s) * (~nz))
            + np.mean(2 * c * u0 * s))


print(f"{'p_atom':>6} {'dep':>4} {'twin':>6} {'FD w=1e-3':>10} {'FD w=1e-5':>10} {'M(s)':>9} {'k p mu':>9}")
worst = 0.0
for p_atom in [0.0, 0.1, 0.25, 0.5, 0.9]:
    for dep in (False, True):
        u0, s = make(p_atom, dep)
        st = s * (u0 != 0)
        for name, sig in (("spread", s), ("cond", st)):
            f3, f5, m = fd(u0, sig, 1e-3), fd(u0, sig, 1e-5), M(u0, sig)
            ref = k * p_atom * np.mean(np.abs(sig)) if (name == "spread" and not dep) else np.nan
            worst = max(worst, abs(f5 - m))
            print(f"{p_atom:6.2f} {str(dep):>4} {name:>6} {f3:10.5f} {f5:10.5f} {m:9.5f} {ref:9.5f}")
print("max |FD(1e-5) - M(s)| =", worst)

# required netted kink for spread twins: k_req = gbar / p_atom, versus gross kink gbar
gbar = 0.2
print("\nRequired netted kink against spread twins with g/mu up to gbar=0.2:")
for p_atom in [1.0, 0.5, 0.25, 0.1, 0.01, 0.0]:
    kreq = np.inf if p_atom == 0 else gbar / p_atom
    print(f"  p_atom={p_atom:5.2f}: netted kink >= {kreq:8.3f}   (gross kink >= {gbar})")

# simulate awakening decision for spread twins with ratio r in a grid, fixed k, p_atom
print("\nAwakening of spread twins (g = r*mu) under netted k=0.45:")
for p_atom in [0.0, 0.25, 0.5, 1.0]:
    u0, s = make(p_atom, False)
    mu = np.mean(np.abs(s)); m = fd(u0, s, 1e-5)
    rs = np.array([0.05, 0.1, 0.2, 0.3, 0.4, 0.5])
    awake = rs * mu > m
    print(f"  p_atom={p_atom:4.2f}: netted half-width k*p_atom={k*p_atom:.3f}; awakened ratios:", rs[awake].tolist())
