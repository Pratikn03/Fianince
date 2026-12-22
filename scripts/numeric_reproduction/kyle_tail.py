"""Large-order (tail) values: prop:direct_l2_expansion(iii)(b) (Supp. l.4327), thm:all_n_existence_and_z0_limit(iv)(b)
(l.4424 ff.), (B)'s strict-monotonicity numbers, truncated constants C_R (l.4460), z->0 residuals (l.3415).

Where marginal revenue m(X) = pbar(X) + (X/N) pbar'(X) folds, the FOC has several roots. The equilibrium of
thm:all_n(i) takes the global maximizer of Phi_N, i.e. the root chosen here by maximizing sX - int_0^X m."""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kyle_solver import *
from kyle_solver import _finish
OUT = {}

def solve_global(N, z, smax, h=.05, width=.25, m=12, itmax=160, tol=1e-11):
    """Damped fixed-point iteration on the globally optimal order schedule, s = v - z in [0, smax].
    Nodes next to a jump may keep switching side; they carry mass < 1e-20, so the last iterate is returned
    together with the change on the nodes outside a window of width 1 around the largest jump."""
    s, ws = panels(0, smax, width, m)
    vi, wi = panels(-z, z, width, m); vp = z+s
    v = np.concatenate([-vp[::-1], vi, vp]); w = np.concatenate([ws[::-1], wi, ws])
    full = lambda q: np.concatenate([-q[::-1], np.zeros(len(vi)), q])
    dX = .02; X = np.arange(0, 1.7*np.sqrt(N)*smax, dX); M = int((X[-1]+9.5)/h)+1; yy = np.arange(-M, M+1)*h
    DD = yy[None, :]-X[:, None]; K = phi(DD)*h; KD = K*DD
    q = np.sqrt(N)*s
    for it in range(itmax):
        p, _, _ = posterior(yy, v, w, full(q))
        mr = K@p+X/N*(KD@p); C = np.concatenate([[0], np.cumsum((mr[1:]+mr[:-1])/2)*dX])
        x = X[np.argmax(s[:, None]*X[None, :]-C[None, :], axis=1)]
        for _ in range(5):                                                 # polish inside the chosen basin
            b0, b1, b2, _, _ = smooth(x, yy, p, h); x = x-np.clip((b0+x/N*b1-s)/(b1*(1+1/N)+x/N*b2), -dX, dX)
        j = int(np.argmax(np.diff(x))); far = np.abs(s-s[j]) > .5 if x[j+1]-x[j] > .5 else np.ones(len(s), bool)
        r = float(np.abs(x-q)[far].max())
        if r < tol: break
        q = q+.7*(x-q)
    o = _finish(v, w, full(q), N, z, h, False, r, z); o.s, o.q, o.it = s, q, it
    p, _, _ = posterior(yy, v, w, full(q)); o.Xmax = float(X[-1]); o.long = lambda X: smooth(np.atleast_1d(np.asarray(X, float)), yy, p, h)[:3]
    return o

if __name__ == '__main__':
    conc = {}
    for N, z in ((1, 1.), (1, .5), (2, 1.), (2, .5), (3, 1.)):
        for S in (9, 11, 13, 15, 18):
            o = solve_global(N, z, S); X = np.arange(0, min(o.Xmax, 30), .01); b0, b1, b2 = o.long(X); c = 2*b1+X*b2
            lm = [k for k in range(1, len(X)-1) if c[k] < c[k-1] and c[k] <= c[k+1] and c[k] < .3]
            j = np.argmax(np.diff(o.q))
            conc[f'{N},{z},smax={S}'] = dict(fixed_point_change=o.res, iterations=o.it, order_max=float(o.q.max()),
                minima_X_up_to_order_max_and_beyond=[[round(float(X[k]), 2), round(float(c[k]), 4)] for k in lm],
                largest_jump=[float(o.s[j]+z), float(o.q[j]), float(o.q[j+1])],
                at_10_20=float((lambda t: 2*t[1]+10.2*t[2])(o.long(10.2))[0]), MR_plus_z=[float((lambda t, x: t[0]+x/N*t[1])(o.long(x), x)[0])+z for x in (9., 13.)])
            print(N, z, S, conc[f'{N},{z},smax={S}'], flush=True)
    OUT['concavity'] = conc
    # pointwise domination: solve m(X) = v - z at v = 10.738 on the branch chosen by Phi_N
    dom = {}
    for z in (.5, .2):
        for S in (11, 13, 15):
            o = solve_global(1, z, S); s0 = 10.738-z
            X = np.arange(0, 1.6*S, .001); t = o.long(X); mr = t[0]+X*t[1]; C = np.concatenate([[0], np.cumsum((mr[1:]+mr[:-1])/2)*.001])
            x = X[[np.argmax(s0*X-C)]]
            for _ in range(6): t = o.long(x); x = x-(t[0]+x*t[1]-s0)/(2*t[1]+x*t[2])
            dom[f'z={z},smax={S}'] = dict(x_minus_v_at_10_738=float(x[0]-10.738), change=o.res)
    OUT['domination'] = dom; print(dom, flush=True)
    # envelope beyond v = 7: value on the upper side of the equal-area jump
    ob = {}
    for S in (18, 20):
        o = solve_global(1, .5, S); X = np.arange(9, 28, .0005); t = o.long(X); mr = t[0]+X*t[1]; C = np.concatenate([[0], np.cumsum((mr[1:]+mr[:-1])/2)*.0005])
        lo, hi = 16.0, 16.5
        for _ in range(50):
            mid = (lo+hi)/2; big = X[np.argmax(mid*X-C)] > 18; lo, hi = (lo, mid) if big else (mid, hi)
        xu = X[np.argmax(hi*X-C)]; ob[S] = dict(jump_at_v=hi+.5, order_above=float(xu), ratio=float((xu-hi-.5)/(.5*(1.5+hi))), claimed_sup=1/1.5, change=o.res)
    OUT['envelope_at_jump_N1_z0.5'] = ob; print(ob, flush=True)
    env = {}; gain = 0.
    for N in (1, 2, 3):
        for z in (.005, .05, .2, .5, 1.):
            o = solve_two(N, z, vmax=8.0); vv = np.linspace(1e-6, 7, 7001)
            xz = np.where(vv <= z, 0, np.interp(vv-z, np.append(0, o.s), np.append(0, o.q)))/N
            env[f'{N},{z}'] = [float((np.abs(xz-vv/np.sqrt(N))/(z*(1+vv))).max()), 1/(np.sqrt(N)*(1+z)), o.res]
            for k in range(0, len(o.s), 6):             # global deviation check against rivals' equilibrium play
                if o.s[k]+z > 7: break
                xs = o.q[k]/N; t = np.linspace(-3, xs+4, 1401); pay = lambda t: t*(o.s[k]+z-o.pbar(t+(N-1)*xs)[0])-z*np.abs(t)
                gain = max(gain, float(pay(t).max()-pay(np.array([xs]))[0]))
    OUT['envelope'] = env; OUT['max_deviation_gain'] = gain; print(env, gain, flush=True)
    # truncated-prior constants C_R = ||x_{z,R}-x_{0,R}||_{L2(gamma_R)} / z
    CR = {}
    for N in (1, 2):
        for R in (3, 4, 5, 6):
            row = {}
            for z in (1e-4, .001, .0032, .0044, .01):
                # common nodes: panels on [-z,z] and [z,R]; the z=0 strategy is evaluated there by its own FOC
                a = solve_two(N, z, vmax=R); b = solve_two(N, 0., vmax=R); q = a.v*np.sqrt(N)
                for _ in range(30): b0, b1, b2 = b.pbar(q); q = q-(b0+q/N*b1-a.v)/(b1*(1+1/N)+q/N*b2)
                row[z] = float(np.sqrt((a.W*((a.Q-q)/N)**2).sum())/z)
            CR[f'{N},R={R}'] = row
    OUT['C_R'] = CR; print(CR, flush=True)
    # small-z residual and the O(z^2) claim for w_z - z w_1 is covered by residuals below
    OUT['small_z_residual'] = {f'{N},{z}': solve_two(N, z).res for N in (1, 2, 3) for z in (1e-4, 1e-3, 1e-2, 5e-2)}
    # z = 0 stress tests: nonlinear odd monotone starts, z = 0, fixed-point iteration
    st = []
    for N in (1, 2, 3):
        for name, f in (('0.3v', lambda v: .3*v), ('2v', lambda v: 2*v), ('tanh', np.tanh), ('3tanh2v', lambda v: 3*np.tanh(2*v)), ('v^3/6', lambda v: v**3/6), ('v+v^3/20', lambda v: v+v**3/20),
                        ('sqrt', np.sqrt), ('steps', lambda v: np.floor(2*v)/2+.01*v), ('sinh/2', lambda v: np.sinh(v)/2)):
            s, ws = panels(0, 6, .5, 12); v = np.concatenate([-s[::-1], s]); w = np.concatenate([ws[::-1], ws]); q = np.sqrt(N)*f(s)
            for it in range(400):
                Q = np.concatenate([-q[::-1], q]); y = ygrid(max(q.max(), 14*np.sqrt(N)), .05); p, _, _ = posterior(y, v, w, Q)
                X = np.arange(0, 12*np.sqrt(N), .02); b0, b1, b2, _, _ = smooth(X, y, p, .05); mr = b0+X/N*b1; C = np.concatenate([[0], np.cumsum((mr[1:]+mr[:-1])/2)*.02])
                x = X[np.argmax(s[:, None]*X-C, axis=1)]
                for _ in range(4): b0, b1, b2, _, _ = smooth(x, y, p, .05); x = x-np.clip((b0+x/N*b1-s)/(b1*(1+1/N)+x/N*b2), -.02, .02)
                d = np.abs(x-q)[s < 3].max(); q = q+.7*(x-q)
                if d < 1e-10: break
            st.append([N, name, it, float(np.abs(q-np.sqrt(N)*s)[s < 3].max())])
    OUT['stress'] = st; print(st)
    json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out_kyle_tail.json'), 'w'), indent=1, default=float)
