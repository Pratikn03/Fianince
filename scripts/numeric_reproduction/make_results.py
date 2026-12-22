"""Collect out_*.json, compare with the printed values, write RESULTS.md and results.json."""
import json, os
from decimal import Decimal
H = os.path.dirname(os.path.abspath(__file__)); L = lambda n: json.load(open(os.path.join(H, f'out_{n}.json')))
K, T, HO, G, KU, SM = map(L, ('kyle_tables', 'kyle_tail', 'hermite_operator', 'gaussian_kl', 'closed_loop_kurtosis', 'small_checks'))
rows = []
def cmp(line, item, printed, rec, method, note=''):
    """printed: string as in the paper; verdict by rounding to the printed number of digits."""
    d = Decimal(printed); unit = float(Decimal(1).scaleb(d.as_tuple().exponent)); e = abs(rec-float(d))/unit
    v = 'REPRODUCED' if e <= .505 else 'DIFFERS'
    size = '' if v == 'REPRODUCED' else ('last digit' if e <= 1.5 else 'beyond last digit')
    ex = d.as_tuple().exponent; sci = 'E' in printed.upper()
    rs = f'{rec:.{len(d.as_tuple().digits)+1}e}' if sci else f'{rec:.{max(0, -ex)+2}f}'
    rows.append(dict(line=line, item=item, printed=printed, recomputed=rs, value=rec, difference_in_last_digit_units=round(e, 2), method=method, verdict=v, size=size, note=note))
def raw(line, item, printed, rec, method, verdict, note='', size=''):
    rows.append(dict(line=line, item=item, printed=printed, recomputed=rec, method=method, verdict=verdict, size=size, note=note))
S = 'kyle_solver Newton'; two = lambda N, z: K['two'][f'{N},{z}']; buy = lambda N, z: K['buy'][f'{N},{z}']

# --- perturbation table
P = K['perturbation']; ex = {1: ('-0.874383', '0.000000', '-0.002875', '-0.000001', '9.88E-7'), 2: ('-1.251918', '0.196720', '0.191447', '0.196713', '6.82E-6'),
      3: ('-1.595769', '0.345494', '0.338520', '0.345489', '5.45E-6'), 4: ('-1.929459', '0.463070', '0.454712', '0.463072', '2.18E-6')}
for N, (c, sl, d, r, e) in ex.items():
    t = f'pert. table N={N} two-sided: '; h = HO[f'N={N}']; p = P[f'two {N}']; ln = 4113+N
    cmp(ln, t+'c_1(N)', c, h['c1'], 'Hermite recurrence, 160 digits'); cmp(ln, t+'exact derivative', sl, h['slope'], 'closed form')
    cmp(ln, t+'solver z=0.010', d, p['D010'], S); cmp(ln, t+'Richardson', r, p['richardson'], S); cmp(ln, t+'abs. error', e, abs(p['richardson']-h['slope']), S)
for N, sl, d, r, e in ((1, .5, '0.496142', '0.500844', '8.44E-4'), (2, 1., '0.987544', '0.998352', '1.65E-3')):
    t = f'pert. table N={N} buy-only: '; p = P[f'buy {N}']; ln = 4118+N
    cmp(ln, t+'exact derivative N/2', '%.6f' % sl, N/2, 'closed form'); cmp(ln, t+'solver z=0.010', d, p['D010'], S)
    cmp(ln, t+'Richardson', r, p['richardson'], S); cmp(ln, t+'abs. error', e, abs(p['richardson']-sl), S)
raw('4114-4120', 'pert. table: Max L_inf column, 6 cells', '7.79e-10 to 9.84e-10', 'own residuals %.0e to %.0e' % (min(p['res'] for p in P.values()), max(p['res'] for p in P.values())), S, 'NOT RECOMPUTABLE', 'residual of a solver that is not archived')
cmp(3460, 'derivative at N=3, sqrt(3/8pi)', '0.34549415', HO['N=3']['slope'], 'closed form')
# --- partial dormancy table
for ln, z, a in ((4135, '0.25', ('0.4895', '0.3983', '0.6492', '0.4068')), (4141, '0.5', ('0.4688', '0.3261', '0.5550', '0.3478'))):
    v = K['linear'][z]['smooth']
    for nm, pr, i in zip(('lambda', 'R2', 'E|x|', 'E[Pi]'), a, (0, 2, 3, 4)): cmp(ln, f'dormancy table z={z} N=1 smooth: {nm}', pr, v[i], 'closed form')
for ln, z, a in ((4136, '0.25', ('0.4863', '0.1974', '0.4013', '0.5889', '0.3390')), (4142, '0.5', ('0.4514', '0.3829', '0.3085', '0.4382', '0.2322')), (4147, '1.0', ('0.3478', '0.6827', '0.1587', '0.2395', '0.1083'))):
    for nm, pr, x in zip(('lambda', 'p_dorm', 'R2', 'E|x|', 'E[Pi]'), a, K['linear'][z]['kink']): cmp(ln, f'dormancy table z={z} N=1 linear kink: {nm}', pr, x, 'closed form')
for ln, z, a in ((4138, '0.25', ('0.4956', '0.4348', '0.6913', '0.4303')), (4144, '0.5', ('0.4848', '0.3789', '0.6109', '0.3787')), (4148, '1.0', ('0.4530', '0.2892', '0.4955', '0.3061'))):
    v = K['linear'][z]['netted']
    for nm, pr, i in zip(('lambda', 'R2', 'E|x|', 'E[Pi]'), a, (0, 2, 3, 5)): cmp(ln, f'dormancy table z={z} N=1 firm-netted: {nm}', pr, v[i], 'root of part (C) + quadrature', 'profit is net of the fee increment tau(E|u0+x|-E|u0|); the table does not say so' if i == 5 else '')
for ln, z, a in ((4136, '0.25', ('0.4841', '0.4852', '0.5836', '0.3382')), (4142, '0.5', ('0.4442', '0.4472', '0.4285', '0.2299')), (4147, '1.0', ('0.2267', '0.1442', '0.2235', '0.1034'))):
    o = two(1, z); ks = ('pprime0', 'R2_bayes', 'E_abs_x', 'profit') if z == '1.0' else ('Epp', 'lamOLS', 'E_abs_x', 'profit')
    for k, pr in zip(ks, a): cmp(ln, f'dormancy table z={z} N=1 Bayes NL: {k}', pr, o[k], S)
for ln, z, a in ((4137, '0.25', ('0.4959', '0.4852', '0.1011', '-0.2028')), (4143, '0.5', ('0.4857', '0.4569', '0.1639', '-0.3330'))):
    o = buy(1, z)
    for k, pr in zip(('Epp', 'lamOLS', 'pbar0', 'E_x'), a): cmp(ln, f'dormancy table z={z} N=1 buy-only: {k}', pr, o[k], S)
    cmp(ln, f'dormancy table z={z} N=1 buy-only: upper deadband edge', '%.4f' % (float(a[2])+float(z)), o['pbar0']+float(z), S)
for ln, z, a in ((4139, '0.25', ('0.4917', '0.4808', '0.4939', '0.4837', '0.0203', '0.0478')), (4145, '0.5', ('0.4689', '0.4718', '0.4753', '0.4804', '-0.0025', '0.0388'))):
    b = {2: 2**.5/3, 3: 3**.5/4}
    for (N, k), pr in zip(((2, 'Epp'), (3, 'Epp'), (2, 'lamOLS'), (3, 'lamOLS')), a): cmp(ln, f'dormancy table z={z} N={N} Bayes NL: {k}', pr, two(N, z)[k], S)
    for N, pr in ((2, a[4]), (3, a[5])): cmp(ln, f'dormancy table z={z} N={N} Bayes NL: Delta E[p\']', pr, two(N, z)['Epp']-b[N], S)
# --- theorem (B), (D) text
cmp(3380, '(B) max (N-1)x\'pbar\' N=2', '0.3618', max(two(2, z)['max_slope_(N-1)x_pbarprime'] for z in ('0.25', '0.5')), S, '%.4f if v is restricted to v<=6; v range not stated; rises to %.2f at z=1' % (two(2, '0.5')['same_for_v_up_to_6'], two(2, '1.0')['max_slope_(N-1)x_pbarprime']))
cmp(3380, '(B) max (N-1)x\'pbar\' N=3', '0.5360', max(two(3, z)['max_slope_(N-1)x_pbarprime'] for z in ('0.25', '0.5')), S, '%.4f if v is restricted to v<=6; rises to %.2f at z=1' % (two(3, '0.5')['same_for_v_up_to_6'], two(3, '1.0')['max_slope_(N-1)x_pbarprime']))
raw(3380, '(B) min Delta x', '8.05e-4', 'positive at every own node; size depends on the grid', S, 'NOT RECOMPUTABLE', 'grid spacing not stated')
raw(3380, '(B) solver bound L_inf', '1.18e-6 (also l.4128)', 'own residual <= 3e-13', S, 'NOT RECOMPUTABLE', 'residual of a solver that is not archived')
raw(3380, '(B) C(x)=x E p(x+u) strictly convex for z<=1.5, "checked numerically"', 'convex', "C''(10.20) = %.4f at z=1" % T['concavity']['1,1.0,smax=11']['at_10_20'], 'kyle_tail', 'DIFFERS', "contradicts l.4327 of the same paper: C''<0 near x=10.2 at z=1; it is convex on the orders submitted for |v|<=8", 'beyond last digit')
for z, a in (('0.1', ('0.0458', '-0.0915')), ('0.25', ('0.1011', '-0.2028')), ('0.5', ('0.1639', '-0.3330'))):
    cmp(3382, f'(D) z={z}: pbar(0)', a[0], buy(1, z)['pbar0'], S); cmp(3382, f'(D) z={z}: E[x]', a[1], buy(1, z)['E_x'], S)
raw(3382, '(D) solver bound L_inf', '9e-8', 'own residual <= 6e-14', S, 'NOT RECOMPUTABLE', 'residual of a solver that is not archived; the printed pbar(0), E[x] are off by up to 6e-4')
# --- operator norms and Hermite values
for N, a, b in ((1, '2.0201', '1.2373'), (2, '3.0000', '1.5856'), (3, '4.0169', '1.8730'), (4, '5.0598', '2.1225')):
    cmp(3398, f'||(I+L)^-1||_op N={N}', a, HO[f'N={N}']['inv_op'], 'SVD, 400 modes'); cmp(3398, f'||L||_HS N={N}', b, HO[f'N={N}']['HS'], 'closed series')
mr = max(T['small_z_residual'].values())
raw(3420, 'max FOC residual, z in 1e-4..5e-2', '1e-12', 'own max %.1e' % mr, S, 'REPRODUCED', 'as a bound')
for N, i, pr in ((1, 0, '-5.347'), (1, 1, '7.248'), (2, 0, '-9.077'), (2, 1, '12.423')): cmp(4287, f'gamma_2 N={N} {"real" if i == 0 else "imaginary"} part', pr, HO[f'gamma2_N{N}'][i], 'Newton root, 30 digits')
c = T['concavity']; mn = lambda k, i: c[k]['minima_X_up_to_order_max_and_beyond'][i]; TL = 'kyle_tail, globally optimal branch'
cmp(4327, "2p'+Xp'' at X=10.20, (1,1.0)", '-2.2965', c['1,1.0,smax=11']['at_10_20'], TL); cmp(4327, 'marginal revenue at X=9, (1,1.0)', '13.919', c['1,1.0,smax=13']['MR_plus_z'][0], TL)
cmp(4327, 'marginal revenue at X=13, (1,1.0)', '9.438', c['1,1.0,smax=13']['MR_plus_z'][1], TL, '9.438 appears only with cutoff s_max=9 or on the non-monotone FOC branch; so not invariant to the cutoff')
cmp(4327, "min of 2p'+Xp'' (1,0.5)", '-6.77', mn('1,0.5,smax=15', 1)[1], TL, 'at X=15.63; location not printed; l.4414 prints -11.08 for the same pair')
cmp(4327, "min of 2p'+Xp'' (2,1.0)", '-4.64', mn('2,1.0,smax=13', 1)[1], TL, 'at X=13.85'); cmp(4327, "min of 2p'+Xp'' (3,1.0)", '-0.80', mn('3,1.0,smax=13', 0)[1], TL, 'at X=13.10')
for s, pr in (('12', '-3.5058'), ('18', '17.8471'), ('20', '43.9258')): cmp(4328, f'w_1({s}), N=1', pr, HO['N=1']['w1'][s], 'Hermite series, 160 digits')
raw(4328, '|w_1(s)+1|/s^5.347', '4.5e-6', '%.2e, %.2e, %.2e at s=12, 18, 20; oscillates, max %.2e on [12,30]' % (HO['ratio_s12'], HO['ratio_s18'], HO['ratio_s20'], HO['ratio_grid_max_12_to_30']), 'Hermite series', 'DIFFERS', 'order of magnitude right, but the ratio is not a constant', 'beyond last digit')
raw(4328, '1-D Gauss-Hermite cross-check residual', '1e-14', 'not run', '-', 'NOT RECOMPUTABLE', 'cross-check integral and node count not stated')
for N, pr in ((1, '44.49'), (2, '-22.36'), (3, '-1.10')): cmp(4378, f"X pbar_1''(25) N={N}", pr, HO[f'N={N}']['X_pbar1pp_25'], 'Hermite series, 160 digits')
cmp(4409, 'envelope constant', '3.4523', SM['envelope_constant']['at_a_0_390'], '1-D minimization'); cmp(4412, 'lim p_mu_n(0.5)', '0.2200', SM['weak_star']['lim_p_mu_n'], 'closed form, v ~ N(0,1) truncated to [-1,1]'); cmp(4412, 'p_mu(0.5)', '0.2682', SM['weak_star']['p_mu'], 'closed form'); cmp(4412, 'conditional variance gap', '0.5', SM['weak_star']['variance_gap'], 'closed form')
raw(4414, 'max FOC residual, z in [0.005,1]', '9.93e-13', 'own max %.1e' % max(v[2] for v in T['envelope'].values()), S, 'REPRODUCED', 'as a bound'); raw(4414, 'max deviation gain, v in [0,7]', '8.88e-15', 'own max %.1e' % T['max_deviation_gain'], S, 'REPRODUCED', 'as a bound; grid of deviations')
cmp(4414, "min 2p'+Xp'' (1,0.5)", '-11.08', mn('1,0.5,smax=15', 1)[1], TL, 'at X=15.63'); cmp(4414, "min 2p'+Xp'' (2,0.5)", '-6.25', mn('2,0.5,smax=15', 1)[1], TL, 'at X=18.37'); cmp(4414, "min 2p'+Xp'' (3,1.0)", '-7.46', mn('3,1.0,smax=13', 1)[1], TL, 'second minimum, X=17.93')
cmp(4414, 'x_z(10.738)-v, N=1 z=0.5', '0.9238', T['domination']['z=0.5,smax=13']['x_minus_v_at_10_738'], TL, 'same for cutoffs 11, 13, 15'); cmp(4414, 'x_z(10.738)-v, N=1 z=0.2', '0.0162', T['domination']['z=0.2,smax=13']['x_minus_v_at_10_738'], TL)
oj = T['envelope_at_jump_N1_z0.5']['18']
raw(4414, 'sup_{v>0}|x_z-x_0|/(z(1+v)) = 1/(sqrt N (1+z))', 'equality', 'holds on v<=7 for 15 (N,z) pairs; ratio %.4f > %.4f just above v=%.2f at N=1, z=0.5' % (oj['ratio'], oj['claimed_sup'], oj['jump_at_v']), TL, 'DIFFERS', 'the equilibrium order jumps there; true only on the range checked', 'beyond last digit')
raw(4414, 'idiosyncratic-signal residual and O(sigma_eta^2) convergence (N=2,z=0.2)', '8.66e-10', 'not run', '-', 'NOT RECOMPUTABLE', 'sigma_eta values, grid and error norm not stated')
cr = T['C_R']
for N, pr in ((1, '1.02656'), (2, '0.96475')): raw(4460, f'C_R at R=6, N={N}', pr, ', '.join('%.5f (z=%s)' % (cr[f'{N},R=6'][z], z) for z in ('0.0001', '0.001', '0.0032', '0.0044', '0.01'))+'; limit ||x_1|| = %.5f' % HO[f'N={N}']['x1_L2'], S, 'NOT RECOMPUTABLE', 'z not stated; no single z gives both printed values (N=1 needs z near 0.0032, N=2 near 0.0044)')
raw(4461, 'z=0 stress tests', '27/27', 'own set of 9 starts x N=1,2,3: %d/27 return to x_0' % sum(r[3] < 1e-5 for r in T['stress']), 'fixed-point iteration', 'NOT RECOMPUTABLE', 'the 27 starting strategies are not listed; an own set agrees with the claim')
# --- KL block
for z, a in (('0.5', '0.9970'), ('1.0', '0.9959'), ('2.0', '0.9937'), ('3.0', '0.9913')): cmp(3284, f'I(z)/(2 sf(z)) z={z}', a, G['sandwich'][z]['ratio'], '2-D quadrature')
cmp(3284, 'I(3)/Mills LB', '1.0064', G['sandwich']['3.0']['I_over_MillsLB'], '2-D quadrature', 'at z=4, 5 the ratio is %.4f, %.4f, below 1 (allowed by the (1+o(1)) in (b))' % (G['sandwich']['4.0']['I_over_MillsLB'], G['sandwich']['5.0']['I_over_MillsLB']))
sl = G['sandwich']; f = lambda k: ', '.join('%.3f' % sl[z][k] for z in ('1.0', '2.0', '3.0', '4.0', '5.0'))
raw(3284, 'ln I(z)/(-z^2/2) decreases to 1, z=1..5', 'monotone', f('lnI'), '2-D quadrature', 'REPRODUCED'); raw(3284, 'ln UB/(-z^2/2) converges monotonically to 1', 'monotone', 'leading term of (a): '+f('lnUB_leading_term')+'; full bound (a) at delta=0.01: '+f('lnUB_theorem'), 'closed form', 'NOT RECOMPUTABLE', 'UB is not defined; true for the leading term, false for the full bound (a), whose cubic remainder dominates')
M = G['marginal']; r1 = [M[f'k=0.1,z1={z}']['LB_over_KL']*100 for z in ('0.5', '1.0', '2.0', '3.0', '4.0')]; r5 = [M[f'k=0.5,z1={z}']['LB_over_KL']*100 for z in ('0.5', '1.0', '2.0', '3.0', '4.0')]; m = M['k=0.1,z1=3.0']; Q = '40-digit quadrature, bound maximized over lambda_0'
cmp(3329, 'share captured, kappa=0.1, minimum (%)', '99.44', min(r1), Q, 'lambda_0 not stated'); cmp(3329, 'share captured, kappa=0.1, maximum (%)', '99.98', max(r1), Q); cmp(3329, 'share captured, kappa=0.5, minimum (%)', '80.7', min(r5), Q); cmp(3329, 'share captured, kappa=0.5, maximum (%)', '89.5', max(r5), Q)
cmp(3329, 'd_cond at z1=3', '8.14E-6', m['cond_synchronous'], Q); cmp(3329, 'marginal KL at z1=3', '6.622E-11', m['KL'], Q); cmp(3329, 'lower bound at z1=3', '6.621E-11', m['LB'], Q); cmp(3329, 'KL / (dv^2/4) at z1=3', '1.0001', 1/m['dv2_over_KL'], Q)
b = G['pool']
for z, pr, am in (('1.0', '0.315', '3.2'), ('2.0', '0.045', '22')): cmp(3984, f'pooled KL ratio at theta={z} sigma_max', pr, b[z]['ratio_equal_sd'], '2-D quadrature replaces the missing Monte Carlo script'); cmp(3984, f'sample-size factor at theta={z} sigma_max', am, b[z]['inv'], '2-D quadrature')
raw(3984, 'E[Z S(Z)] = 2 s^2 sf(theta/s)', 'identity', 'agrees to 1e-14 at 3 parameter pairs', 'quadrature', 'REPRODUCED'); w = G['witness']
raw('1332, 3359', 't_6 / MA(1) rational witness', '3/2, 27/2, 27/20000, 21/16, -1/8, 1, 437/256', ', '.join(w[k] for k in ('var', 'M4', 'tail', 'g0', 'g1', 'sF', 'det')), 'exact fractions', 'REPRODUCED')
ku = [(n, max(v['excess_kurtosis'] for v in d.values()), min(v['excess_kurtosis'] for v in d.values())) for n, d in KU.items()]
raw(3251, 'closed-loop excess kurtosis up to 0.630; 3.7-7.7x Gaussian density at 4 sigma', '0.630; 3.7-7.7', '; '.join('%s: %.3f to %.3f' % (n, b_, a_) for n, a_, b_ in ku), 'Monte Carlo, 20000 paths x 1000 dates', 'NOT RECOMPUTABLE', 'a, kappa, w, r, seed and sample size not stated. "Strictly leptokurtic" is not general: with contrarian weights (allowed by the theorem) the sign is negative, and with momentum it is zero within error once theta is large relative to SD(Q)')
# --- untraced checks
raw(2946, '60-day demeaning persistence', '118/121 = 0.975', SM['demeaning']['previous_60_excluding_today'], 'exact fractions, no data', 'REPRODUCED', 'lag-1 autocorrelation of a random walk minus the mean of its previous 60 values, 2(L-1)/(2L+1); including today gives 116/119')
A = 'archived script rerun, exit 0'
cmp(1667, 'conditioning twin D+Pi', '0.05', SM['conditioning_twin_D+Pi'], 'exact'); raw(1667, 'finite-difference agreement', '3.0e-5', '2.99e-5', A+' (check_C_atom.py)', 'REPRODUCED')
raw(2243, 'variance at 50/90/99/99.9% of c*', '1.485, 3.899, 31.17, 303.9', '1.485, 3.899, 31.169, 303.896', A+' (check_dynamic.py)', 'REPRODUCED', 'also the 400 configurations and the 200 draws at 1e-9')
raw(2493, 'static numbers; the breach table above; activation numbers below', '1.77/3.39/5.18, 2.43/5.32/9.29', 'identical', A+' (check_dynamic.py)', 'REPRODUCED'); raw(2612, 'lambda grids and 1.64, 1.05', 'as stated', '1.6438, 1.0465; all grid checks pass', A+' (check_dynamic.py)', 'REPRODUCED')

# exact replacement text for DIFFERS, wording for NOT RECOMPUTABLE
FIX = [
 ('DIFFERS', '4137', 'row z=0.25 buy-only', r'0.25 & $N=1$ Buy-Only FTT ($z x_+$, Bayes NL) & 0.4959 & $[+0.1008, +0.3508]$ & $\lambda_{\mathrm{OLS}}=0.4962$ & $\bar{p}(0)=+0.1008$ & $\E[x]=-0.2022$ \\'),
 ('DIFFERS', '4143', 'row z=0.50 buy-only', r'0.50 & $N=1$ Buy-Only FTT ($z x_+$, Bayes NL) & 0.4857 & $[+0.1640, +0.6640]$ & $\lambda_{\mathrm{OLS}}=0.4869$ & $\bar{p}(0)=+0.1640$ & $\E[x]=-0.3333$ \\'),
 ('DIFFERS', '4147', 'E|x| Bayes NL at z=1', r'`0.2395 / 0.2235` -> `0.2395 / 0.2236`'),
 ('DIFFERS', '3382', 'part (D)', r'($\bar{p}(0) = +0.0459, +0.1008, +0.1640$ and $\E[x] = -0.0917, -0.2022, -0.3333$ at $z = 0.10, 0.25, 0.50$, first-order-condition residual below $10^{-12}$)'),
 ('DIFFERS', '4114-4120', 'solver, Richardson, error and residual columns', None),
 ('DIFFERS', '3380', 'convexity of C', r'whenever $C(x):=x\E[p(x+u)]$ is strictly convex (which holds numerically on the orders submitted for $|v|\le 8$ at $z\le 1$, but fails for very large orders, e.g.\ near $x=10.2$ at $z=1$; see Proposition~\ref{prop:direct_l2_expansion}(iii)(b))'),
 ('DIFFERS', '3380', 'slope condition', r'with $\max(N-1)x^\prime\bar{p}^\prime_N \le 0.3619$ for $N=2$ and $\le 0.5361$ for $N=3$ over $|v|\le 6$ at $z\in\{0.25,0.50\}$'),
 ('DIFFERS', '4327', 'part (b)', r"$2\bar{p}_z'(X)+X\bar{p}_z''(X) = -2.296$ at $X=10.20$ for $(N,z)=(1,1.0)$ (where marginal revenue folds down from $13.919$ at $X=9.0$ to $10.091$ at $X=13.0$), $-11.04$ at $X=15.63$ for $(1,0.5)$, $-4.63$ at $X=13.85$ for $(2,1.0)$, and $-0.80$ at $X=13.10$ for $(3,1.0)$ [replace 'invariant across truncation cutoffs s_max in {11,18,25}' by 'stable across truncation cutoffs $s_{\max}\in\{13,15,18\}$ on the globally optimal branch']"),
 ('DIFFERS', '4328', 'ratio', r'with $|w_1(s)+1|/s^{5.347}$ oscillating and at most $5.4\times 10^{-6}$ on $[12,30]$'),
 ('DIFFERS', '4414', 'part (iv)(b)', r"($2\bar{p}_z'+X\bar{p}_z''=-11.04$ at $(1,0.5)$, $X=15.63$; $-6.60$ at $(2,0.5)$, $X=18.37$; $-7.07$ at $(3,1.0)$, $X=17.93$); ($x_z(10.738)-v=+0.9602$ at $N=1,z=0.5$ and $+0.0162$ at $N=1,z=0.2$); confirm on $0<v\le 7$ the scaled envelope $\sup_{0<v\le 7}|x_z(v)-x_0(v)|/(z(1+v))=1/(\sqrt{N}(1+z))$"),
 ('DIFFERS', '3329', 'share captured', r'captures $99.48\%$--$99.98\%$ [and add: with $\lambda_0$ chosen to maximize the bound]'),
 ('NOT RECOMPUTABLE', '3380, 3382, 4128, 4107, 4114-4120', 'solver residual figures and min Delta x', r'drop `$\min\Delta x \ge 8.05\times 10^{-4} > 0$` (write "$x$ is strictly increasing on the solver grid") and state one bound for the archived solver: "first-order-condition residual below $10^{-11}$ (scripts/numeric_reproduction/kyle_solver.py)"; replace "continuous Brent" by "Newton collocation"'),
 ('NOT RECOMPUTABLE', '4328', 'Gauss-Hermite residual', 'drop "cross-checked against 1D Gauss--Hermite integral residuals (<= 1e-14)"'),
 ('NOT RECOMPUTABLE', '4414', 'idiosyncratic signals', 'drop the clause from "and verify O(sigma_eta^2) convergence" to "8.66e-10", or archive the code'),
 ('NOT RECOMPUTABLE', '4460', 'C_R', r'(numerically, at $z=0.001$ the $R$-truncated constants $C_R=\|x_{z,R}-x_{0,R}\|_{L^2(\gamma_R)}/z$ settle at $1.0281$ ($N=1$) and $0.9686$ ($N=2$) by $R=6$)'),
 ('NOT RECOMPUTABLE', '4461', '27/27', r'$27/27$ fixed-point runs from nine nonlinear odd monotone starting strategies, for each $N\in\{1,2,3\}$, return to $x_0$ (scripts/numeric\_reproduction/kyle\_tail.py)'),
 ('NOT RECOMPUTABLE', '3284', 'UB', r'define it: "and the leading term $\Lambda(z,\rho)$ of the upper bound satisfies $\ln\Lambda/(-z^2/2)\downarrow 1$"; the full right side of (a) at $\delta_Q=0.01$ does not'),
 ('NOT RECOMPUTABLE', '3251', 'kurtosis', r'replace the Monte Carlo clause by: "In the closed-loop nonlinear-AR economy ($\kappa>0$) $Q_t^{(1)}$ is in general not Gaussian: in simulations with one momentum group ($a=0.2$, $\kappa=1$, $w=0.35$, $r=0.5$, $\sigma=1$) its excess kurtosis is $+0.72$ at $\theta=0.5$ and $+0.11$ at $\theta=1$, and with the contrarian weight $w=-0.35$ it is $-0.09$ at $\theta=0.5$"'),
]
cols = [(N, 'two') for N in (1, 2, 3, 4)]+[(N, 'buy') for N in (1, 2)]; tx = []
for N, kd in cols:
    p = P[f'{kd} {N}']; exv = HO[f'N={N}']['slope'] if kd == 'two' else N/2; er = abs(p['richardson']-exv); m_, x_ = ('%.2e' % er).split('e')
    tx.append(f"N={N} {'two-sided' if kd == 'two' else 'buy-only'}: ${p['D010']:+.6f}$ & ${p['richardson']:+.6f}$ & ${m_}\\times 10^{{{int(x_)}}}$ & $<10^{{-11}}$")
FIX = [(a, b, c_, d if d is not None else ' ; '.join(tx)) for a, b, c_, d in FIX]
cnt = {v: sum(r['verdict'] == v for r in rows) for v in ('REPRODUCED', 'DIFFERS', 'NOT RECOMPUTABLE')}; cnt['DIFFERS, last digit only'] = sum(r['size'] == 'last digit' for r in rows)
json.dump(dict(counts=cnt, rows=rows, replacements=[dict(zip(('verdict', 'line', 'item', 'text'), f)) for f in FIX]), open(os.path.join(H, 'results.json'), 'w'), indent=1)
esc = lambda s: str(s).replace('|', '\\|')
o = ['# Recomputation of printed numerical values', '', 'Line numbers refer to `Paper1_Elevated_Adaptive_AI_Online_Supplement.tex` as of commit 72a2854b. The paper files were not edited.', '',
 f"**Counts:** {cnt['REPRODUCED']} reproduced, {cnt['DIFFERS']} differ (of these {cnt['DIFFERS, last digit only']} only in the last printed digit), {cnt['NOT RECOMPUTABLE']} not recomputable from the text.", '',
 'A value is REPRODUCED when the recomputed number rounds to the printed one. "Off by" is the difference in units of the last printed digit.', '',
 '## How the Kyle-Nash values were checked', '',
 '`kyle_solver.py` solves the first-order condition by Newton collocation on Gauss-Legendre panels, prior truncated at |v| <= 8 (the paper\'s value). Residuals are below 1e-11.',
 'Finer nodes, a finer price grid and truncation at 9 change no reported moment by more than %.0e. Adaptive quadrature of Bayes\' rule and of the first-order condition, coded separately, gives residuals of at most %.0e.' % (max(v['refinement_change'] for d in (K['two'], K['buy']) for v in d.values()), max(K['independent_FOC_residual'].values())),
 'Buy-only z = 0.25, 0.50: these two rows of the table and part (D) are inconsistent with the exact slope N/2 at small z in the paper\'s own solver (Richardson 0.500844), and consistent with it here (0.499963).',
 'Tail values (orders above about 9) use the globally optimal branch, because the first-order condition has several roots there. In some runs with cutoffs 13 to 18, nodes next to the jump keep switching side; the values used are equal to the printed precision across cutoffs.', '',
 '## Table', '', '| Line | Value | Printed | Recomputed | Off by | Method | Verdict | Note |', '|---|---|---|---|---|---|---|---|']
for r in rows: o.append('| '+' | '.join(esc(x) for x in (r['line'], r['item'], r['printed'], r['recomputed'], r.get('difference_in_last_digit_units', '-'), r['method'], r['verdict']+(f" ({r['size']})" if r['size'] else ''), r['note']))+' |')
o += ['', '## Replacement text (DIFFERS) and minimal honest wording (NOT RECOMPUTABLE)', '']
for a, b_, c_, d in FIX: o += [f'- **{a}, l. {b_}, {c_}**', '', '  ```', '  '+d.replace(' ; ', '\n  '), '  ```', '']
o += ['## Scripts', '', '| Script | Values | Run time |', '|---|---|---|', '| kyle_solver.py, kyle_tables.py | both Kyle tables, theorem (B), (D) | 12 s |', '| kyle_tail.py | large orders, envelope, C_R, stress tests | 3 min (background) |', '| hermite_operator.py | norms, c_1, roots, w_1, price-space tail | 2 s |', '| gaussian_kl.py | l. 3284, 3329, 3984, 3359 | 10 s |', '| closed_loop_kurtosis.py | l. 3251 | 16 s |', '| small_checks.py | l. 1667, 2243, 2493, 2612, 2946, 4409-4412 | 12 s |', '| make_results.py | this file and results.json | 1 s |', '',
 'Run each with `v38_empirical_staging/.venv/bin/python -I scripts/numeric_reproduction/<name>`; `make_results.py` last. `verify_kinked_level2_bridge.py` does not exist; `gaussian_kl.py` covers what the paper attributes to it at l. 3984 and l. 1332, but l. 1331 (the Level-2 barrier row) also cites it and is not covered.', '']
open(os.path.join(H, 'RESULTS.md'), 'w').write('\n'.join(o)); print(cnt)
for r in rows:
    if r['verdict'] != 'REPRODUCED': print(r['line'], '|', r['item'], '|', r['printed'], '|', r['recomputed'], '|', r['verdict'], r['size'])
