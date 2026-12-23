// Second, separately written rigorous check of the contact inequalities (V4) and (V5) of the Technical Appendix,
// sec. kyle_middle (uniqueness without a fee, N >= 1151).  It is a test of the result of verify.cpp, not a part of the proof.
// usage: contact2 params.txt threads all     (the only run that can print ALL PROVED; it writes c_values.txt to the
//        current directory).  Other modes (cell, J0, mu0, c, large, LJ0, Lmu0, Lc) are partial or damaged runs for tests.
// By hand, not in this program: the lemmas, and the step from kappa = 2 to kappa > 2 in (V5).
// Method: for each u-cell [ua,ub] of width h one number c; p=u-c; first-order mean-value form in u about the midpoint;
// second-order Taylor form in x on cells of width h about the midpoint, with exact moments of x phi(x); left control by an upper sum.
#include "iv.h"
#include <atomic>
#include <string>
#include <thread>
#include <vector>
using std::vector;
struct Par { D km, kp; D mu0, J0; iv K, iA, eta; D U0; bool large; int m; };  // km<=kappa<=kp
struct Out { bool ok; std::string why; D hz, h0, crude, tail, minN; vector<D> c; int cells; D cmaxmup; };
static D CFAC = 1;
static iv Eabs(iv X, iv ew, iv ep) { return iv(.5) * sqr(X) * hull(ew, ep); }  // E_p(w), X=w-p: int s e^{-mu(p+s)}, exponent factor between ew and ep
// upper bound of int_{17}^inf x phi(x) (w+pm)^2/2 e^{Q} dx, Q=mu w = al+be x+ga x^2, nonneg. coefficients
// The bound E_p(w_-) <= (|w_-|+|p|)^2/2 e^{mu|w_-|} behind this is valid for w_- < p.  For p < w_- <= 0 it can fail, but
// then E_p(w_+) >= E_p(0) >= E_p(w_-), the bracket is nonnegative and nothing is lost; so the tail bound holds in all cases.
static iv tail17(iv al, iv be, iv ga, iv mu, iv pm) {
  iv X(17), Q = al + be * X + ga * sqr(X), w = Q / mu;
  // log-derivative: 1/x + 2w'/(w+pm) - x + Q' <= 1/x + 4/x - x + be + 2 ga x, decreasing in x if ga<1/2
  iv s = X - iv(5) / X - be - iv(2) * ga * X;
  if (!(s.lo > 0 && ga.hi < .5 && al.lo >= 0 && be.lo >= 0 && ga.lo >= 0)) die("tail");
  return X * ISQ2PI * iexp(Q - sqr(X) * iv(.5)) * sqr(w + pm) * iv(.5) / s;
}
static Out contact(const Par& P) {
  Out o{}; o.ok = false; o.minN = 1e300;
  auto fail = [&](const char* s) { o.why = s; return o; };
  const int m = P.m, nx = 17 * m; const D h = 1. / m, w = h / 2;  // m is a power of two: h, w and all nodes are exact
  if (m & (m - 1)) die("m must be a power of two");
  const iv s0(.5), mu0 = iv(P.mu0) * iv(1 - 1e-15, 1 + 1e-15), kp(P.kp), km(P.km), J0(P.J0), i1 = iv(2) * (P.K + s0) * P.iA, om = iv(1) - i1, th0 = P.eta * mu0;
  const D th = (rat(1001, 1000) * th0).hi;
  const D mud = P.large ? (rat(1002, 1000) * mu0).hi : (rat(100021, 100000) * mu0 * (iv(1) + mu0 * iv(12) * P.iA)).hi;
  const iv mu(mud), imu2 = iv(1) / sqr(mu);
  if (!(mud >= (rat(100021, 100000) * mu0 * (iv(1) + mu0 * iv(12) * P.iA)).hi)) return fail("mu too small for the posterior lemma");
  const iv c0 = s0 / (om * mu0), c1 = kp / (om * mu0);
  // --- side conditions
  if (!((th0 * J0).hi < 1 && mu0.lo > 0 && mu0.hi <= (rat(4, 5) * km).lo && mu0.hi <= .65 && P.J0 > 0 && P.K.lo > 0)) return fail("theta0 J0<1, mu0<=.8kappa, mu0<=.65");
  if (!((iv(45) * iv(th)).hi <= 1)) return fail("x-u<=1/(2 theta) for x-u<=22.5");
  if (!P.large) {
    if (!((kp / mu0).hi <= 4)) return fail("kappa<=4mu0");
    if (!((P.K * P.iA).hi <= .15307 && (s0 * P.iA).hi <= .01021)) return fail("K/A, s0/A");
    if (!((iv(23) * kp * P.iA).hi <= .32)) return fail("R1-J0<=R");
  }
  auto sst = [&](iv kd) {  // upper bound of s_*; for the large cell the linear bound
    if (P.large) return (kd + s0) / om;
    if (!((kd * P.iA).hi <= .32)) die("s_*: kappa delta <= .32 A");
    iv b = iv(1) - P.iA * (P.K - kd), disc = sqr(b) - iv(4) * P.iA * (kd + s0);
    if (!(b.lo > 0 && disc.lo > 0)) die("s_*: no root");
    return iv(2) * (kd + s0) / (b + isqrt(disc));
  };
  if (!P.large && !((rat(1001, 1000) * P.eta * sst(iv(23) * kp)).hi <= (km / mu0 - iv(1)).lo)) return fail("condition of Lemma L(ii) at R1=J0+23");
  // --- u-range
  const D zU = (iv(1) / km).hi; const bool useCrude = zU > P.U0; const D ulen = useCrude ? P.U0 : zU;
  const int j0 = -(int)std::ceil(ulen * m), j1 = 5 * m;
  if (!(j0 * h <= -ulen && -j0 * h <= 5.5)) return fail("left end of the u-range");
  if (!(-j0 * h < P.J0 - 1)) return fail("u>-J0+1");
  // --- tail x>17 (|u|<=5.5, |p|<=10/mu)
  { iv um(5.5), pm = iv(10) / mu, T(0);
    if (!P.large) {  // exponent mu(1+1e-6)(1+th0 r)(c0+c1 r), r=x+5.5
      iv f = mu * rat(1000001, 1000000), a = f * c0, b = f * (c1 + th0 * c0), g = f * th0 * c1;
      T = tail17(a + b * um + g * sqr(um), b + iv(2) * g * um, g, mu, pm);
    } else {  // all kappa>=2, r=x-u<=x+1/2: three bounds for mu|tauhat(-r)|
      iv q = mu / (mu0 * om), hf(.5);  // the mu that is used, not 1.002 mu0
      iv g2 = q / iv(4);                                      // q[(x-5.5)^2/4+1/2] <= q[x^2/4 + 1/2] for x>=17
      T = tail17(rat(9, 10) * hf, rat(9, 10), iv(0), mu, pm) + tail17(q * hf + iv(8) * iv(0), iv(0), g2, mu, pm);
      // (1+1e-6)(1+.012 r/kappa)(q/2+q kappa r), kappa>=2, kappa<=r/40
      iv f = q * rat(1000001, 1000000), a = f * hf, b = f * rat(3, 1000), g = f * (iv(1) / iv(40) + rat(12, 1000));
      T = T + tail17(a + b * hf + g * sqr(hf), b + iv(2) * g * hf, g, mu, pm);
    }
    o.tail = T.hi; }
  // --- tables at multiples of w=h/2 on [-23,23]
  const int Z = 46 * m, tot = 2 * Z + 1; vector<iv> L(tot), Lp(tot), Ex(tot), S1(tot);
  for (int i = 0; i < tot; i++) {
    D z = (i - Z) * w; L[i] = Lz(z, th); Lp[i] = z >= 0 ? iexp(-(iv(th) * iv(z))) : iv(1) / (iv(1) + iv(th) * iv(z));
    Ex[i] = iexp(-(mu * L[i]));
  }
  auto box = [&](const vector<iv>& V, int a, int b) { return hull(V[a + Z], V[b + Z]); };  // monotone functions
  // moments of x phi(x) on the x-cells about the midpoint
  const int SZ[2] = {1, 8}; vector<iv> MM0[2], MM1[2], MM2[2]; for (int q = 0; q < 2; q++) { MM0[q].resize(nx); MM1[q].resize(nx); MM2[q].resize(nx); } { vector<iv> f(nx + 1), F(nx + 1); for (int k = 0; k <= nx; k++) { f[k] = phi(iv(k * h)); if (k * h <= 10) F[k] = Phi0(iv(k * h)); }
    for (int lv = 0; lv < 2; lv++) for (int k = 0; k + SZ[lv] <= nx; k += SZ[lv]) { const int e = k + SZ[lv]; const D w = SZ[lv] * h / 2; auto &M0 = MM0[lv], &M1 = MM1[lv], &M2 = MM2[lv]; D a = k * h, b = e * h; iv q = f[k] - f[e]; M0[k] = iv(dmax(q.lo, 0), q.hi); D t = mulU(w, M0[k].hi); M1[k] = iv(-t, t); M2[k] = iv(0, mulU(w, t));
      if (b <= 10) { iv r = iv(a) * f[k] - iv(b) * f[e] + F[e] - F[k] - iv(a + w) * q; M1[k] = iv(dmax(r.lo, -t), dmin(r.hi, t)); } } }
  // left control: delta-cells of width h, s_* at the right end
  const int nd = (int)((17 + 5.5 - P.J0) * m) + 2; vector<iv> mW(nd), eW(nd); 
  for (int j = 0; j < nd; j++) { iv s = sst(kp * iv((j + 1) * h)); mW[j] = iv((mu / mu0 * s).hi); eW[j] = iexp(mW[j]); }
  const iv z1 = iv(1) / km; iv Hz(0), H0(0); D cprev = 0;
  vector<iv> wt(nd), Q0(nd + 1), Q1(nd + 1), Q2(nd + 1);  // suffix sums of wt, wt e^{mW}, wt mW e^{mW}
  for (int j = 1; j < nd; j++) if (!(mW[j].lo > mW[j - 1].lo)) return fail("s_* not increasing");
  for (int ju = j0; ju < j1; ju++) {
    const D ua = ju * h, ub = (ju + 1) * h, um = ua + w; const int iu = 2 * ju + 1;  // index of um in units of w
    const D rm = dmax(std::fabs(ua), std::fabs(ub)); int ndu = 0;
    { iv prev = phi(iv(ua) + J0); if (!(ua + P.J0 > 1)) return fail("u+J0>1");
      for (int j = 0; j < nd && ua + P.J0 + j * h < 17; j++) { iv nx1 = phi(iv(ua) + J0 + iv((j + 1) * h)); wt[j] = iv((prev - nx1).hi); prev = nx1; ndu = j + 1; }
      if (!(ndu < nd)) return fail("delta range");
      Q0[ndu] = Q1[ndu] = Q2[ndu] = iv(0); for (int j = ndu - 1; j >= 0; j--) { iv t = wt[j] * eW[j]; Q0[j] = Q0[j + 1] + wt[j]; Q1[j] = Q1[j + 1] + t; Q2[j] = Q2[j + 1] + t * mW[j]; } }
    auto Nlow = [&](D c) -> D {  // certified lower bound of N_p(u), p=u-c, for all u in [ua,ub]
      const iv C(c), p = iv(um) - C, pB = iv(ua, ub) - C, ep = iexp(-(mu * p)), epB = iexp(-(mu * pB)); (void)ep; const bool neg = pB.lo < 0;
      if (mulU(mud, mag(pB)) > 10) return -1e9;
      iv sum(0);
      const int rk = (int)(rm * m), fine1 = rk + 6 + (int)dmin(2 * c * m, m / 4);  // unit cells near x=|u|, cells of 8 units elsewhere
      for (int k = 0, sz; k < nx; k += sz) {
        const int lv = (k % 8 == 0 && k + 8 <= nx && (k + 8 <= rk - 1 || k >= fine1)) ? 1 : 0; sz = SZ[lv]; const D wu = h / 2, w = sz * h / 2;
        const auto &M0 = MM0[lv], &M1 = MM1[lv], &M2 = MM2[lv];
        const int a = 2 * k, b = 2 * (k + sz), mid = 2 * k + sz; const bool inner = k * h < rm;
        // boxes over the u-cell and the x-cell
        iv lpB = box(L, iu - 1 + a, iu + 1 + b), lmB = box(L, iu - 1 - b, iu + 1 - a), epP = box(Ex, iu - 1 + a, iu + 1 + b), epM = box(Ex, iu - 1 - b, iu + 1 - a);
        iv XpB = lpB - pB, XmB = lmB - pB, Em = Eabs(XmB, epM, epB);
        if (lpB.hi >= 12) {  // cut-off at 12 possible: plain range bound, E_p(min(l,12)) with l at the lower corner
          D l = dmin(L[iu - 1 + a + Z].lo, 12); iv X = iv(l) - pB; if (!(X.lo > 0)) die("cut-off cell");
          D elo = dmin(iexp(-(mu * iv(l))).lo, epB.lo); D v = addD(mulD(.5, mulD(mulD(X.lo, X.lo), elo)), -Em.hi);
          if (neg) { iv E0 = Eabs(-pB, iv(1), epB); v = dmin(v, addD(mulD(.5, mulD(mulD(X.lo, X.lo), elo)), -E0.hi)); }
          if (inner) v = dmin(v, 0);
          sum = sum + iv(v) * M0[k]; continue;
        }
        iv Ep = Eabs(XpB, epP, epB), dp = XpB * epP * (box(Lp, iu - 1 + a, iu + 1 + b) - iv(1)), dm = XmB * epM * (box(Lp, iu - 1 - b, iu + 1 - a) - iv(1));
        D del = mulU(wu, mag(dp - dm - mu * (Ep - Em)));
        // Taylor form in x at u=um
        const int cp = iu + mid + Z, cm = iu - mid + Z; iv Xp = L[cp] - p, Xm = L[cm] - p;
        iv Sp = (iv(1) + mu * Xp) * Ex[cp], Sm = (iv(1) + mu * Xm) * Ex[cm], t1 = Xp * Ex[cp] * Lp[cp], t2 = Xm * Ex[cm] * Lp[cm];
        auto second = [&](int i, int j) { iv l = box(L, i, j), e = box(Ex, i, j), d = box(Lp, i, j), X = l - p, d2 = sqr(d); return e * (d2 * (iv(1) - mu * X) - iv(th) * X * hull(d, d2)); };
        iv s2p = second(iu + a, iu + b), s2m = second(iu - b, iu - a);
        iv f0 = (Sm - Sp) * imu2, f1 = t1 + t2, f2 = (s2p - s2m) * iv(.5);
        iv rg = f0 + f1 * iv(-w, w) + f2 * iv(0, w * w), in = f0 * M0[k] + f1 * M1[k] + f2 * M2[k];
        if (inner && XmB.lo >= 0) continue;  // l_->=p on the whole box: 0<=E_p(l_-)<=E_p(l_+), so min(0,P0)=0
        if (inner) {  // min(0,P0)
          D lo = addD(rg.lo, -del);
          if (lo >= 0) continue;
          iv full = in - iv(del) * M0[k];
          if (rg.hi <= 0) sum = sum + iv(full.lo); else sum = sum + iv(lo) * M0[k];
          continue;
        }
        if (!neg) { sum = sum + in - iv(del) * M0[k]; continue; }
        // min(P0,P1)
        const iv E0B = Eabs(-pB, iv(1), epB); D del1 = mulU(wu, mag(dp - mu * (Ep - E0B) - pB));
        iv one = iv(1) - mu * p; int na = iu - a + Z, nb = iu - b + Z;
        iv Da = one - (iv(1) + mu * (L[na] - p)) * Ex[na], Db = one - (iv(1) + mu * (L[nb] - p)) * Ex[nb];  // mu^2(P1-P0) at the cell ends
        iv g0 = (one - Sp) * imu2, g1 = t1, g2 = s2p * iv(.5);
        D dd = dmax(del, del1);
        // P1-P0=E_p(l_-)-E_p(0) is <=0 while l_->=p and increases in x afterwards
        if (Da.lo > 0) { sum = sum + in - iv(dd) * M0[k]; }
        else if (Db.hi <= 0) { sum = sum + g0 * M0[k] + g1 * M1[k] + g2 * M2[k] - iv(dd) * M0[k]; }
        else { iv r1 = g0 + g1 * iv(-w, w) + g2 * iv(0, w * w); sum = sum + iv(addD(dmin(rg.lo, r1.lo), -dd)) * M0[k]; }
      }
      // left control, p at its largest value
      iv lam(0); const D ph = pB.hi;
      if (P.large) { iv q(dmax(ph, 0)); for (int j = 0; j < ndu; j++) lam = lam + wt[j] * (((mW[j] - iv(1)) * eW[j] + iv(1)) / sqr(mu0) + q * (eW[j] - iv(1)) / mu0 + sqr(q) * iv(.5)); }
      else { iv q = mu * iv(ph), eq = iexp(-q); int j = 0; { int b = ndu; while (j < b) { int c2 = (j + b) / 2; if ((mW[c2] + q).hi <= 0) j = c2 + 1; else b = c2; } }
        // terms before j vanish; every later term is wt (e^{-q}-(1-y)e^{mW})/mu^2, y=mW+q, a function >=0 also where y<0
        lam = (eq * Q0[j] - (iv(1) - q) * Q1[j] + Q2[j]) * imu2; lam = iv(0, dmax(lam.hi, 0)); }
      return addD(addD(sum.lo, -lam.hi), -o.tail);
    };
    // admissible c: c > u-L(u) on the cell (u-L(u) is convex, so its maximum is at an end)
    D cmin = nextup(dmax((iv(ua) - L[2 * ju + Z]).hi, (iv(ub) - L[2 * ju + 2 + Z]).hi)); cmin = dmax(cmin, 0) + 1e-13;
    const D NEED = 1e-12; D lo = cmin, hi = dmax(cprev, cmin * 1.5 + 1e-3 * mud), Nh = Nlow(hi); int it = 0;
    while (Nh < NEED) { lo = hi; hi = hi * 1.5 + 1e-4 * mud; Nh = Nlow(hi); if (++it > 80 || mud * (hi - ub) > 10) { char b[120]; snprintf(b, 120, "no c for the u-cell [%.5f,%.5f]", ua, ub); return fail(b); } }
    D step = hi * .02;  // move down from hi, then bisect
    if (lo == cmin) while (hi - step > cmin) { D t = hi - step, v = Nlow(t); if (v >= NEED) { hi = t; Nh = v; step *= 2; } else { lo = t; break; } }
    for (int i = 0; i < 9 && hi - lo > 1e-4 * hi; i++) { D t = .5 * (lo + hi), v = Nlow(t); if (v >= NEED) { hi = t; Nh = v; } else lo = t; }
    D c = hi; cprev = c;
    if (CFAC != 1) { c = cmin + (hi - cmin) * CFAC; Nh = Nlow(c); if (!(Nh >= NEED)) { char b[160]; snprintf(b, 160, "damaged c rejected in the u-cell [%.5f,%.5f]: N lower bound %.3e", ua, ub, Nh); return fail(b); } }
    if (!(c > cmin && Nh >= NEED)) return fail("contact inequality");
    if (!(c > 0)) return fail("P<=0 for u<0");
    if (ju + 1 == j1 && !(addD(ua, -c) > 0)) return fail("P(5)>0");
    o.minN = dmin(o.minN, Nh); o.c.push_back(c); o.cells++;
    // integrals over the u-cell; the first one starts at -1/kappa_- or -U0
    iv A(ua), B(ub); if (ju == j0) A = useCrude ? iv(-P.U0) : -z1; if (!(A.hi <= ub)) return fail("first u-cell");
    if (ju == j0 && A.hi >= ub) return fail("empty first u-cell");
    iv fa = phi(A), fb = phi(B), m0 = Phi0(B) - Phi0(A), m1 = fa - fb, m2 = m0 + A * fa - B * fb;
    Hz = Hz + z1 * m1 + m2 - iv(c) * (z1 * m0 + m1);
    if (ju >= 0) H0 = H0 + m2 - iv(c) * m1;
  }
  if (useCrude) {
    if (P.large) return fail("crude part not available in the large cell");
    iv U(P.U0); if (!(P.U0 >= 4 && P.kp <= .23 && P.eta.hi <= rat(1, 50).hi && i1.hi <= .32654 && (kp / km).hi <= 1.0897 && P.iA.hi <= rat(1, 49).hi && (km / mu0).lo >= 1.25)) return fail("hypotheses of the crude lemma");
    iv Ps = c0 + iv(2) * c1 * U, m1 = rat(10043, 10000) * mu0 * Ps;
    iv lhs = rat(18, 1000) * rat(104, 100) * Ps * U * iexp(rat(10322, 10000) * m1 - rat(22, 100) * sqr(U)); o.crude = lhs.hi;
    if (!(lhs.hi < .69)) return fail("(km_crude)");
    iv f = phi(U);  // int_{U0}^{1/k}(1/k-U)(c0+2c1U)phi <= (1/k)(c0 phi/U0 + 2 c1 phi)
    Hz = Hz - z1 * rat(104, 100) * (c0 * f / U + iv(2) * c1 * f);
  }
  o.hz = Hz.lo; o.h0 = (H0 / km).lo;
  if (!(o.hz > 0 && o.h0 > 0)) { char b[120]; snprintf(b, 120, "H>0 fails: H(1/k)>=%.5f H(0)/k>=%.5f", o.hz, o.h0); return fail(b); }
  o.ok = true; return o;
}
int main(int argc, char** argv) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  if (argc < 3) return 2; int nt = atoi(argv[2]); if (nt < 1 || nt > 256) { printf("threads must be between 1 and 256\nNOT ALL PROVED\n"); return 2; } std::string mode = argc > 3 ? argv[3] : "all"; D val = argc > 4 ? atof(argv[4]) : 1; int only = argc > 5 ? atoi(argv[5]) : -1, mul = argc > 6 ? atoi(argv[6]) : 1;
  FILE* f = fopen(argv[1], "r"); if (!f) return 2; vector<vector<D>> R; vector<vector<std::string>> Rs; D a[6];
  while (fscanf(f, "%lf %lf %lf %lf %lf %lf", a, a + 1, a + 2, a + 3, a + 4, a + 5) == 6) R.push_back(vector<D>(a, a + 6));
  { char rest[2]; if (fscanf(f, "%1s", rest) == 1) { printf("cell file: malformed or additional text\nNOT ALL PROVED\n"); return 1; } fclose(f); }
  if (!(mode == "all" || mode == "cell" || mode == "J0" || mode == "mu0" || mode == "c" || mode == "large" || mode == "LJ0" || mode == "Lmu0" || mode == "Lc") || only < -1 || only >= 118 || mul < 1 || (mode == "all" && argc > 4)) { printf("bad arguments\nNOT ALL PROVED\n"); return 2; }
  int n = R.size(); if (n != 118 || R[0][0] != .0012 || R[n - 1][1] != 2) { printf("cell file: %d lines, first/last end wrong\n", n); return 1; }
  for (int i = 0; i < n; i++) if ((i && R[i][0] != R[i - 1][1]) || !(R[i][0] < R[i][1])) { printf("cells do not abut at line %d\n", i + 1); return 1; }
  for (int i = 0; i < n; i++) { D K = R[i][4]; if (!(K == 7.5 || K == 8.5 || K == 10 || K == 14 || K == 28 || K == 40) || (i && !(K >= R[i - 1][4]))) { printf("K not admissible at line %d\nNOT ALL PROVED\n", i + 1); return 1; } }
  if (mode == "J0") for (auto& r : R) r[2] -= val; if (mode == "mu0") for (auto& r : R) r[3] *= val; if (mode == "c") CFAC = val;
  bool all = true; vector<Out> O(n); std::atomic<int> nxt(0); const iv W(1 - 1e-14, 1 + 1e-14);  // the ends k are widened by 1e-14 relative (decimal/double/k^2 rounding)
  auto run = [&]() { for (int i; (i = nxt++) < n;) { if (only >= 0 && i != only) continue;
      auto& r = R[i]; Par P; P.km = (iv(r[0]) * W).lo; P.kp = (iv(r[1]) * W * isqrt(rat(1152, 1151))).hi; P.J0 = r[2]; P.mu0 = r[3]; P.K = iv(r[4]); P.eta = rat(1, 50); P.large = false;
      iv q = iv(1) / (iv(1152) * sqr(iv(P.km))), i49 = rat(1, 49); P.iA = iv(dmin(q.hi, i49.hi));
      P.U0 = r[0] < .03 ? 5.5 : r[0] < .06 ? 5 : r[0] < .13 ? 4 : 5; P.m = (r[0] < .03 ? 512 : 256) * mul;
      O[i] = contact(P); while (mode == "all" && P.m < 2048 && !(O[i].ok && dmin(O[i].hz, O[i].h0) >= .0152)) { printf("   cell %d: m=%d gives %.5f %s; refined\n", i, P.m, O[i].hz, O[i].why.c_str()); P.m *= 2; O[i] = contact(P); }
      printf("cell %3d k=[%.12g,%.12g] m=%d %s H(1/k)>=%.5f H(0)/k>=%.5f crude=%.4f tail=%.1e minN=%.1e ucells=%d %s\n", i, r[0], r[1], P.m, O[i].ok ? "PROVED" : "FAIL", O[i].hz, O[i].h0, O[i].crude, O[i].tail, O[i].minN, O[i].cells, O[i].why.c_str()); } };
  if (mode != "large" && mode.substr(0, 1) != "L") { vector<std::thread> T; for (int t = 0; t < nt; t++) T.emplace_back(run); for (auto& t : T) t.join();
    int bad = 0, imin = -1; D mn = 1e9; for (int i = 0; i < n; i++) { if (only >= 0 && i != only) continue; bad += !O[i].ok; if (O[i].ok && dmin(O[i].hz, O[i].h0) < mn) { mn = dmin(O[i].hz, O[i].h0); imin = i; } }
    printf("(V4) proved %d, failed %d; smallest min{H(1/k),H(0)/k} >= %.5f (cell %d)\n", (only >= 0 ? 1 : n) - bad, bad, mn, imin); all = !bad;
    if (mode == "all") { FILE* g = fopen("c_values.txt", "w"); for (int i = 0; i < n; i++) { fprintf(g, "%d", i); for (D c : O[i].c) fprintf(g, " %.17g", c); fprintf(g, "\n"); } fclose(g); } }
  if (mode == "all" || mode == "large" || mode.substr(0, 1) == "L") {
    Par P; P.km = 2; P.kp = 2; P.J0 = 8; P.mu0 = .6; P.K = iv(40); P.eta = rat(1, 100); P.large = true; P.iA = iv((iv(1) / iv(4608)).hi); P.U0 = 4; P.m = 256 * mul;
    if (mode == "LJ0") P.J0 -= val; if (mode == "Lmu0") P.mu0 *= val; if (mode == "Lc") CFAC = val;
    Out o = contact(P); all = all && o.ok; printf("(V5) large cell, kappa=2: %s H(1/2)>=%.5f min{2H(1/2),H(0)}>=%.5f tail=%.1e ucells=%d %s\n", o.ok ? "PROVED" : "FAIL", o.hz, dmin(2 * o.hz, 2 * o.h0), o.tail, o.cells, o.why.c_str()); }
  if (mode != "all") { printf("%s\n", all ? "PARTIAL OR DAMAGED RUN: accepted; this is not a proof of (V4) and (V5)" : "NOT ALL PROVED"); return all ? 4 : 1; }
  printf("%s\n", all ? "ALL PROVED" : "NOT ALL PROVED"); return all ? 0 : 1;
}
