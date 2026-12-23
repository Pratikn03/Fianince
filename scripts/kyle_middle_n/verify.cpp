// Rigorous verifier (outward-rounded interval arithmetic) for the finite checks (C1)-(C7), (V0)-(V5) of the Technical
// Appendix, sec. kyle_middle (class (C), every N >= 1151).
// Usage: ./verify params.txt [threads [m [test [dir]]]]     m = grid points per unit in the contact step (default 40);
// test = 1,2,3,4 damages one stored number of W1, W, T, R (negative control: the run must fail); 0 = no damage.
// dir: the stored tables are also written to dir/cert.bin and dir/tabs.bin (for check_kyle_middle_n_exact.py).
// params.txt, one line per cell: k0 k1 J0 mu0 K C.  Cell i is lambda in [k0*k0, k1*k1] (the doubles k*k); s0 = 1/2, eta = 1/50.
// Every accepted inequality is an interval statement; floating-point computations only propose candidates.
// Compile: clang++ -O2 -std=c++17 -ffp-contract=off verify.cpp -o verify     Do NOT use -ffast-math.
#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <string>
#include <thread>
#include <vector>
using std::vector;
typedef double D;
static int NTH = 8;
static const D AH = 49;
static void parallel(int n, const std::function<void(int)>& f) {
  std::atomic<int> next(0); vector<std::thread> T;
  for (int t = 0; t < NTH; t++) T.emplace_back([&] { for (int i; (i = next++) < n;) f(i); });
  for (auto& t : T) t.join();
}

// ---------- intervals ----------
static inline D dn(D r) { return r - std::fabs(r) * 2.220446049250313e-16 - 1e-300; }
static inline D up(D r) { return r + std::fabs(r) * 2.220446049250313e-16 + 1e-300; }
// minimum that keeps a NaN (std::min may drop it); a NaN then fails the final comparison
// Every interval is built by one of the constructors below; they stop the run on a NaN, an infinite end or lo > hi,
// so no such value can reach a comparison or be dropped by std::min, std::max or std::min_element.
static void badinterval() { printf("non-finite or unordered interval\n"); exit(2); }
static inline D mn(D a, D b) { return (b < a || b != b) ? b : a; }
struct I {
  D lo, hi;
  I() : lo(0), hi(0) {}
  I(D a) : lo(a), hi(a) { if (!std::isfinite(a)) badinterval(); }
  I(D a, D b) : lo(a), hi(b) { if (!(std::isfinite(a) && std::isfinite(b) && a <= b)) badinterval(); }
};
static inline I operator+(I a, I b) { return I(dn(a.lo + b.lo), up(a.hi + b.hi)); }
static inline I operator-(I a, I b) { return I(dn(a.lo - b.hi), up(a.hi - b.lo)); }
static inline I operator-(I a) { return I(-a.hi, -a.lo); }
static inline I operator*(I a, I b) {
  D p = a.lo * b.lo, q = a.lo * b.hi, r = a.hi * b.lo, s = a.hi * b.hi;
#ifdef FINITE
  if (!(std::isfinite(p) && std::isfinite(q) && std::isfinite(r) && std::isfinite(s))) { printf("non-finite value\n"); exit(2); }
#endif
  return I(dn(std::min(std::min(p, q), std::min(r, s))), up(std::max(std::max(p, q), std::max(r, s))));
}
static I inv(I a) {
  if (!(a.lo > 0 || a.hi < 0)) { printf("division by zero interval\n"); exit(2); }
  return I(dn(1 / a.hi), up(1 / a.lo));
}
static inline I operator/(I a, I b) { return a * inv(b); }
static inline I hull(I a, I b) { return I(std::min(a.lo, b.lo), std::max(a.hi, b.hi)); }
static inline I sq(I a) {
  I r = a * a;
  if (a.lo <= 0 && a.hi >= 0) r.lo = 0;
  return r;
}
static I dec(long a, long b) { return I((D)a) / I((D)b); }  // rational number a/b
// a decimal literal or a stored double is used as the exact double; bounds that need a decimal use dec().
static const I LN2(0.6931471805599452, 0.6931471805599455);
static thread_local const char* STAGE = "";
static I expP(D x) {  // enclosure of exp at a double
  if (x < -700) return I(0, 1e-300);
  if (x > 700) { printf("exp overflow %g (stage %s)\n", x, STAGE); exit(2); }
  int k = (int)std::floor(x / 0.6931471805599453 + .5);
  I r = I(x) - I((D)k) * LN2;  // |r| <= 0.35
  I s(1), t(1);
  for (int n = 1; n <= 16; n++) { t = t * r / I((D)n); s = s + t; }
  s = s + I(-1e-21, 1e-21);  // remainder: 0.36^17/17! * 2 < 1e-21
  return I(std::ldexp(s.lo, k), std::ldexp(s.hi, k));  // exact scaling in the normal range
}
static I iexp(I x) { return I(expP(x.lo).lo, expP(x.hi).hi); }
static I logP(D x) {
  D y = std::log(x);
  I t = I(x) * expP(-y) - I(1);  // log x = y + log(1+t)
  if (!(std::max(std::fabs(t.lo), std::fabs(t.hi)) < 1e-6)) { printf("log\n"); exit(2); }
  D m = std::max(t.lo * t.lo, t.hi * t.hi);
  return I(y) + I(dn(t.lo - 1.01 * m), up(t.hi));
}
static I ilog(I x) { return I(logP(x.lo).lo, logP(x.hi).hi); }
static I isqrt(I a) {
  if (!(a.lo >= 0)) { printf("square root of a negative interval\n"); exit(2); }
  return I(dn(std::sqrt(a.lo)), up(std::sqrt(a.hi)));
}
static const I SQ2PI(2.5066282746310002, 2.5066282746310011);
static I phi(I x) { return iexp(-(sq(x) * I(.5))) / SQ2PI; }
static const I iAH = I(1) / I(AH);

static bool need(bool ok, const char* what) {
  if (!ok) printf("   FAILED: %s\n", what);
  return ok;
}

// min over x>0 of  al x^2 + be x - lam x ln x + p/x - R  >= 0 ?  With s=1/x this is x*h(s),
// h(s) = al/s + be + lam ln s + p s^2 - R s,  s^2 h'(s) = 2p s^3 - R s^2 + lam s - al =: c(s).
static bool posx(I al, I be, I lam, I p, I R) {
  I a = I(2) * p, b = -R, c = lam, d = -al;
  I disc = I(18) * a * b * c * d - I(4) * b * b * b * d + b * b * c * c - I(4) * a * c * c * c - I(27) * a * a * d * d;
  int nroot = disc.hi < 0 ? 1 : disc.lo > 0 ? 3 : 0;
  if (!nroot) return false;
  D fa = a.lo, fb = b.lo, fc = c.lo, fd = d.lo;
  auto cf = [&](D s) { return ((fa * s + fb) * s + fc) * s + fd; };
  auto root = [&](D l, D h) { bool neg = cf(l) < 0; for (int i = 0; i < 200; i++) { D m = .5 * (l + h); if (m == l || m == h) break; if ((cf(m) < 0) == neg) l = m; else h = m; } return .5 * (l + h); };
  D big = 1 + (std::fabs(fb) + std::fabs(fc) + std::fabs(fd)) / fa;
  vector<D> mins;
  if (nroot == 1) mins.push_back(root(0, big));
  else {
    D q = std::sqrt(fb * fb - 3 * fa * fc), t1 = (-fb - q) / (3 * fa), t2 = (-fb + q) / (3 * fa);
    mins.push_back(root(0, t1)); mins.push_back(root(t2, big));
    D mid = root(t1, t2);  // the middle root must be strictly between, certified by signs
    I m1(mid * (1 - 1e-6)), m2(mid * (1 + 1e-6));
    auto ci = [&](I s) { return ((a * s + b) * s + c) * s + d; };
    if (!(ci(m1).lo > 0 && ci(m2).hi < 0)) return false;
  }
  for (D r : mins) {
    I sa(r * (1 - 1e-8)), sb(r * (1 + 1e-8)), sc(r), S(sa.lo, sb.hi);
    auto ci = [&](I s) { return ((a * s + b) * s + c) * s + d; };
    if (!(ci(sa).hi < 0 && ci(sb).lo > 0)) return false;
    I h = al / sc + be + lam * ilog(sc) + p * sc * sc - R * sc + (ci(S) / (S * S)) * (S - sc);
    if (!(h.lo >= 0)) return false;
  }
  return true;
}
// ---------- 2. contact inequality ----------
struct Grid { D h; int n; vector<I> w0, w1, wt; };  // d-cells [kh,(k+1)h], weights of x*phi(x) against the two hat functions
static Grid mkgrid(int m, int dmax) {
  Grid G; G.h = 1. / m; G.n = dmax * m;
  I h = I(1) / I((D)m);
  for (int k = 0; k < G.n; k++) {
    I a = I((D)k) * h, b = I((D)(k + 1)) * h, c = I(k + .5) * h, X(a.lo, b.hi);
    I ph = phi(X), dPhi = h * phi(c) + h * h * h / I(24) * ((sq(X) - I(1)) * ph);
    I g0 = phi(a) - phi(b), g1 = a * phi(a) - b * phi(b) + dPhi;  // int x phi, int x^2 phi
    I t1 = (g1 - a * g0) / h, t0 = g0 - t1;
    // both weights are nonnegative
    t0.lo = std::max(t0.lo, 0.); t1.lo = std::max(t1.lo, 0.);
    G.w0.push_back(t0); G.w1.push_back(t1); G.wt.push_back(g0);
  }
  return G;
}
struct CellPar { I kl, ku, mu0, J0, s0, K, iA, eta; D U0; bool robust; };  // robust: linear bound of the left control, and for p<0 the value at p=0 (used for lambda>=4)
// upper bound of the smallest root s of s+K-(K+s0)/(1-s/A) = kd, i.e. of s^2/A - b s + kd + s0 = 0, b = 1-(K-kd)/A
static I sstar(I kd, I K, I s0, I iA) {
  I b = I(1) - iA * (K - kd), disc = sq(b) - I(4) * iA * (kd + s0);
  if (!(b.lo > 0 && disc.lo > 0)) { printf("left control: no root\n"); exit(2); }
  return I(2) * (kd + s0) / (b + isqrt(disc));
}
// returns true if H(1/kl)>0 and H(0)>0 are certified
static bool contact(const CellPar& P, const Grid& G, int m, D& marg) {
  STAGE = "contact";
  const D h = G.h; const int n = G.n;
  I hh = I(1) / I((D)m), mu = P.mu0 * (I(1) + I(12) * P.mu0 * P.iA) * dec(100021, 100000), th = dec(1001, 1000) * P.eta * P.mu0, imu2 = I(1) / (mu * mu);
  if (P.robust) mu = P.mu0 * dec(1002, 1000);
  mu = I(mu.hi); th = I(th.hi); imu2 = I(1) / (mu * mu); const I i1 = I(2) * (P.K + P.s0) * P.iA;
  int Lz = n + 6 * m, Rz = n + 9 * m, tot = Lz + Rz + 1;
  vector<I> L(tot), La(tot), Lb(tot), LL(tot), Lp(tot), Lpp(tot), Le(tot);  // nodes: L, exp(-mu L), mu L exp(-mu L); cells: enclosures
  auto Lf = [&](I z, bool pos) { return pos ? (I(1) - iexp(-(th * z))) / th : ilog(I(1) + th * z) / th; };
  vector<char> cap(tot);
  for (int j = 0; j < tot; j++) {
    int k = j - Lz; I z = I((D)k) * hh; I l = Lf(z, k >= 0);
    if (k == 0) l = I(0);
    cap[j] = l.lo >= 12;
    if (cap[j]) l = I(12);  // values above 12 may be lowered to 12
    L[j] = l; La[j] = iexp(-(mu * l)); Lb[j] = mu * l * La[j];
  }
  for (int j = 0; j + 1 < tot; j++) {
    int k = j - Lz; I z((I((D)k) * hh).lo, (I((D)(k + 1)) * hh).hi);
    LL[j] = hull(L[j], L[j + 1]);
    I d = k >= 0 ? iexp(-(th * z)) : I(1) / (I(1) + th * z);
    Lp[j] = d; Lpp[j] = k >= 0 ? -(th * d) : -(th * d * d); Le[j] = hull(La[j], La[j + 1]);
  }
  D kld = P.kl.lo; int iu0 = -(int)std::ceil(std::min(P.U0, 1 / kld) * m - 1e-9);
  // float versions for the search of c
  vector<D> fa(tot), fb(tot); for (int j = 0; j < tot; j++) { fa[j] = La[j].lo; fb[j] = Lb[j].lo; }
  D fmu = mu.lo;
  I z1 = I(1) / I(kld), Hz(0), H0(0);
  const D h28 = up(h * h / 8 * 1.0000001);
  vector<I> P0(n + 1), P1(n + 1);
  D cprev = 0;
  for (int iu = iu0; iu < 5 * m; iu++) {
    I u0 = I((D)iu) * hh, u1 = I((D)(iu + 1)) * hh; int r = std::max(std::abs(iu), std::abs(iu + 1));
    // left-control term: sum over delta-cells of width 1/20, with |u| at the lower end of the u-cell; upper bound T0 + p+ T1 + p+^2 T2
    I T0(0), T1(0), T2(0); vector<I> ws, ss, se;  // for p<0: weights, mu*W, exp(mu*W)
    { I dd = I(1) / I(20);
      for (int j = 0;; j++) {
        I d0 = u0 + P.J0 + I((D)j) * dd, d1 = d0 + dd; if (d0.lo > n * h) break;
        if (!(d0.lo > 1)) return need(false, "u+J0>1");
        I kd = P.ku * I((D)(j + 1)) * dd, sl = P.robust ? dec(1002, 1000) * (kd + P.s0) / (I(1) - i1) : mu / P.mu0 * dec(1000001, 1000000) * sstar(kd, P.K, P.s0, P.iA); sl = I(sl.hi);
        I es = iexp(sl), wt = phi(d0) - phi(d1); wt = I(wt.hi); ws.push_back(wt); ss.push_back(sl); se.push_back(es);
        T0 = T0 + wt * ((sl - I(1)) * es + I(1)); T1 = T1 + wt * (es - I(1)) ; T2 = T2 + wt * I(.5);
      }
      I m2 = I(1) / (P.mu0 * P.mu0); T0 = T0 * m2; T1 = T1 / P.mu0; }
auto LT = [&](D p) {  // upper bound of the left-control term, nonincreasing in -p
      if (P.robust && p < 0) return T0.hi;
      if (p >= 0) return (T0 + I(p) * T1 + I(p) * I(p) * T2).hi;
      I q = mu * I(-p); if (q.hi > 100) return 0.0 * p + ((ss.back().hi < q.lo) ? 0. : 1e300);
      I eq = iexp(q), t(0);
      for (size_t j = 0; j < ws.size(); j++) if (ss[j].hi > q.lo) t = t + ws[j] * I(std::max(0., ((ss[j] - I(1) - q) * se[j] + eq).hi));
      return (t * imu2).hi; };
    // float evaluation of the lower bound at the two ends
    auto Nf = [&](D c) {
      D best = 1e300;
      for (int e = 0; e < 2; e++) {
        int i = iu + e; D p = i * h - c, s = 0, prev = 0; D e0 = (std::exp(-fmu * p) - (1 - fmu * p)); (void)e0;
        for (int k = 0; k <= n; k++) {
          int A = Lz + i + k, B = Lz + i - k; D p0 = (1 - fmu * p) * (fa[B] - fa[A]) + fb[B] - fb[A], v;
          if (k < r) v = std::min(0., p0); else { v = p0; if (iu * h - c < 0) v = std::min(p0, (1 - fmu * p) * (1 - fa[A]) - fb[A]); }
          if (k == r && r > 0) { s += std::min(0., p0) * G.w1[k - 1].lo; } else if (k > 0) s += v * G.w1[k - 1].lo;
          if (k < n) s += v * G.w0[k].lo;
          prev = v;
        }
        (void)prev;
        best = std::min(best, s / (fmu * fmu));
      }
      return best - LT((iu + 1) * h - c);
    };
    D cmin = 0; for (int e = 0; e < 2; e++) { I uu = e ? u1 : u0; int k = iu + e; if (k) cmin = std::max(cmin, (uu - Lf(uu, k > 0)).hi); }
    cmin += 1e-13;
    D lo = cmin, hi = std::max(cprev, cmin + 1e-3 * fmu); int g = 0;
    while (Nf(hi) < 0) { hi = cmin + (hi - cmin) * 1.6; if (++g > 60) return need(false, "no c"); }
    for (int i = 0; i < 18; i++) { D md = .5 * (lo + hi); if (Nf(md) >= 0) hi = md; else lo = md; }
    D c = hi; bool ok = false;
    for (int att = 0; att < 12 && !ok; att++) {
      c = cmin + (hi - cmin) * (1 + .004 * (1 << att)) ;
      D plo = dn((I((D)iu) * hh).lo - c), phi_ = up((I((D)(iu + 1)) * hh).hi - c); I pc(plo, phi_);
      bool neg = plo < 0;
      // error constants per d-cell / d-node
      auto secd = [&](int j) {  // enclosure of e^{-mu L}[L'^2(1-mu X)+X L''], X = L-p, over z-cells j, j+1
        I LLu = hull(LL[j], LL[j + 1]), X = LLu - pc, l1 = hull(Lp[j], Lp[j + 1]), l2 = hull(Lpp[j], Lpp[j + 1]), e = hull(Le[j], Le[j + 1]);
        return e * (l1 * l1 * (I(1) - mu * X) + X * l2); };
      auto secu = [&](int j) {  // enclosure of the second u-derivative of E_{u-c}(L(u+z0)) over z-cell j
        I X = LL[j] - pc, q = Lp[j] - I(1), e = Le[j], ex = iexp(-(mu * pc));
        I E = ex * I(.5) * sq(X) * hull(I(1), iexp(-(mu * X)));
        I Ap = -(mu * E) + X * e * q;
        return -(mu * Ap) + sq(q) * e + X * Lpp[j] * e - mu * Lp[j] * q * X * e; };
      D tot2 = 1e300; bool fine = need((mu * I(-plo)).hi <= 10, "mu |p| <= 10");
      vector<D> eu(n + 1), eu1(n + 1), ed(n), ed1(n);
      for (int k = 0; k <= n; k++) {
        int A = Lz + iu + k, B = Lz + iu - k; I sa = cap[A] ? I(0) : secu(A), sb = secu(B);
        // where L is capped at 12, E_{u-c}(12) has second u-derivative e^{-mu p}; at the change of formula the kink is concave
        if (cap[A] || cap[A + 1]) { I s2 = iexp(-(mu * pc)); sa = cap[A] ? s2 : hull(sa, s2); }
        eu[k] = up(h28 * std::max(0., (sa - sb).hi)); eu1[k] = up(h28 * std::max(0., sa.hi));
      }
      for (int k = 0; k < n; k++) {
        int A = Lz + iu + k, B = Lz + iu - k - 1; I sa = secd(A), sb = secd(B); if (cap[A] || cap[A + 1] || cap[A + 2]) sa = hull(sa, I(0));
        ed[k] = up(h28 * std::max(0., (sa - sb).hi)); ed1[k] = up(h28 * std::max(0., sa.hi));
      }
      for (int e = 0; e < 2 && fine; e++) {
        int i = iu + e; I p = I((D)i) * hh - I(c), f = I(1) - mu * p; I s(0);
        I a0 = f, b0(0);
        for (int k = 0; k <= n; k++) {
          int A = Lz + i + k, B = Lz + i - k;
          P0[k] = (f * (La[B] - La[A]) + Lb[B] - Lb[A]) * imu2 - I(eu[k]);
          P1[k] = (a0 - f * La[A] + b0 - Lb[A]) * imu2 - I(eu1[k]);
        }
        for (int k = 0; k < n; k++) {
          D v0, v1; I q0 = P0[k] - I(ed[k]), q1 = P0[k + 1] - I(ed[k]);
          v0 = q0.lo; v1 = q1.lo;
          if (k < r) { v0 = std::min(v0, 0.); v1 = std::min(v1, 0.); }
          else if (neg) { v0 = std::min(v0, (P1[k] - I(ed1[k])).lo); v1 = std::min(v1, (P1[k + 1] - I(ed1[k])).lo); }
          s = s + I(v0) * G.w0[k] + I(v1) * G.w1[k];
        }
        tot2 = mn(tot2, s.lo);
      }
      if (fine && dn(tot2 - LT(phi_)) > 1e-12) ok = true;
    }
    if (!ok) { printf("   contact: cell u=%.3f not certified\n", iu * h); return false; }
    cprev = c;
    // integrals over the u-cell, clipped at -1/kl or -5
    D cut = std::min(P.U0, 1 / kld); I ul = u0;
    if (iu == iu0 && u0.lo < -cut) ul = (1 / kld < P.U0) ? -z1 : I(-P.U0);
    if (iu == iu0 && !(u0.lo <= -cut)) return need(false, "left end covered");
    I mid = (ul + u1) * I(.5), wd = u1 - ul, X(ul.lo, u1.hi), ph = phi(X);
    I m0 = wd * phi(mid) + wd * wd * wd / I(24) * ((sq(X) - I(1)) * ph);
    I m1 = phi(ul) - phi(u1), m2 = m0 + ul * phi(ul) - u1 * phi(u1);
    I C(c);
    Hz = Hz + z1 * m1 + m2 - C * (z1 * m0 + m1);
    if (iu >= 0) H0 = H0 + m2 - C * m1;
    if (iu + 1 == 5 * m && !(u0.lo - c > 0)) return need(false, "p at 5 positive");
    if (iu < 0 && !(up(u1.hi - c) <= 0)) return need(false, "p negative for u<0");
  }
  if (1 / kld > P.U0) {
    I U(P.U0), pU = phi(U), tU = pU / U * (I(1) - I(1) / sq(U) + I(3) / sq(sq(U)));  // tU >= P(N(0,1)>U)
    I c0 = P.s0 / (I(1) - i1) / P.mu0, c1 = P.ku / (I(1) - i1) / P.mu0;
    Hz = Hz - z1 * dec(104, 100) * (c0 * tU + I(2) * c1 * pU);
    // hypotheses of the crude lemma at U = U0
    I ps = c0 + I(2) * c1 * U, m1 = dec(10043, 10000) * P.mu0 * ps;
    I lhs = dec(180, 10000) * dec(104, 100) * ps * U * iexp(dec(10322, 10000) * m1 - dec(22, 100) * sq(U));
    if (!need(P.eta.hi <= dec(2, 100).hi && (P.kl / P.mu0).lo >= 1.25 && P.ku.hi <= .23 && P.U0 >= 4 && i1.hi <= .32654 && (P.ku / P.kl).hi <= 1.0897 && P.iA.hi <= iAH.hi && lhs.hi < .69,
              "hypotheses of the crude lemma")) return false;
  }
  marg = std::min((Hz / z1).lo, H0.lo);
  return need(Hz.lo > 0 && H0.lo > 0, "H>0");
}

// ---------- 0. certificates W(D,A), 12<=A<=100, D>0, and W1(D,A), 12<=A<=49, 0<D<=15/2 ----------
static const D D1 = 0.05, AL = 12, DAC = .0625;
struct Cert { vector<D> d, A; vector<vector<D>> W; vector<D> q; };  // W[j][i] at (A[j], d[i]); q = slope for D >= d.back()
// floating-point proposal: dynamic programming backwards in A, on a logarithmic grid of z = D/v; G = W/v
struct DP {
  int n = 900; D l0 = std::log(1e-5), l1 = std::log(3e3), h = (l1 - l0) / (n - 1); vector<D> z;
  DP() : z(n) { for (int i = 0; i < n; i++) z[i] = std::exp(l0 + i * h); }
  D at(const vector<D>& g, D zz) const {  // g = G/z at the nodes; cubic interpolation
    if (zz <= z[0]) return zz * g[0];
    D t = (std::log(zz) - l0) / h; int k = std::max(1, std::min(n - 3, (int)t)); t -= k; if (t > 2) return zz * g[n - 1];
    return zz * (-t * (t - 1) * (t - 2) / 6 * g[k - 1] + (t + 1) * (t - 1) * (t - 2) / 2 * g[k] - (t + 1) * t * (t - 2) / 2 * g[k + 1] + (t + 1) * t * (t - 1) / 6 * g[k + 2]); }
  vector<D> step(D a, D an, const std::function<D(D)>& G, D s1, D slack, D s2) const {
    const D v = std::sqrt(a), v0 = std::sqrt(an), dl = v - v0, c2 = std::exp(-(a - an) / 2); vector<D> gn(n);
    parallel(36, [&](int p) {
      const D gp[3] = {.1127016653792583, .5, .8872983346207417}, gw[3] = {5. / 18, 8. / 18, 5. / 18};
      for (int i = p; i < n; i += 36) {
        D best = 1e99, be = 0, d0 = v * z[i];
        auto J = [&](D e) { D x = 1 - e, s = 0, r = e / x; for (int q = 0; q < 3; q++) { D vv = v0 + gp[q] * dl, zz = z[i] + gp[q] * dl * r, d = vv * zz, m = std::max(d - 20, 0.);
            s += gw[q] * std::exp(-(vv * vv - an) / 2) * ((vv + zz) * zz * x - x * e - ((s1 + (slack - s1) * std::min(1., d / 3)) * std::min(d * d, 4 + .5 * d) + s2 * m * m / d) / (vv * vv)); }
          D z1 = z[i] + dl * r; return dl * s + c2 * (z1 > 0 ? G(z1) : z1); };
        auto tr = [&](D e) { D j = J(e); if (j < best) { best = j; be = e; } };
        for (int k = 0; k <= 200; k++) tr(1 - std::exp(-10 + 10.8 * k / 200));
        for (int k = 0; k <= 60; k++) { D e = d0 * 2 * k / 60; if (e < .99) tr(e); }
        D x = 1 - be, w = std::min(.04, d0 / 15), lo = be - w, hi = be + w; if (x < .9) { lo = 1 - x * 1.06; hi = 1 - x * .94; }
        for (int k = 0; k < 40; k++) { D m1 = lo + (hi - lo) * .382, m2 = hi - (hi - lo) * .382; if (J(m1) < J(m2)) hi = m2; else lo = m1; }
        gn[i] = std::min(best, J((lo + hi) / 2)) / z[i];
      } });
    return gn; }
};
static D ramp(D x) { const D a = .01, b = 7.4, y = std::min(1., std::max(0., std::log(x / a) / std::log(b / a))); return .5 - .5 * std::cos(3.14159265358979 * y); }
static void propose(Cert& C1, Cert& C, D K0, const std::function<D(D)>& T) {
  DP S; const int n = S.n; vector<D> g(n), g1(n); const D Atop = 135, v = std::sqrt(Atop), slack = .1, sl1 = .04; C.d = {D1};
  for (int i = 0; i < n; i++) { D x = v * S.z[i]; g[i] = (x / (1 + x / 2) + 50 * x / (1 + x) + 2.9 * x / Atop) / v / S.z[i]; }  // any increasing function will do
  while (C.d.back() < 400) { D d = C.d.back(), e = d * (1 + (d < .2 ? .001 : std::min(.004, .001 * std::pow(d / .2, .4)))); if (d < K0 && e > K0 * .9995) e = K0; C.d.push_back(e); }
  size_t k0 = std::find(C.d.begin(), C.d.end(), K0) - C.d.begin(); C1.d.assign(C.d.begin(), C.d.begin() + k0 + 1);
  auto store = [&](Cert& c, const vector<D>& G, D a) { D u = std::sqrt(a); vector<D> w; for (D d : c.d) w.push_back(u * S.at(G, d / u)); c.A.push_back(a); c.W.push_back(w); };
  for (D a = Atop; a > AL; a -= DAC) {
    D u = std::sqrt(a);
    if (a == AH) { for (int i = 0; i < n; i++) { D x = u * S.z[i], r = (1 / g[i] - 1) / x; g1[i] = x >= K0 ? g[i] : std::min(1 / (1 + (.5005 + (r - .5005) * ramp(x)) * x), .9995 * T(x) / x); } store(C1, g1, AH); C1.W.back()[k0] -= 2e-9; }
    vector<D> h1, h = S.step(a, a - DAC, [&](D zz) { return S.at(g, zz); }, slack, slack, .45);
    if (a <= AH) h1 = S.step(a, a - DAC, [&](D zz) { return u * zz >= K0 ? S.at(g, zz) : S.at(g1, zz); }, sl1, slack, .45);
    g = h; g1 = h1.empty() ? g1 : h1; if (a - DAC <= 100) store(C, g, a - DAC);
    if (a <= AH) { store(C1, g1, a - DAC); C1.W.back()[k0] = std::min(C1.W.back()[k0], C.W.back()[k0] - 2e-9); } }
  for (Cert* c : {&C, &C1}) { std::reverse(c->A.begin(), c->A.end()); std::reverse(c->W.begin(), c->W.end()); }
  size_t m = C.d.size() - 1; for (auto& w : C.W) C.q.push_back(.92 * (w[m] - w[m - 1]) / (C.d[m] - C.d[m - 1]));
}
// lower bound of min_{x>0} x^2 + be x + p/x - R for p > 0: the function is convex with second derivative >= 2
static D minF(I be, I p, I R) {
  D b = be.lo, q = p.lo, x = std::sqrt(q / std::max(b, .05 * std::cbrt(q)));
  for (int k = 0; k < 60; k++) { D gg = 2 * x + b - q / x / x, nx = x - gg / (2 + 2 * q / x / x / x); nx = nx > x / 3 ? nx : x / 3; if (std::fabs(nx - x) <= 1e-15 * x) break; x = nx; }
  I X(x), f1 = I(2) * X + be - p / sq(X);
  return (sq(X) + be * X + p / X - R - sq(f1) * I(.25)).lo;
}
static void W3(I d, I A, int J, I& W, I& WD) {  // W_J and its D-derivative
  I h = d / A, s = (A - dec(1, 10)) / (A + dec(1, 10)), q = I(1) + I(16) * h + I(J) * sq(h), E = d * (I(2) + I(7) * d) / I(56) / q;
  I dd = I(2) + dec(2, 5) * h + E, dD = dec(2, 5) / A + (I(2) + I(14) * d) / I(56) / q - E * (I(16) + I(2 * J) * h) / q / A, n = dd + s * d;
  W = d / (I(1) + s * d / dd); WD = (sq(dd) + s * sq(d) * dD) / sq(n);
}
struct Tabs { vector<D> d, lam, iA; vector<vector<D>> T; };
// (C1) on all cells [d_i,d_{i+1}] x [A_j,A_{j+1}]: eight corners.  Returns lower bounds of F over all cells and over the cells reaching D>=1
static bool cornercheck(const Cert& C, D& fall, D& f1) {
  const size_t n = C.d.size() - 1, m = C.A.size() - 1; vector<D> r1(m, 1e300), r2(m, 1e300);
  parallel(m, [&](int j) {
    STAGE = "certificate"; D a0 = C.A[j], a1 = C.A[j + 1]; if (!(a0 < a1)) { r1[j] = -1; return; }
    I idA = I(1) / (I(a1) - I(a0)), ia[2] = {I(1) / I(a0), I(1) / I(a1)};
    for (size_t i = 0; i < n; i++) {
      I d[2] = {I(C.d[i]), I(C.d[i + 1])}, w[2][2], p[2], wa[2]; if (!(C.d[i] < C.d[i + 1])) { r1[j] = -1; return; }
      for (int f = 0; f < 2; f++) { w[f][0] = I(C.W[j + f][i]); w[f][1] = I(C.W[j + f][i + 1]); p[f] = (w[f][1] - w[f][0]) / (d[1] - d[0]); if (!(p[f].lo > 0)) { r1[j] = -2; return; } }
      for (int e = 0; e < 2; e++) wa[e] = (w[1][e] - w[0][e]) * idA;
      for (int e = 0; e < 2; e++) for (int f = 0; f < 2; f++) for (int k = 0; k < 2; k++) {
        I be = d[e] - I(1) + sq(d[0]) * ia[k], R = p[f] * (I(1) - d[e] * ia[k]) + w[f][e] * (I(1) + ia[k]) - I(2) * wa[e];
        D r = minF(be, p[f], R); r1[j] = mn(r1[j], r); if (C.d[i + 1] >= 1) r2[j] = mn(r2[j], r);
      }
    } });
  fall = *std::min_element(r1.begin(), r1.end()); f1 = *std::min_element(r2.begin(), r2.end()); return fall > 0;
}
// (C3) W1 = D/(1+R D) on 0<D<=1/20, 12<=A<=49: R(t,A), t = ln D, is bilinear on a grid and constant for t <= t_0.
// R is computed backwards from a ramp at A = 49 by an explicit scheme (floating point); the inequality 4ac > b^2 is checked at the corners of each cell.
static int TEST = 0;  // 1-4: damage one number on purpose (negative control)
static bool smalld(const Cert& C, D marg, D& Rmax, D& jump) {
  STAGE = "small D"; const int nt = 6000, sub = 20; const D t1 = std::log(D1), t0 = t1 - 18, dt = (t1 - t0) / nt; const size_t m = C.A.size() - 1;
  vector<D> R(nt + 1), Q(nt + 1); D rb = (D1 / C.W[m][0] - 1) / D1; for (int i = 0; i <= nt; i++) R[i] = i == nt ? rb : .5005 + (rb - .5005) * ramp(std::exp(t0 + i * dt)) / ramp(D1) + .025 * (nt - i) * dt * std::exp(-(nt - i) * dt / .2);
  D j0 = 0, j1 = 0;
  vector<I> Dn(nt + 1), tn(nt + 1); for (int i = 0; i <= nt; i++) { D t = i == nt ? t1 : t0 + i * dt; tn[i] = i == nt ? ilog(I(D1)) : I(t); Dn[i] = iexp(I(t)); }
  if (!need(rb >= .5 && *std::min_element(R.begin(), R.end()) >= .5 && Dn[nt].hi >= D1 * (1 - 1e-15), "(C3) start")) return false;
  Dn[nt] = hull(Dn[nt], I(D1)); vector<char> bad(9); bool ok = true; D worst = 1e300;
  for (size_t j = m; j-- > 0;) for (int s = sub; s-- > 0;) {
    D al = C.A[j], ah = C.A[j + 1], A1 = s == sub - 1 ? ah : al + (ah - al) * (s + 1) / sub, A0 = s ? al + (ah - al) * s / sub : al;
    // W1(D1,.) is linear on [al,ah]; the boundary value of R is the interval function r_b(A) = (D1/W-1)/D1, matched below
    for (int i = 0; i < nt; i++) {
      D d = std::exp(t0 + i * dt), r = R[i], u = i ? (R[i + 1] - R[i]) / dt : 0, P = 1 + r * d, B = 2 * r + r * r * d + P * P * (1 + d / A1);
      D RA = .5 * (r * P + (P * P - r) / A1 - u / A1 - (B + u) * (B + u) / (4 * (1 + P * P - u * d)) - marg / A1); Q[i] = R[i] - (A1 - A0) * RA; }
    D w = C.W[j][0] + (C.W[j + 1][0] - C.W[j][0]) * ((A0 - al) / (ah - al)); Q[nt] = s ? (D1 / w - 1) / D1 : (D1 / C.W[j][0] - 1) / D1;
    { // W1(D1,.) from the table (linear in A) against D1/(1+R D1) (R linear in A): value and derivative of the difference
      I iw = I(1) / (I(ah) - I(al)), sl = (I(C.W[j + 1][0]) - I(C.W[j][0])) * iw, P = I(1) + I(D1) * hull(I(Q[nt]), I(R[nt])), RA = (I(R[nt]) - I(Q[nt])) / (I(A1) - I(A0));
      I c = I(C.W[j][0]) + sl * (I(A0) - I(al)) - I(D1) / (I(1) + I(D1) * I(Q[nt])), e = sl + sq(I(D1)) * RA / sq(P);
      j0 = std::max(j0, std::max(std::fabs(c.lo), std::fabs(c.hi))); j1 = std::max(j1, std::max(std::fabs(e.lo), std::fabs(e.hi))); }
    if (TEST == 4 && j == m / 2 && s == 5) Q[nt / 2] += 1e-4;
    vector<D> wst(NTH, 1e300); I dA = I(A1) - I(A0), ia[2] = {I(1) / I(A0), I(1) / I(A1)};
    std::vector<std::thread> T;
    for (int q = 0; q < NTH; q++) T.emplace_back([&, q] { for (int i = (long)nt * q / NTH; i < (long)nt * (q + 1) / NTH; i++) {
      I d(i ? Dn[i].lo : 0, Dn[i + 1].hi), idt = I(1) / (tn[i + 1] - tn[i]);
      D rl = std::min(std::min(R[i], R[i + 1]), std::min(Q[i], Q[i + 1])), rh = std::max(std::max(R[i], R[i + 1]), std::max(Q[i], Q[i + 1])); if (!(rl > 0)) { wst[q] = -1; continue; }
      I r(rl, rh), iA(ia[1].lo, ia[0].hi), u[2] = {(I(Q[i + 1]) - I(Q[i])) * idt, (I(R[i + 1]) - I(R[i])) * idt}, uu = hull(u[0], u[1]);
      if (i == 0) uu = hull(uu, I(0));  // the part D <= exp(t_0), where R_t = 0
      I g = I(2) * r + sq(r) * d, P2 = I(1) + d * g, c1 = sq(r) + g * iA, b1 = sq(r) + g + P2 * iA, a = I(2) + d * (g - uu);
      if (!((uu * d).hi < 1)) { wst[q] = -1; continue; }
      for (int e = 0; e < 2; e++) { I RA = (I(R[i + e]) - I(Q[i + e])) / dA; for (int f = 0; f < 2; f++) for (int k = 0; k < 2; k++) for (int z = 0; z < (i ? 1 : 2); z++) {
        I rr(f ? R[i + e] : Q[i + e]), v = z ? I(0) : u[f], b = I(1) + I(2) * rr + v + d * b1, c = rr + (I(1) - rr - v) * ia[k] - I(2) * RA + d * c1;
        D x = b.lo > 0 && a.lo > 0 && c.lo > 0 ? (I(4) * I(a.lo) * I(c.lo) - sq(b)).lo : -1; wst[q] = mn(wst[q], x); } } } });
    for (auto& t : T) t.join();
    D x = *std::min_element(wst.begin(), wst.end());
    worst = std::min(worst, x); R = Q;
  }
  Rmax = *std::max_element(R.begin(), R.end()); jump = j0; printf("(C3) D<=1/20: min 4ac-b^2 = %.3e, max R(.,12) = %.4f, mismatch at D=1/20: %.1e, derivative %.1e\n", worst, Rmax, j0, j1);
  return need(worst > 0 && Rmax <= .49 && j0 <= 1e-10 && j1 <= 1e-8 && ok, "(C3)");
}
static bool checkcert(const Cert& C1, const Cert& C, const Tabs& Tb, D K0) {
  STAGE = "certificate"; const size_t n = C.d.size() - 1, m = C.A.size() - 1, m1 = C1.A.size() - 1, n1 = C1.d.size() - 1;
  bool ok = C.d[0] == D1 && C.A[0] == AL && C.A[m] == 100 && m1 < m && C1.A[m1] == AH && C1.d[n1] == K0;
  for (size_t j = 0; ok && j <= m1; j++) ok = C1.A[j] == C.A[j] && C1.W[j][n1] <= C.W[j][n1] - 1e-9;  // W1(K0,.) < W(K0,.)
  for (size_t i = 0; ok && i <= n1; i++) ok = C1.d[i] == C.d[i];
  if (!need(ok, "certificate domain; W1 <= W at D = K0")) return false;
  D a, b; ok = need(cornercheck(C1, a, b) && a >= 1e-7, "(C1) for W1"); printf("(C1) W1: min F on %zu x %zu cells %.3e\n", n1, m1, a);
  ok = ok & need(cornercheck(C, a, b) && b >= 5e-4, "(C1)"); printf("(C1) min F on %zu x %zu cells %.3e;  for D>=1: %.3e\n", n, m, a, b);
  vector<D> f3(m, 1e300), f4(m, 1e300);
  parallel(m, [&](int j) {
    STAGE = "certificate"; D a0 = C.A[j], a1 = C.A[j + 1]; I idA = I(1) / (I(a1) - I(a0)), ia[2] = {I(1) / I(a0), I(1) / I(a1)};
    // (C2) D >= d_n: W = W_n + q (D-d_n), s = 1/D
    for (int b = 0; b < 16; b++) {
      I s = hull(I((D)b) / I(16) * (I(1) / I(C.d[n])), I((D)(b + 1)) / I(16) * (I(1) / I(C.d[n])));
      I ws = (I(C.W[j + 1][n]) - I(C.W[j][n])) * idA, qs = (I(C.q[j + 1]) - I(C.q[j])) * idA, dn1 = I(1) - I(C.d[n]) * s; dn1.lo = std::max(dn1.lo, 0.);
      for (int f = 0; f < 2; f++) for (int k = 0; k < 2; k++) {
        I q(C.q[j + f]); if (!(q.lo > 0)) { f3[j] = -1; return; }
        I r = I(2) * isqrt(q * (ia[k] + s - sq(s))) + q * (ia[k] - s) - (I(C.W[j + f][n]) * s + q * dn1) * (I(1) + ia[k]) + I(2) * (ws * s + qs * dn1);
        f3[j] = mn(f3[j], r.lo);
      }
    }
    // (C4) comparison function D/(1+rD) for D <= 1/20, W(1/20,.) linear on the cell: F >= -.001
    const int NA = 8, ND = 20; I w0(C.W[j][0]), w1(C.W[j + 1][0]), wp = (w1 - w0) * idA;
    for (int s = 0; s < NA; s++) {
      I t = hull(I(s) / I(NA), I(s + 1) / I(NA)), A = I(a0) + t * (I(a1) - I(a0)), w = w0 + t * (w1 - w0), r = (I(D1) / w - I(1)) / I(D1), rp = -wp / sq(w);
      for (int b = 0; b < ND; b++) {
        I d = hull(I(b) * I(D1) / I(ND), I(b + 1) * I(D1) / I(ND)), P = I(1) + r * d, P2 = sq(P);
        I B = I(2) * r + sq(r) * d + P2 * (I(1) + d / A), c = r * P + (P2 - r) / A - I(2) * rp;
        if (!(c.lo > 0 && r.lo > 0)) { f4[j] = -1; return; }
        f4[j] = mn(f4[j], (sq(d) / P2 * I(mn(0., (c - sq(B) / (I(4) * (I(1) + P2))).lo))).lo);
      }
    } });
  D m3 = *std::min_element(f3.begin(), f3.end()), m4 = *std::min_element(f4.begin(), f4.end());
  printf("(C2) D>=%.1f: min F/D %.3e\n(C4) D<=1/20: F >= %.3e\n", C.d[n], m3, m4);
  ok = need(m3 >= .001 && m4 >= -.001, "(C2),(C4)") && ok;
  D Rm, jm; ok = smalld(C1, .06, Rm, jm) && ok;
  // (C5) A = 12: W1 >= W_3 for 1/20 <= D <= K0, W >= W_3 for D >= K0
  D g4 = 1e300; I A12(AL), W, WD;
  for (size_t i = 0; i < n; i++) {
    const vector<D>& w = i < n1 ? C1.W[0] : C.W[0];
    I d0(C.d[i]), d1(C.d[i + 1]), dc(.5 * (C.d[i] + C.d[i + 1])), p = (I(w[i + 1]) - I(w[i])) / (d1 - d0), X(C.d[i], C.d[i + 1]);
    I Wc, t; W3(dc, A12, 3, Wc, t); W3(X, A12, 3, t, WD);
    I diff = I(w[i]) + p * (dc - d0) - Wc + (p - WD) * (X - dc); g4 = mn(g4, diff.lo); }
  ok = need(g4 > 1e-9 && C.W[0][n] >= 23 && C.q[0] >= .04 && C.d[n] >= 400, "(C5) start at A=12") && ok;
  // (C6) A = 49: W1 <= T(.,lambda) for lambda <= 49/1152, D <= K0
  size_t l = 0; while (l < Tb.lam.size() && Tb.lam[l] < AH / 1152 + 1e-9) l++;
  D g5 = 1e300; 
  for (size_t i = 0; i < n1; i++) {  // T increasing: compare W1(d_{i+1}) with T(d_i)
    size_t k = std::upper_bound(Tb.d.begin(), Tb.d.end(), C.d[i]) - Tb.d.begin() - 1; const vector<D>& T = Tb.T[l];
    I t = I(T[k]) + (I(T[k + 1]) - I(T[k])) / (I(Tb.d[k + 1]) - I(Tb.d[k])) * (I(C.d[i]) - I(Tb.d[k])); g5 = mn(g5, dn(t.lo - C1.W[m1][i + 1]));
  }
  ok = need(g5 > 1e-5, "(C6) handover at A=49") && ok;
  // (C7) A = 100: W <= min(W_0, 13/5+3h)
  D g6 = 1e300; I A100(100), r100 = (I(D1) / I(C.W[m][0]) - I(1)) / I(D1);
  for (size_t i = 0; i < n; i++) { W3(I(C.d[i]), A100, 0, W, WD); I b = dec(13, 5) + I(3) * I(C.d[i]) / A100; g6 = mn(g6, dn(mn(W.lo, b.lo) - C.W[m][i + 1])); }
  ok = need(g6 > 0 && r100.lo >= .5 && C.q[m] <= .03, "(C7) handover at A=100") && ok;
  printf("(C5) %.3e  (C6) %.3e  (C7) %.3e   K0=%.3f lambda node %.5f\n", g4, g5, g6, K0, Tb.lam[l]);
  return ok;
}

// ---------- 1. tables T(D,lambda) ----------
static const D KEYS[7] = {.05, 7.5, 8.5, 10, 14, 28, 40};
static D slack0(D d) { return std::min(3e-8 * std::pow(d / D1, 3), 1e-4); }
static D minslope(D d, D dl, D w, D lam, D iA, D allow, bool& ok) {  // smallest p; floating point
  D lo = 0; ok = true;
  for (D ia : {0., iA}) {
    auto g = [&](D x) { return -(lam * (x * x - x - x * std::log(x)) + d * x + x * x - x - w - slack0(d) + ia * (dl * dl * x - w - 3.05e-4 - allow)) / (1 / x - 1 + ia * d); };
    D bx = .5, bg = -1e300; for (int k = 0; k < 160; k++) { D x = std::exp(-11 + 11. * k / 160); D t = g(x); if (t > bg) { bg = t; bx = x; } }
    for (int k = 1; k <= 60; k++) { D x = 1 - d * 2 * k / 60; if (x > .02) { D t = g(x); if (t > bg) { bg = t; bx = x; } } }
    D w2 = std::min(.05 * bx, d * bx / 15), a = bx - w2, b = std::min(bx + w2, 1 - 1e-9); if (bx < .8) { a = bx * .93; b = bx * 1.07; }
    for (int k = 0; k < 40; k++) { D m1 = a + (b - a) * .382, m2 = b - (b - a) * .382; if (g(m1) > g(m2)) b = m2; else a = m1; }
    lo = std::max(lo, std::max(bg, g((a + b) / 2)));
  }
  return lo;
}
static Tabs maketabs(const vector<D>& k, const vector<D>& Kup) {  // nodes lambda_0=0, lambda_{j+1}=k_j^2; table j is needed up to Kup[j]
  Tabs B; B.d.push_back(D1);
  for (int s = 0; s < 6; s++) { int n = (int)std::ceil(std::log(KEYS[s + 1] / KEYS[s]) / .004); for (int i = 1; i <= n; i++) B.d.push_back(i == n ? KEYS[s + 1] : KEYS[s] * std::exp(std::log(KEYS[s + 1] / KEYS[s]) * i / n)); }
  B.lam.push_back(0); for (D x : k) B.lam.push_back(x * x);
  int m = B.lam.size(); size_t n = B.d.size();
  for (D l : B.lam) B.iA.push_back(l > 0 ? std::min(iAH.hi, up(1 / dn(1152 * l))) : iAH.hi);  // upper bound of 1/A for lambda >= l
  vector<vector<D>> al(m, vector<D>(n, 0));
  for (int pass = 0; pass < 3; pass++) {
    vector<vector<D>> T(m);
    parallel(m, [&](int j) {
      D w = D1 / (1 + D1 / (2 + D1 * (2 + 7 * D1) / 56)), ia = B.iA[std::max(0, j - 1)], lam = B.lam[j]; T[j].push_back(w);
      for (size_t i = 0; i + 1 < n && B.d[i] < Kup[j]; i++) {
        bool ok; D d0 = B.d[i], d1 = B.d[i + 1], p = minslope(d0, d0, w, lam, ia, al[j][i], ok);
        for (int it = 0; it < 4; it++) p = std::max(p, minslope(d1, d0, w + p * (d1 - d0), lam, ia, al[j][i + 1], ok));
        if (!(p < 1e3)) { printf("   table %d stops at D=%.3f\n", j, d0); break; }
        w += p * (d1 - d0) * (1 + 1e-12); T[j].push_back(w);
      } });
    if (pass < 2) for (int j = 1; j < m; j++) for (size_t i = 0; i < n; i++) {
      D a = 0; for (int s = -1; s <= 0; s++) if (j + s >= 0 && j + s + 1 < m && i < T[j + s].size() && i < T[j + s + 1].size()) a = std::max(a, std::fabs(T[j + s][i] - T[j + s + 1][i]) / (B.lam[j + s + 1] - B.lam[j + s]));
      if (i > 0 && a == 0) a = al[j][i - 1] / (2.1 * B.lam[j]);
      al[j][i] = 2.1 * B.lam[j] * a;
    }
    B.T = T;
  }
  return B;
}
static bool checktabs(const Tabs& B, const vector<D>& Kc) {  // cell j: [lam_j, lam_{j+1}], D <= Kc[j]; last cell: lambda >= 4 (constant table)
  int m = B.lam.size(); vector<char> bad(m, 9);  // 9 = not checked
  I dinf = I(2) + dec(1, 20) * (I(2) + I(7) * dec(1, 20)) / I(56), w1 = dec(1, 20) / (I(1) + dec(1, 20) / dinf);
  parallel(m, [&](int j) {
    STAGE = "table"; bool last = j == m - 1; const vector<D>& T0 = B.T[j]; const vector<D>& T1 = last ? T0 : B.T[j + 1]; I l0(B.lam[j]), l1(last ? B.lam[j] : B.lam[j + 1]);
    if (!(std::fabs((I(T0[0]) - w1).lo) < 1e-12 && std::fabs((I(T0[0]) - w1).hi) < 1e-12 && T0[0] == T1[0]) || !(last || l0.lo < l1.lo)) { bad[j] = 1; return; }
    for (size_t i = 0; i + 1 < B.d.size() && B.d[i] < Kc[j]; i++) {
      if (i + 1 >= T0.size() || i + 1 >= T1.size()) { bad[j] = 2; return; }
      I d0(B.d[i]), d1(B.d[i + 1]);
      for (int f = 0; f < (last ? 1 : 2); f++) {
        const vector<D>& T = f ? T1 : T0; I lam = f ? l1 : l0, p = (I(T[i + 1]) - I(T[i])) / (d1 - d0); if (!(p.lo > 0)) { bad[j] = 3; return; }
        for (int e = 0; e < 2; e++) {
          I d = e ? d1 : d0, W(T[i + e]), lt = last ? I(0) : lam * (I(T1[i + e]) - I(T0[i + e])) / (l1 - l0);
          if (!last && !(T1[i + e] <= T0[i + e])) { bad[j] = 4; return; }  // T nonincreasing in lambda
          for (int k = 0; k < 2; k++) {
            I iA = k ? I(B.iA[j]) : I(0), al = I(1) + lam, be = d - I(1) - lam + iA * sq(d0), R = p + W - iA * (d * p - W + I(2) * lt) + I(1e-9) + dec(3, 10000) * iA;
            if (!posx(al, be, lam, p, R)) { bad[j] = 5; printf("   table cell %d (lambda=%.6f) fails at D=%.4f\n", j, lam.lo, d.lo); return; }
          }
        }
      }
    }
    bad[j] = 0; });
  for (int j = 0; j < m; j++) if (bad[j]) { printf("   FAILED: table cell %d, code %d\n", j, bad[j]); return false; }
  return true;
}
static D val(const Tabs& B, int j, D K) { size_t i = std::find(B.d.begin(), B.d.end(), K) - B.d.begin(); if (i >= B.T[j].size()) { printf("table %d does not reach %g\n", j, K); exit(2); } return B.T[j][i]; }
// upper bound of T(K,lam)(1+1/A) - 2 lam T_lam/A + |c| terms over all lambda >= lam_j
static D wbar(const Tabs& B, int j, D K) {
  I iA(B.iA[j]); D r = 0, w = 0;
  for (int i = j; i < (int)B.lam.size(); i++) {
    w = std::max(w, val(B, i, K));
    if (i + 1 < (int)B.lam.size()) r = std::max(r, (I(2) * I(B.lam[i + 1]) * (I(val(B, i, K)) - I(val(B, i + 1, K))) / (I(B.lam[i + 1]) - I(B.lam[i])) * I(B.iA[i])).hi);
  }
  return (I(w) * (I(1) + iA) + I(r) + dec(3, 10000) * iA + I(1e-9)).hi;
}

// ---------- 3. averaged loss and payment ----------
static bool avgloss(I K, I Wb, I C, I kJ, I kmu, I eta, I lag, I iA, D qmin, D& Qout) {
  STAGE = "averaged loss";
  auto q = [&](I d) { return I(2) * isqrt(C * (d - I(1))) - C * (I(1) + d - K) - Wb; };
  I s(0), h = I(1) / I(200), qK = q(K), ed(1);
  if (!need(kmu.lo >= 1 && C.hi <= 3.5 && Wb.hi <= 3.5, "slope of the majorant")) return false;
  for (int i = 0; i < 8000; i++) {  // t in [0,40], right end points
    I t = I((D)(i + 1)) * h, cap = (I(1) + t * iA) * (K + kJ + kmu * (iexp(eta * (t + lag)) - I(1)) / eta - t);
    I c(std::max(cap.hi, K.hi)), en = iexp(-t), g(mn(qK.lo, q(c).lo));
    s = s + (ed - en) * g; ed = en;
  }
  s = s - I(1e-9);  // t>40, by hand
  Qout = s.lo;
  return need(s.lo > qmin, "averaged loss below the bound used in the text");
}
static bool pay(I K, I Wb, I C, I s0, I iA, D Wmax) {
  I om = iexp(-s0), k1 = K - I(1), a = (k1 - Wb) * (I(1) - iA) - C * s0, b = (k1 - Wb) * (I(1) - iA) * (I(1) - om) + k1 * s0 * om - C * s0 - I(Wmax) * om;
  return need((k1 - Wb).lo > 0 && Wb.hi <= Wmax && a.lo > 0 && b.lo > 0, "payment condition");
}

int main(int argc, char** argv) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  if (argc < 2) return 2;
  if (argc > 2) NTH = atoi(argv[2]);
  if (NTH < 1) { printf("the number of threads must be at least 1\n"); return 2; }
  const int m = argc > 3 ? atoi(argv[3]) : 40; if (argc > 4) TEST = atoi(argv[4]);
  FILE* f = fopen(argv[1], "r"); if (!f) return 2;
  vector<vector<D>> R; D a[6];
  while (fscanf(f, "%lf %lf %lf %lf %lf %lf", a, a + 1, a + 2, a + 3, a + 4, a + 5) == 6) R.push_back(vector<D>(a, a + 6));
  const D WM = 3.5, K0 = 7.5; const I s0(.5), eta = dec(1, 50); int n = R.size(); bool all = true, ok = n > 0 && R[0][0] == .0012 && R[n - 1][1] == 2;
  // (V0) the cells cover [1e-6 (double .001^2), 4]; K nondecreasing in {7.5,...,40}
  D Kp = K0; for (int i = 0; ok && i < n; i++) { ok = (i == 0 || R[i][0] == R[i - 1][1]) && R[i][0] < R[i][1] && R[i][4] >= Kp && std::find(KEYS + 1, KEYS + 7, R[i][4]) != KEYS + 7; Kp = R[i][4]; }
  if (!need(ok, "(V0) cells")) return 1;
  // cells of the tables: 0 = [0,lam_1], i+1 = line i, last = [4,infinity)
  vector<D> k, Kc{K0}, Kup; k.push_back(R[0][0]); for (auto& r : R) { k.push_back(r[1]); Kc.push_back(r[4]); } Kc.push_back(40);
  for (size_t j = 0; j < Kc.size(); j++) Kup.push_back(Kc[j]);
  Tabs B = maketabs(k, Kup); if (TEST == 3) B.T[60][700] -= 1e-5; int M = B.lam.size(); if (!need(B.lam[M - 1] == 4, "last node")) return 1;
  bool t = checktabs(B, Kc); printf("(V1) %d tables, %zu D-steps: %s\n", M, B.d.size() - 1, t ? "OK" : "FAIL"); if (!t) return 1;
  Cert C1, C2; size_t l = 0; while (B.lam[l] < AH / 1152 + 1e-9) l++;
  propose(C1, C2, K0, [&](D x) { if (x <= D1) return x; size_t i = std::min((size_t)(std::upper_bound(B.d.begin(), B.d.end(), x) - B.d.begin()), B.T[l].size() - 1); return B.T[l][i - 1] + (B.T[l][i] - B.T[l][i - 1]) * (x - B.d[i - 1]) / (B.d[i] - B.d[i - 1]); }); if (TEST == 1) C1.W[300][1500] += 1e-5;
  if (argc > 5) {  // write the stored numbers: each vector is preceded by its length
    auto dv = [](FILE* o, const vector<D>& v) { D len = v.size(); fwrite(&len, 8, 1, o); fwrite(v.data(), 8, v.size(), o); };
    std::string dir(argv[5]); FILE* o = fopen((dir + "/tabs.bin").c_str(), "wb"); if (!o) return 2;
    dv(o, B.d); dv(o, B.lam); for (auto& u : B.T) dv(o, u); fclose(o);
    o = fopen((dir + "/cert.bin").c_str(), "wb"); if (!o) return 2;
    for (Cert* c : {&C1, &C2}) { dv(o, c->d); dv(o, c->A); for (auto& w : c->W) dv(o, w); } fclose(o); }
  if (TEST == 2) C2.W[700][2000] -= 1e-4;
  all = checkcert(C1, C2, B, K0) && all;
  vector<D> Wb(M); D Wmax = 0; for (int j = 0; j < M; j++) Wmax = std::max(Wmax, Wb[j] = wbar(B, j, Kc[j]));
  printf("W_max = %.4f\n", Wmax); all = need(Wmax <= WM, "W_max <= 3.5") && all;
  { D Q = 0; I C0 = dec(3, 2); ok = avgloss(I(K0), I(Wb[0]), C0, dec(3, 100), I(2), eta, dec(1, 1000), iAH, .1, Q) && pay(I(K0), I(Wb[0]), C0, s0, iAH, WM);
    printf("SMALL lambda<=.0012^2: Wbar=%.4f averaged loss %.4f %s\n", Wb[0], Q, ok ? "OK" : "FAIL"); all = ok && all; }
  { D mg = 0; I iA(B.iA[M - 1]); ok = need(Wb[M - 1] <= .175 && iA.hi <= 1. / 4600, "Wbar<=.175 for lambda>=4") && pay(I(40), I(Wb[M - 1]), dec(1, 10), s0, iA, WM);
    CellPar P{I(2.), I(2.), dec(3, 5), I(8.), s0, I(40), I(1. / 4600), dec(1, 100), 4., true}; ok = ok && contact(P, mkgrid(m, 17), m, mg);
    printf("LARGE lambda>=4: Wbar=%.4f contact margin %.4f %s\n", Wb[M - 1], mg, ok ? "OK" : "FAIL"); all = ok && all; }
  Grid G1 = mkgrid(m, 17), G2 = mkgrid(2 * m, 17), G3 = mkgrid(3 * m, 17), G6 = mkgrid(6 * m, 17);
  vector<char> res(n, 0); vector<D> q1(n), q2(n);
  parallel(n, [&](int i) {
    I l0(B.lam[i + 1]), l1(B.lam[i + 2]), J0(R[i][2]), mu0(R[i][3]), K(R[i][4]), Cc(R[i][5]), iA(B.iA[i + 1]), kl(isqrt(l0).lo), ku(isqrt(l1 * dec(1152, 1151)).hi);
    I lag = l1 + K / I(1152); D U0 = kl.lo < .03 ? 5.5 : kl.lo < .06 ? 5 : kl.lo < .13 ? 4 : 5, Q = 0, mg = 0; int mm = kl.lo < .0025 ? 6 : kl.lo < .01 ? 3 : kl.lo < .03 ? 2 : 1;
    bool g = avgloss(K, I(Wb[i + 1]), Cc, ku * J0, ku / mu0, eta, lag, iA, .02, Q) && pay(K, I(Wb[i + 1]), Cc, s0, iA, WM);
    STAGE = "left control";
    g = g && need((kl / mu0).lo >= 1.25 && (ku / mu0).hi <= 4 && (K * iA).hi <= .15307 && (s0 * iA).hi <= .01021 && mu0.hi <= .65 && ku.hi <= 2.001 && J0.hi <= 16, "kappa/mu0 >= 5/4, K/A <= .1531");
    g = g && need((dec(1001, 1000) * eta * sstar(I(23) * ku, K, s0, iA) - (kl / mu0 - I(1))).hi < 0, "left control is worst at g=1");
    CellPar P{kl, ku, mu0, J0, s0, K, iA, eta, U0, false};
    g = g && contact(P, mm == 1 ? G1 : mm == 2 ? G2 : mm == 3 ? G3 : G6, mm * m, mg);
    res[i] = g; q1[i] = Q; q2[i] = mg / R[i][0];
    if (!g) printf("cell %d kappa %.5f FAILED\n", i, R[i][0]); });
  int bad = 0; D mq = 1e9, mc = 1e9; for (int i = 0; i < n; i++) { bad += !res[i]; mq = std::min(mq, q1[i]); mc = std::min(mc, q2[i]);
    if (i % 10 == 0 || !res[i]) printf("  cell %3d kappa in [%.5f,%.5f] K=%4.1f Wbar=%.4f averaged loss %.4f contact/kappa %.4f %s\n", i, R[i][0], R[i][1], R[i][4], Wb[i + 1], q1[i], q2[i], res[i] ? "OK" : "FAIL"); }
  printf("(V2)-(V4): %d cells, %d failures, smallest averaged loss %.4f, smallest contact margin/kappa %.4f\n", n, bad, mq, mc);
  all = all && !bad; printf("%s\n", all ? "ALL CHECKS ACCEPTED" : "SOME CHECK FAILED");
  return all ? 0 : 1;
}
