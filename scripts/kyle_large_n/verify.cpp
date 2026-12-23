// Rigorous verifier (outward-rounded interval arithmetic) for the finite checks in theorem.tex.
// Usage: ./verify params.txt [part mod [m]]   m = grid points per unit in the contact step (default 40).
// Each cell line: kl kh J0 mu0 K C   (s0 = 1/2, eta = 1/100)
// Every accepted inequality is an interval statement; floating-point search only proposes candidates.
// Do NOT compile with -ffast-math.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
using std::vector;
typedef double D;

// ---------- intervals ----------
static inline D dn(D r) { return r - std::fabs(r) * 2.220446049250313e-16 - 1e-300; }
static inline D up(D r) { return r + std::fabs(r) * 2.220446049250313e-16 + 1e-300; }
struct I {
  D lo, hi;
  I() : lo(0), hi(0) {}
  I(D a) : lo(a), hi(a) {}
  I(D a, D b) : lo(a), hi(b) {}
};
static inline I operator+(I a, I b) { return I(dn(a.lo + b.lo), up(a.hi + b.hi)); }
static inline I operator-(I a, I b) { return I(dn(a.lo - b.hi), up(a.hi - b.lo)); }
static inline I operator-(I a) { return I(-a.hi, -a.lo); }
static inline I operator*(I a, I b) {
  D p = a.lo * b.lo, q = a.lo * b.hi, r = a.hi * b.lo, s = a.hi * b.hi;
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
static const char* STAGE = "";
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
static I isqrt(I a) { return I(dn(std::sqrt(a.lo)), up(std::sqrt(a.hi))); }
static const I SQ2PI(2.5066282746310002, 2.5066282746310011);
static I phi(I x) { return iexp(-(sq(x) * I(.5))) / SQ2PI; }

static bool need(bool ok, const char* what) {
  if (!ok) printf("   FAILED: %s\n", what);
  return ok;
}

// ---------- 1. certificate table ----------
static const D D1 = 0.05, IA0 = 1e-4, SLACK = 4e-8;
struct Tab { vector<D> d, w, p; };
static D slopef(D d, D w, D lam, D slack, bool& ok) {
  static vector<D> X, LX;
  if (X.empty()) for (int i = 0; i <= 4000; i++) { D l = -13 + 16. * i / 4000; LX.push_back(l); X.push_back(std::exp(l)); }
  D lo = 0, hi = 1e18;
  for (D iA : {0., IA0})
    for (size_t i = 0; i < X.size(); i++) {
      D x = X[i], b = lam * (x * x - x - x * LX[i]) + d * x + x * x - x - w - slack + iA * (d * d * x * .99 - w), c = 1 / x - 1 + iA * d;
      if (c > 1e-6) lo = std::max(lo, -b / c); else if (c < -1e-6) hi = std::min(hi, b / (-c));
    }
  // Newton steps on the active constraint, both values of 1/A
  for (int it = 0; it < 40; it++) {
    D worst = 1e300, xw = 1, iw = 0;
    for (D iA : {0., IA0}) {
      auto g = [&](D x) { return lam * (x * x - x - x * std::log(x)) + d * x + x * x - x + lo * (1 / x - 1) - w + iA * (d * d * x * .99 + d * lo - w); };
      D bx = 1, bg = 1e300; for (size_t i = 0; i < X.size(); i += 8) { D v = g(X[i]); if (v < bg) { bg = v; bx = X[i]; } }
      D l = bx * .96, h = bx * 1.04; for (int q = 0; q < 60; q++) { D m1 = l + (h - l) * .4, m2 = h - (h - l) * .4; if (g(m1) < g(m2)) h = m2; else l = m1; }
      bx = .5 * (l + h); bg = g(bx); if (bg < worst) { worst = bg; xw = bx; iw = iA; }
    }
    if (worst >= slack * .98) { ok = true; return lo; }
    D c = 1 / xw - 1 + iw * d; if (c <= 1e-7) break;
    lo += (slack - worst) / c;
  }
  (void)hi; ok = false;
  return lo;
}
static bool gen(D lam, D K, Tab& T) {
  D d = D1, w = D1 / (1 + D1 / (2 + D1 * (2 + 7 * D1) / 56)) * (1 + 1e-14);  // slightly above W~(D1); see text
  while (d < K) {
    bool ok;
    D sl = std::min(1.3e-7 * std::pow(d / D1, 3), 1e-4), st = std::min(.004 * d, K - d);
    if (d + st > K - 1e-9) st = K - d;
    D p = slopef(d, w, lam, sl, ok);
    if (!ok) return false;
    for (int it = 0; it < 3; it++) { bool o2; D p2 = slopef(d + st, w + p * st, lam, sl, o2); if (!o2) return false; p = std::max(p, p2); }
    T.d.push_back(d); T.w.push_back(w); T.p.push_back(p);
    D dnx = (st == K - d) ? K : d + st;
    w += p * (dnx - d); d = dnx;
  }
  T.d.push_back(d); T.w.push_back(w); T.p.push_back(0);
  return true;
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
static bool checktab(const Tab& T, I lam) {
  STAGE = "table";
  I dinf = I(2) + dec(1, 20) * (I(2) + I(7) * dec(1, 20)) / I(56), w1 = dec(1, 20) / (I(1) + dec(1, 20) / dinf);
  if (!need(std::fabs(T.w[0] - w1.hi) < 1e-12 && T.d[0] == D1, "table start")) return false;
  size_t n = T.p.size() - 1;
  for (size_t i = 0; i < n; i++) {
    I p(T.p[i]), W0(T.w[i]), d0(T.d[i]), d1(T.d[i + 1]);
    I W1(T.w[i + 1]);
    if (!(p.lo > 0) || !(std::fabs(((W1 - W0) - p * (d1 - d0)).hi) < 1e-13)) return need(false, "table step");
    // the graph on the cell is within 1e-13 of the line through the stored nodes; SLACK is reduced accordingly
    for (int e = 0; e < 2; e++) for (int k = 0; k < 2; k++) {
      I Dd = e ? d1 : d0, W = e ? W1 : W0, iA = k ? dec(1, 10000) : I(0);
      I al = I(1) + lam, be = Dd - I(1) - lam + iA * d0 * d0, R = p + W - iA * (Dd * p - W) + I(SLACK * 1.001);
      if (!posx(al, be, lam, p, R)) { printf("   certificate fails at D=%.4f lam=%.5f p=%.4g\n", Dd.lo, lam.lo, p.lo); return false; }
    }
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
struct CellPar { I kl, ku, mu0, J0, s0, lagl, i1, eta; D U0; bool robust; };  // robust: for p<0 use the value at p=0 (needed for the monotonicity in kappa>=2)  // lagl = upper bound of theta*lambda_Y
// returns true if H(1/kl)>0 and H(0)>0 are certified
static bool contact(const CellPar& P, const Grid& G, int m, D& marg) {
  STAGE = "contact";
  const D h = G.h; const int n = G.n;
  I hh = I(1) / I((D)m), mu = P.mu0 * dec(1001, 1000), th = dec(1001, 1000) * P.eta * P.mu0, imu2 = I(1) / (mu * mu);
  mu = I(mu.hi); th = I(th.hi); imu2 = I(1) / (mu * mu);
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
        I sl = ((P.ku * I((D)(j + 1)) * dd + P.s0) / (I(1) - P.i1) + P.lagl) * dec(1001, 1000); sl = I(sl.hi);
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
      D tot2 = 1e300; bool fine = true;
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
        tot2 = std::min(tot2, s.lo);
      }
      if (fine && dn(tot2 - LT(phi_)) > 1e-12) ok = true;
    }
    if (!ok) { printf("   contact: cell u=%.3f not certified\n", iu * h); return false; }
    cprev = c;
    // integrals over the u-cell, clipped at -1/kl or -5
    D cut = std::min(P.U0, 1 / kld); I ul = u0;
    if (iu == iu0 && u0.lo < -cut) ul = (1 / kld < P.U0) ? -z1 : I(-P.U0);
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
    I c0 = (P.s0 / (I(1) - P.i1) + P.lagl) / P.mu0, c1 = P.ku / (I(1) - P.i1) / P.mu0;
    Hz = Hz - z1 * dec(103, 100) * (c0 * tU + I(2) * c1 * pU);
    // hypotheses of the crude lemma, with P0 = c0 + 2 c1 U at U = U0
    I p0 = c0 + I(2) * c1 * U, m1 = dec(1001, 1000) * P.mu0 * p0;
    I lhs = dec(14, 1000) * dec(103, 100) * p0 * U * iexp(dec(102, 100) * m1 - dec(22, 100) * sq(U));
    if (!need((P.eta * P.mu0 / P.kl).hi <= .008 && (P.kl / P.mu0).lo >= 1.25 && P.ku.hi <= .23 && P.U0 >= 4 && P.lagl.hi <= .055 &&
              (P.ku / P.kl).hi <= 1.102 && lhs.hi < .69, "hypotheses of the crude lemma")) return false;
  }
  marg = std::min((Hz / z1).lo, H0.lo);
  return need(Hz.lo > 0 && H0.lo > 0, "H>0");
}

// ---------- 3. averaged loss and payment ----------
static bool avgloss(I K, I W, I C, I kJ, I kmu, I eta, I lag, D qmin, D& Qout) {
  STAGE = "averaged loss";
  I Wb = W * dec(10001, 10000) + I(1.1e-7);
  auto q = [&](I d) { return I(2) * isqrt(C * (d - I(1))) - C * (I(1) + d - K) - Wb; };
  I s(0), h = I(1) / I(200), qK = q(K);
  if (!need(kmu.lo >= 1, "slope of the majorant")) return false;
  I ed(1);
  for (int i = 0; i < 8000; i++) {  // t in [0,40], right end points
    I t = I((D)(i + 1)) * h;
    I cap = (I(1) + t / I(10000)) * (K + kJ + kmu * (iexp(eta * (t + lag)) - I(1)) / eta - t);
    I c(std::max(cap.hi, K.hi));
    I en = iexp(-t), g(std::min(qK.lo, q(c).lo));
    s = s + (ed - en) * g; ed = en;
  }
  s = s - I(1e-9);  // t>40, by hand
  Qout = s.lo;
  return need(s.lo > qmin, "averaged loss below the bound used in the text");
}
static bool pay(I K, I W, I C, I s0, D Wmax) {
  I Wb = W * dec(10001, 10000) + I(1.1e-7), om = iexp(-s0), k1 = K - I(1);
  I a = (k1 - Wb) * dec(9999, 10000) - C * s0, b = (k1 - Wb) * dec(9999, 10000) * (I(1) - om) + k1 * s0 * om - C * s0 - I(Wmax) * om;
  return need(Wb.hi <= Wmax && a.lo > 0 && b.lo > 0, "payment condition");
}

// W_g(r) <= W_1(r) for g>=1 and r <= 23:  1.001 (c0 + 23 c1) <= (c1-1)/theta0 with c1 = kappa/((1-i1) mu0)
static bool lcmono(I kl, I ku, I mu0, I eta, I s0, I lag, I i1) {
  I c0 = (s0 / (I(1) - i1) + lag) / mu0, c1u = ku / (I(1) - i1) / mu0, c1l = kl / mu0;
  return need((dec(1001, 1000) * (c0 + I(23) * c1u) - (c1l - I(1)) / (eta * mu0)).hi < 0, "left control is worst at g=1");
}

int main(int argc, char** argv) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  int part = argc > 3 ? atoi(argv[2]) : 0, mod = argc > 3 ? atoi(argv[3]) : 1;
  FILE* f = fopen(argv[1], "r"); if (!f) return 2;
  vector<std::vector<D>> R; D a[6];
  while (fscanf(f, "%lf %lf %lf %lf %lf %lf", a, a + 1, a + 2, a + 3, a + 4, a + 5) == 6) R.push_back(vector<D>(a, a + 6));
  const D WM = 3.15; I s0(.5), eta = dec(1, 100); int bad = 0, m = argc > 4 ? atoi(argv[4]) : 40;
  if (part == 0) {
    bool ok = R.size() && R[0][0] <= .001 && R.back()[1] >= 2; D K = 7.5;
    for (size_t i = 0; i < R.size(); i++) { if (i && R[i][0] != R[i - 1][1]) ok = false; if (R[i][4] < K || R[i][4] > 40) ok = false; K = R[i][4]; if (R[i][5] > 3.5) ok = false; }
    if (!need(ok, "cells cover [0.001,2], K nondecreasing in [7.5,40]")) bad++;
    // small kappa: only the table with lambda=0 and the averaged loss
    Tab T; D Q = 0; I C = dec(3, 2);
    ok = gen(0, 7.5, T) && checktab(T, I(0)) && avgloss(I(7.5), I(T.w.back()), C, dec(3, 100), I(2) * dec(1001, 1000), dec(1, 1000), dec(1, 1000), .5, Q) && pay(I(7.5), I(T.w.back()), C, s0, WM);
    printf("SMALL kappa<=0.00101: W_K=%.5f Q'=%.4f %s\n", T.w.back(), Q, ok ? "OK" : "FAIL"); bad += !ok;
    Tab T2; D lam = 4 * (1 - 1.1e-6); ok = gen(lam, 40, T2) && checktab(T2, I(lam)); D wk = T2.w.back();
    ok = ok && need(wk * 1.0001 + 2e-7 <= .17, "W_K<=0.17 for lambda>=4") && pay(I(40), I(wk), dec(1, 10), s0, WM);
    D mg = 0; Grid G = mkgrid(m, 17);
    CellPar P{I(2.), I(2.), dec(3, 5), I(8.), s0, I(2) + dec(3, 100000), dec(83, 10000), eta, 4., true};
    ok = ok && lcmono(P.kl, P.ku, P.mu0, eta, s0, P.lagl, P.i1) && contact(P, G, m, mg);
    printf("LARGE kappa>=2: W_K=%.5f contact margin %.4f %s\n", wk, mg, ok ? "OK" : "FAIL"); bad += !ok; fflush(stdout);
  }
  Grid G = mkgrid(m, 17); int cnt = 0;
  for (size_t i = part; i < R.size(); i += mod) {
    I kl(R[i][0]), kh(R[i][1]), J0(R[i][2]), mu0(R[i][3]), K(R[i][4]), C(R[i][5]);
    I ku = kh * dec(101, 100); ku = I(ku.hi);
    I lam = kl * kl * (I(1) - I(1.1e-6)); lam = I(lam.lo);
    I lag = ku * ku + dec(41, 1000000), i1 = dec(83, 10000);
    D U0 = kl.lo < .03 ? 5.5 : kl.lo < .06 ? 5 : kl.lo < .2 ? 4 : 5; int mm = kl.lo < .0025 ? 6 * m : kl.lo < .01 ? 3 * m : kl.lo < .03 ? 2 * m : m;
    Tab T; bool ok = need(gen(lam.lo, K.lo, T), "table search") && checktab(T, lam);
    I W(ok ? T.w.back() : 0); D Q = 0, mg = 0;
    ok = ok && avgloss(K, W, C, ku * J0, ku / mu0, eta, lag, .09, Q) && pay(K, W, C, s0, WM) && need((kl / mu0).lo >= 1.36 && (mu0 * I(12)).hi <= 10, "kappa/mu0 >= 1.36, 12 mu0 <= 10");
if (ok) ok = lcmono(kl, ku, mu0, eta, s0, lag, i1);
    CellPar P{kl, ku, mu0, J0, s0, lag, i1, eta, U0, false};
    ok = ok && contact(P, mm == m ? G : mkgrid(mm, 17), mm, mg);
    printf("%.6f %.6f W_K=%.4f Q'=%.4f contact/kappa=%.4f %s\n", R[i][0], R[i][1], W.lo, Q, mg / R[i][0], ok ? "OK" : "FAIL"); fflush(stdout);
    bad += !ok; cnt++;
  }
  printf("part %d/%d: %d cells of %zu, %d failures\n", part, mod, cnt, R.size(), bad);
  return bad ? 1 : 0;
}
