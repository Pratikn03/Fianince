// Rigorous check of the inequality F_G > 0 of the Technical Appendix, Section kyle_1150 (Lemma ky_cert) for one N (hence for every smaller N).
// Outward-rounded interval arithmetic: rounding mode upward, an interval is stored as (-lower, upper).
// MODIFIED COPY of verify.cpp: proves F_G >= c(1-x)^2 for x<1; usage: verify_coercive table_K1150.txt N threads C6 (c = C6/10^6)      clang++ -O3 -march=native -std=c++17 -frounding-math -ffp-contract=off
#include <atomic>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <thread>
#include <vector>  // proof scheme: Lemma ky_cert
#pragma STDC FENV_ACCESS ON
using std::vector;
typedef double D;
static inline D mx(D a, D b) { return a > b ? a : b; }
static inline D mn(D a, D b) { return a < b ? a : b; }
struct I { D n, p; };
static inline I mk(D a, D b) { return {-a, b}; }
static inline I pt(D a) { return {-a, a}; }
static inline D lo(I a) { return -a.n; }
static inline I operator+(I a, I b) { return {a.n + b.n, a.p + b.p}; }
static inline I operator-(I a, I b) { return {a.n + b.p, a.p + b.n}; }
static inline I operator-(I a) { return {a.p, a.n}; }
static inline I operator*(I a, I b) {
  D al = -a.n, ah = a.p, bl = -b.n, bh = b.p;
  return {mx(mx((-al) * bl, (-al) * bh), mx((-ah) * bl, (-ah) * bh)), mx(mx(al * bl, al * bh), mx(ah * bl, ah * bh))}; }
static inline I inv(I a) { return {(-1.0) / a.p, 1.0 / (-a.n)}; }  // only for 0 < a
static inline I operator/(I a, I b) { return a * inv(b); }
static inline I sq(I a) { D l = lo(a), h = a.p; if (l >= 0) return {(-l) * l, h * h}; if (h <= 0) return {(-h) * h, l * l}; return {0, mx(l * l, h * h)}; }
static inline I hull(I a, I b) { return {mx(a.n, b.n), mx(a.p, b.p)}; }
static inline D mag(I a) { return mx(a.n, a.p); }
static I LN2;  // set in main: consecutive doubles around ln 2

static I expd(D z) {  // enclosure of exp(z), |z| < 700
  D k = __builtin_floor(z * 1.4426950408889634 + .5);
  I r = pt(z) - pt(k) * LN2;  // |r| < 0.36
  if (!(mag(r) < .36)) abort();
  I s = mk(.97, 1.03);  // Taylor, degree 14: the tail after r^14/14! is below |r|/15 * 1.03 < 0.03 times that term
  for (int j = 14; j >= 1; j--) s = pt(1) + r * s / pt(j);
  D f = ldexp(1.0, (int)k);
  return {s.n * f, s.p * f}; }
static I expi(I a) { return {expd(lo(a)).n, expd(a.p).p}; }

// ---------- table ----------
static int N, nt, na, nh;
static vector<D> CT, CF;  // (nt+3)*(na+3) and nh+3 coefficients
static D t0, dt, a0, da, h0, dh;
static I EPS, K, CC;  // CC: constant c; C is replaced by C - c(1-x)^2 for x<1
struct Spl { I v, p, a, pp, pa, aa; };
struct Cell { int m; I u; };
static int cells(I z, D o, D st, int n, Cell *out) {  // cells of the clamped variable s = (z - o)/st in [0, n]
  I s = (z - pt(o)) / pt(st);
  D l = mn(mx(lo(s), 0), n), h = mx(mn(s.p, n), 0);
  int a = (int)mn(floor(l), n - 1), b = (int)mn(floor(h), n - 1), c = 0;
  for (int m = a; m <= b; m++) { if (c == 60) abort(); D x = mx(l, m), y = mn(h, m + 1); out[c++] = {m, mk(x - m, y - m)}; }  // x-m exact (Sterbenz or small integers)
  return c; }
// On one cell (u in [0,1]) with coefficients c0..c3:  value sum c_k b_k, first derivative (in s) sum (c_{k+1}-c_k) d_k with
// d = ((1-u)^2/2, 1/2+u-u^2, u^2/2), second derivative (c0-2c1+c2)(1-u) + (c1-2c2+c3) u.  All weights are >= 0.
static const int LEN[3] = {4, 3, 2};
static void weights(I u, I W[3][4]) {
  I six = pt(6), one = pt(1), half = pt(.5); D l = mx(lo(u), 0), h = mn(u.p, 1);
  I U = mk(l, h), w = one - U; w = {mn(w.n, 0), w.p};
  auto b1 = [&](D x) { I X = pt(x); return (pt(4) + X * X * (pt(3) * X - six)) / six; };          // decreasing on [0,1]
  auto b2 = [&](D x) { I X = pt(x); return (one + pt(3) * X * (one + X * (one - X))) / six; };     // increasing on [0,1]
  W[0][0] = w * w * w / six; W[0][1] = mk(lo(b1(h)), b1(l).p); W[0][2] = mk(lo(b2(l)), b2(h).p); W[0][3] = U * U * U / six;
  W[1][0] = w * w * half; W[1][1] = half + U * w; W[1][1].p = mn(W[1][1].p, .75); W[1][2] = U * U * half;
  W[2][0] = w; W[2][1] = U; }
static void diffs(const D *c, D o[3][4]) {  // exact: the coefficients are small multiples of 2^-20
  for (int k = 0; k < 4; k++) o[0][k] = c[k];
  for (int k = 0; k < 3; k++) o[1][k] = c[k + 1] - c[k];
  for (int k = 0; k < 2; k++) o[2][k] = o[1][k + 1] - o[1][k]; }
static Spl spl(I p, I al) {  // S, S_p, S_alpha, S_pp, S_p alpha, S_alpha alpha of the tensor part
  Cell c1[64], c2[64]; int n1 = cells(p, t0, dt, nt, c1), n2 = cells(al, a0, da, na, c2);
  static const int ord[6][2] = {{0, 0}, {1, 0}, {0, 1}, {2, 0}, {1, 1}, {0, 2}};
  I r[6]; bool first = true; I W2[64][3][4];
  for (int j = 0; j < n2; j++) weights(c2[j].u, W2[j]);
  for (int i = 0; i < n1; i++) { I W1[3][4]; weights(c1[i].u, W1);
    for (int j = 0; j < n2; j++) {
      D dd[4][3][4]; for (int k = 0; k < 4; k++) diffs(&CT[(c1[i].m + k) * (na + 3) + c2[j].m], dd[k]);
      for (int q = 0; q < 6; q++) {
        int a = ord[q][0], b = ord[q][1]; I x = pt(0); D ref = q ? 0 : dd[1][0][1];
        for (int l = 0; l < LEN[b]; l++) {
          D cc[4]; for (int k = 0; k < 4; k++) cc[k] = dd[k][b][l]; D o[3][4]; diffs(cc, o);
          I y = pt(0); for (int k = 0; k < LEN[a]; k++) if (o[a][k] != ref) y = y + pt(o[a][k] - ref) * W1[a][k];
          x = x + y * W2[j][b][l]; }
        x = x + pt(ref); r[q] = first ? x : hull(r[q], x); }
      first = false; } }
  I T = inv(pt(dt)), A = inv(pt(da));
  return {r[0], r[1] * T, r[2] * A, r[3] * T * T, r[4] * T * A, r[5] * A * A}; }
static void spl1(I eta, I &v, I &d1, I &d2) {
  Cell c[64]; int n = cells(eta, h0, dh, nh, c); I s = inv(pt(dh)), r[3];
  for (int i = 0; i < n; i++) { I W[3][4]; weights(c[i].u, W); D o[3][4]; diffs(&CF[c[i].m], o);
    for (int a = 0; a < 3; a++) { D ref = a ? 0 : o[0][1]; I x = pt(ref); for (int k = 0; k < LEN[a]; k++) x = x + pt(o[a][k] - ref) * W[a][k]; r[a] = i ? hull(r[a], x) : x; } }
  v = r[0]; d1 = r[1] * s; d2 = r[2] * s * s; }

// forward differentiation in (xi, eta, alpha)
struct J { I v, d[3]; };
static inline J operator+(const J &a, const J &b) { return {a.v + b.v, {a.d[0] + b.d[0], a.d[1] + b.d[1], a.d[2] + b.d[2]}}; }
static inline J operator-(const J &a, const J &b) { return {a.v - b.v, {a.d[0] - b.d[0], a.d[1] - b.d[1], a.d[2] - b.d[2]}}; }
static inline J operator*(const J &a, const J &b) { return {a.v * b.v, {a.d[0] * b.v + a.v * b.d[0], a.d[1] * b.v + a.v * b.d[1], a.d[2] * b.v + a.v * b.d[2]}}; }
static inline J inv(const J &a) { I i = inv(a.v), m = -sq(i); return {i, {m * a.d[0], m * a.d[1], m * a.d[2]}}; }
static inline J operator+(D c, const J &a) { J r = a; r.v = pt(c) + a.v; return r; }
static inline J operator*(D c, const J &a) { I k = pt(c); return {k * a.v, {k * a.d[0], k * a.d[1], k * a.d[2]}}; }
static inline I inv1(I a) { return inv(a); }
static inline I operator+(D c, I a) { return pt(c) + a; }
static inline I operator*(D c, I a) { return pt(c) * a; }
static inline J inv1(const J &a) { return inv(a); }

// ---------- the function g ----------
// base function D0(h,A), E0 = h dD0/dh, G0 = A dD0/dA;  S(eta, alpha) = spline part
static I Q062, Q39, Q115, Qn, Q9;
struct Q6 { I D, E, G, Ee, Ga, S, Se, Sa, See, Sea, Saa; };
static Q6 shape(I eta, I al, I h, I A) {
  I z = h / (h + pt(.5)), q = pt(.5) / (h + pt(.5)), th = inv(pt(1) + Qn * A), ot = pt(1) - th;
  ot = {mn(ot.n, 0), ot.p};
  I zq = z * q, tt = th * ot, f, f1, f2;
  Spl s = spl(eta + al, al); spl1(eta, f, f1, f2);
  Q6 r;
  r.D = Q062 + Q39 * h + Q9 * z + Q115 * th; r.E = Q39 * h + Q9 * zq; r.G = -(Q115 * tt);
  r.Ee = Q39 * h + Q9 * zq * (q - z); r.Ga = Q115 * tt * (pt(1) - pt(2) * th);
  r.S = s.v + f; r.Se = s.p + f1; r.Sa = s.p + s.a;
  r.See = s.pp + f2; r.Sea = s.pp + s.pa; r.Saa = s.pp + pt(2) * s.pa + s.aa;
  return r; }
// with tau = hA, T = tau/D0, r = 1/(1+T):  a = 1-g = tau ab, E = tau eb, Gamma = tau gb  (E = tau g_tau, Gamma = A g_A at fixed tau)
template <class T> static T cst(I v);
template <> I cst<I>(I v) { return v; }
template <> J cst<J>(I v) { return {v, {pt(0), pt(0), pt(0)}}; }
template <class T_> struct Gs { T_ r, ab, eb, gb; };
template <class T_> static Gs<T_> gfun(const T_ &tau, const T_ &D0, const T_ &E0, const T_ &G0, const T_ &S, const T_ &Se, const T_ &Sa) {
  T_ iD = inv1(D0), r = inv1(1.0 + tau * iD), rD = r * iD, m = 1.0 + (1.0 + (-2.0) * r) * S;
  Gs<T_> o; o.r = r; o.ab = rD * (1.0 + (-1.0) * (r * S));
  T_ r2 = r * rD;
  o.eb = r2 * (Se + (E0 * iD + cst<T_>(pt(-1))) * m);
  o.gb = r2 * ((G0 - E0) * iD * m + Sa - Se);
  return o; }
static J jet(I v, I e, I a) { return {v, {pt(0), e, a}}; }
struct Jets { J D, E, G, S, Se, Sa; };
static Jets jets(const Q6 &q) {
  return {jet(q.D, q.E, q.G), jet(q.E, q.Ee, pt(0)), jet(q.G, pt(0), q.Ga), jet(q.S, q.Se, q.Sa), jet(q.Se, q.See, q.Sea), jet(q.Sa, q.Sea, q.Saa)}; }

struct Box { D a[6]; };
static const D X0 = 5e-4;
struct XV { I x, z, C, psi, c0, dC, dpsi; };  // z = 1/x - 1
static XV xvals(D x0, D x1) {  // xi = -ln x in [x0, x1]
  I one = pt(1), Xi = mk(x0, x1); XV r;
  r.x = expi(mk(-x1, -x0)); r.z = expi(Xi) - one;
  I z = expi(-(K * Xi)); r.C = z * (z - one) / K - CC * sq(one - r.x);
  auto psi = [&](D t) { I T = pt(t); return (expi(EPS * T) + EPS * expi(-T)) / K - one; };
  r.psi = mk(mx(lo(psi(x0)), 0), psi(x1).p);  // psi increases with xi
  r.c0 = r.C + r.z; r.dC = z * (one - pt(2) * z) - pt(2) * CC * (one - r.x) * r.x;
  r.dpsi = EPS * (expi(EPS * Xi) - r.x) / K;
  return r; }
// F = c0 - a z + A w^2 x psi + tau (w x - 1 + a) + (h + z) E + 2 h Gamma
template <class T> static T Ff(const T &c0, const T &x, const T &z, const T &psi, const T &h, const T &A, const Gs<T> &g) {
  T w = 1.0 + h, tau = h * A;
  return c0 + A * w * w * x * psi + tau * (h * x + (cst<T>(pt(-1)) + x) + tau * g.ab + (g.eb - g.ab) * z + h * g.eb + 2.0 * h * g.gb); }

// the same F with g + E = r^2 (1 + 2(1-r)S + T (kappa m + S_eta)) kept together; used for xi > 1/2, where 1/x is large
template <class T> static T Fg(const T &C, const T &x, const T &ix, const T &psi, const T &h, const T &A, const Gs<T> &g, const T &D0, const T &E0, const T &S, const T &Se) {
  T w = 1.0 + h, tau = h * A, iD = inv1(D0), m1 = 1.0 + (-1.0) * g.r, m = 1.0 + (1.0 + (-2.0) * g.r) * S;
  T ge = 1.0 + 2.0 * m1 * S + tau * iD * (E0 * iD * m + Se);
  return C + tau * w * x + A * w * w * x * psi + ix * g.r * g.r * ge - g.r * (1.0 + m1 * S) * (1.0 + tau) + tau * ((h + cst<T>(pt(-1))) * g.eb + 2.0 * h * g.gb); }

static int widest(const D *a, bool x) { D w0 = x ? a[1] - a[0] : -1, w1 = a[3] - a[2], w2 = a[5] - a[4]; return w0 >= w1 && w0 >= w2 ? 0 : w1 >= w2 ? 1 : 2; }
static int test3(const Box &b, int *ax) {  // F > 0 on the box
  const D *a = b.a; I eta = mk(a[2], a[3]), al = mk(a[4], a[5]), h = expi(eta), A = expi(al), Z = pt(0);
  XV X = xvals(a[0], a[1]); Jets s = jets(shape(eta, al, h, A)); *ax = widest(a, true);
  J hj = jet(h, h, Z), Aj = jet(A, Z, A), tj = hj * Aj;
  J x{X.x, {-X.x, Z, Z}}, z{X.z, {pt(1) + X.z, Z, Z}}, c0{X.c0, {X.dC + pt(1) + X.z, Z, Z}}, ps{X.psi, {X.dpsi, Z, Z}};
  bool far = a[0] > .5; Gs<J> gj = gfun<J>(tj, s.D, s.E, s.G, s.S, s.Se, s.Sa); J Cj{X.C, {X.dC, Z, Z}}, ix{pt(1) + X.z, {pt(1) + X.z, Z, Z}};
  J P = far ? Fg<J>(Cj, x, ix, ps, hj, Aj, gj, s.D, s.E, s.S, s.Se) : Ff<J>(c0, x, z, ps, hj, Aj, gj);
  if (lo(P.v) > 0) return 1;
  D c[3], e = 0, bg = -1;
  for (int i = 0; i < 3; i++) c[i] = (a[2 * i] + a[2 * i + 1]) / 2;
  XV Y = xvals(c[0], c[0]); I hc = expd(c[1]), Ac = expd(c[2]); Q6 t = shape(pt(c[1]), pt(c[2]), hc, Ac);
  Gs<I> gc = gfun<I>(hc * Ac, t.D, t.E, t.G, t.S, t.Se, t.Sa);
  I v = far ? Fg<I>(Y.C, Y.x, pt(1) + Y.z, Y.psi, hc, Ac, gc, t.D, t.E, t.S, t.Se) : Ff<I>(Y.c0, Y.x, Y.z, Y.psi, hc, Ac, gc);
  for (int i = 0; i < 3; i++) { D g = mag(P.d[i]) * mx(a[2 * i + 1] - c[i], c[i] - a[2 * i]); e += g; if (!(g <= bg)) { bg = g; *ax = i; } }
  if (v.p <= 0) *ax = -1;  // a genuine violation
  return lo(v - pt(e)) > 0; }

// x in [x0, 1], x0 = exp(-X0), q = 1-x: F >= q^2 (c + A w^2 sigma) - q tau Yb + tau^2 Zb
static I x0lo, ix0, sig, q0c, qmax;
template <class T> static void YZ(const T &h, const T &iA, const Gs<T> &g, T &Y, T &Z) {
  T w = 1.0 + h; Y = w + (g.ab - g.eb) * cst<T>(pt(ix0.p));
  Z = g.ab + iA * (1.0 + g.eb + 2.0 * g.gb); }
static int test2(const Box &b, int *ax) {
  const D *a = b.a; I eta = mk(a[2], a[3]), al = mk(a[4], a[5]), h = expi(eta), A = expi(al), O = pt(0); *ax = widest(a, false);
  Jets s = jets(shape(eta, al, h, A)); J hj = jet(h, h, O), Aj = jet(A, O, A), iA = jet(expi(-al), O, -expi(-al)), tj = hj * Aj, Y, Z;
  Gs<J> g = gfun<J>(tj, s.D, s.E, s.G, s.S, s.Se, s.Sa); YZ<J>(hj, iA, g, Y, Z);
  J w = 1.0 + hj; J sg = cst<J>(sig), qc = cst<J>(q0c);
  J d1 = 4.0 * (qc + Aj * w * w * sg) * Z - Y * Y; J qm = cst<J>(qmax); J d2 = tj * Z - qm * Y;
  // Yb >= 0 is needed as an upper bound of the cross term only; a >= E is checked in the side conditions
  D c1 = (a[2] + a[3]) / 2, c2 = (a[4] + a[5]) / 2, r1 = mx(a[3] - c1, c1 - a[2]), r2 = mx(a[5] - c2, c2 - a[4]);
  I hc = expd(c1), Ac = expd(c2); Q6 t = shape(pt(c1), pt(c2), hc, Ac); I Yc, Zc;
  Gs<I> gc = gfun<I>(hc * Ac, t.D, t.E, t.G, t.S, t.Se, t.Sa); YZ<I>(hc, expd(-c2), gc, Yc, Zc);
  I wc = pt(1) + hc, v1 = pt(4) * (q0c + Ac * wc * wc * sig) * Zc - Yc * Yc, v2 = hc * Ac * Zc - qmax * Yc;
  auto ok = [&](const J &d, I v) { return lo(d.v) > 0 || lo(v - pt(mag(d.d[1]) * r1 + mag(d.d[2]) * r2)) > 0; };
  if (!ok(Z, Zc)) { *ax = mag(Z.d[1]) * r1 > mag(Z.d[2]) * r2 ? 1 : 2; return 0; }
  if (ok(d1, v1) || ok(d2, v2)) return 1;
  Box B = b; B.a[0] = 0; B.a[1] = X0; int dum; if (test3(B, &dum)) return 1;
  bool u2 = v2.p > 0 && !(v1.p > 0); const J &d = u2 ? d2 : d1; *ax = mag(d.d[1]) * r1 > mag(d.d[2]) * r2 ? 1 : 2;
  return 0; }
// side conditions, r in [0, 1]: g > 0, a > 0, a > E, (g + E)/r^2 > 0.005, E <= tau w
static bool cond(const Q6 &q, I h, I r, I T) {
  I m = pt(1) - r, br = q.Se - (pt(1) - q.E / q.D) * (pt(1) + (pt(1) - pt(2) * r) * q.S);
  I gr = pt(1) + m * q.S, ar = pt(1) - r * q.S;  // g/r, a D0/(tau r);  E/r = m br, E D0/(tau r) = r br
  I ge = pt(1) + pt(2) * m * q.S + T * (q.E / q.D * (pt(1) + (pt(1) - pt(2) * r) * q.S) + q.Se);  // (g + E)/r^2
  return lo(gr) > .04 && lo(ge) > .005 && lo(ar) > 0 && lo(ar - r * br) > 0 && (r * r * br / q.D).p <= lo(pt(1) + h); }
static int test0(const Box &b, int *ax) {
  const D *a = b.a; I eta = mk(a[2], a[3]), al = mk(a[4], a[5]), h = expi(eta), A = expi(al); *ax = widest(a, false);
  Q6 q = shape(eta, al, h, A); I T = h * A / q.D; return cond(q, h, inv(pt(1) + T), T); }

// ---------- ends: h <= exp(E0), or A <= exp(ALO), x in [x0, 1] ----------
static const D E0 = -78, ALO = -32, AHI = 52, XM = 200, TS = 1e6;
static int end1(const Box &b, int *ax) {  // h in (0, exp(E0)], alpha in [a4, a5]
  const D *a = b.a; *ax = 2; I h = mk(0, expd(E0).p), al = mk(a[4], a[5]), A = expi(al), tau = h * A;
  Q6 q = shape(mk(E0 - 1, E0), al, h, A); I iD = inv(q.D); Gs<I> g = gfun<I>(tau, q.D, q.E, q.G, q.S, q.Se, q.Sa); (void)iD;
  if (!cond(q, h, g.r, h * A * inv(q.D))) return 0;
  I Y, Z, w = pt(1) + h; YZ<I>(h, expi(-al), g, Y, Z);
  return lo(Z) > 0 && lo(pt(4) * (q0c + A * sig) * Z - sq(Y)) > 0 && lo(w) > 0; }
static int end2(const Box &b, int *ax) {  // A in (0, exp(ALO)], eta in [a2, a3] (a2 = -inf: h -> 0)
  const D *a = b.a; *ax = 1; bool z = a[3] <= E0; I h = z ? mk(0, expd(E0).p) : expi(mk(a[2], a[3])), eta = z ? mk(E0 - 1, E0) : mk(a[2], a[3]);
  I A = mk(0, expd(ALO).p); Q6 q = shape(eta, mk(ALO - 1, ALO), h, A);
  Gs<I> g = gfun<I>(h * A, q.D, q.E, q.G, q.S, q.Se, q.Sa); if (!cond(q, h, g.r, h * A * inv(q.D))) return 0;
  I Y = pt(1) + h + (g.ab - g.eb) * pt(ix0.p), e = pt(1) + g.eb + pt(2) * g.gb;
  return lo(e) > 0 && lo(g.ab) > 0 && lo(pt(4) * (pt(2) - CC) * pt(lo(e)) * pt(lo(expd(-ALO))) - sq(Y)) > 0; }

// ---------- tail A >= exp(AHI): S = f(h), T in (0, inf) ----------
static Q6 tshape(const D *a, I &h) {  // h-box; a[3] <= h0 means h in (0, exp(a3)], where f is constant
  bool z = a[3] <= h0; h = z ? mk(0, expd(a[3]).p) : expi(mk(a[2], a[3])); I eta = z ? mk(h0 - 1, h0) : mk(a[2], a[3]);
  Q6 q = shape(eta, mk(AHI, AHI + 1), h, mk(lo(expd(AHI)), INFINITY));
  q.Sa = pt(0); if (z) q.Se = pt(0); return q; }
static int tail1(const Box &b, int *ax) {  // side conditions and x in [x0, 1];  r in [a0, a1]
  const D *a = b.a; I h; Q6 q = tshape(a, h); I r = mk(a[0], a[1]), one = pt(1), w = one + h;
  *ax = a[3] <= h0 || a[1] - a[0] > a[3] - a[2] ? 0 : 1;
  if (!cond(q, h, r, {-lo((one - pt(r.p)) / pt(r.p)), a[0] > 0 ? inv(r).p : 1e300})) return 0;
  if (a[0] == 0 && !(lo(q.E / q.D * (one + (one - pt(2) * r) * q.S) + q.Se) >= 0)) return 0;  // T is unbounded here
  I iD = inv(q.D), m = one + (one - pt(2) * r) * q.S, eb = r * r * iD * (q.Se - (one - q.E * iD) * m);
  I gb = r * r * iD * ((q.G - q.E) * iD * m - q.Se), ab = r * iD * (one - r * q.S);
  I Y = w + (ab - eb) * pt(ix0.p), e = one + eb + pt(2) * gb;
  if (lo((one - r) * (one - r * q.S) + h * e - qmax * Y) > 0) return 1;       // tau Z - qmax Y
  D big = mx(lo(expd(AHI) * r * iD), h.p > 0 ? lo((one - pt(r.p)) / pt(h.p)) : 0);  // lower bound of A r / D0
  return lo(pt(4) * w * w * sig * (pt(mx(0, big)) * (one - r * q.S) + e) - sq(Y)) > 0; }
static int tail2(const Box &b, int *ax) {  // T >= TS, xi in [a0, a1] (a1 = inf allowed)
  const D *a = b.a; I h; Q6 q = tshape(a, h); I one = pt(1), w = one + h, iD = inv(q.D), t = mk(0, inv(pt(TS)).p), u = one + t, r = t * inv(u);
  bool inf = !std::isfinite(a[1]); *ax = inf ? 1 : a[3] <= h0 || (a[1] - a[0]) / (.1 + a[0]) > a[3] - a[2] ? 0 : 1;
  XV X = xvals(a[0], inf ? a[0] : a[1]); I psi = pt(lo(X.psi)); D xl = inf ? 0 : lo(X.x);
  D T0 = mx(TS, lo(expd(AHI) * pt(lo(h)) / q.D));  // T = A h / D0
  if (!(lo(q.S) >= -.5)) return 0;
  I m = one + (one - pt(2) * r) * q.S, e = q.Se - (one - q.E * iD) * m, gm = (q.G - q.E) * iD * m - q.Se;
  I bb = CC * u * u * u + (u * u + u * q.S) * (t + q.D) + t * u * (pt(21) * pt(mag(e)) + pt(40) * pt(mag(gm)));
  I hp = pt(h.p), slope = Q39 + Q9 * pt(.5) * inv(sq(h + pt(.5)));  // E0/h
  I Kh = slope * m * iD + (a[3] <= h0 ? pt(0) : q.Se / h);           // <= K/h
  I ah = q.D * w * (h + w * psi) - t * u * u * u * h;                 // a h
  I a1 = q.D * w * (one + w * psi / hp) - t * u * u * u;              // a (psi/h taken at its smallest)
  if (lo(a1) > 0 && lo(Kh) >= 0 && lo(pt(T0) * pt(xl) * a1 - bb) > 0) return 1;
  return lo(ah) > 0 && lo(Kh) > 0 && lo(pt(4) * ah * Kh - sq(bb)) > 0; }
// ---------- drivers ----------
static std::atomic<long> tested{0}, acc{0}; static std::atomic<int> bad{0}; static std::mutex mu; static Box bb; static int why;
static long lim = 300000000L;
template <int (*F)(const Box &, int *)> static void rec(const Box &b, int depth) {
  if (bad) return;
  int ax = 0; long t = ++tested;
  if (F(b, &ax)) { ++acc; return; }
  D m = ax < 0 ? 0 : (b.a[2 * ax] + b.a[2 * ax + 1]) / 2;
  if (ax < 0 || depth > 90 || t > lim || !(b.a[2 * ax] < m && m < b.a[2 * ax + 1])) { std::lock_guard<std::mutex> g(mu); if (!bad) { bb = b; why = ax; } bad = 1; return; }
  Box l = b, r = b; l.a[2 * ax + 1] = m; r.a[2 * ax] = m;
  rec<F>(l, depth + 1); rec<F>(r, depth + 1); }
template <class G> static int par(const char *name, size_t n, int th, G g) {
  tested = acc = 0; bad = 0; std::atomic<size_t> k{0}; vector<std::thread> v;
  for (int i = 0; i < th; i++) v.emplace_back([&] { fesetround(FE_UPWARD); for (size_t q; (q = k++) < n && !bad;) g(q); });
  for (auto &t : v) t.join();
  printf("%-28s %s  tested %ld accepted %ld\n", name, bad ? "FAILED" : "proved", tested.load(), acc.load());
  if (bad) printf("   box xi[%.17g,%.17g] eta[%.17g,%.17g] al[%.17g,%.17g] axis %d\n", bb.a[0], bb.a[1], bb.a[2], bb.a[3], bb.a[4], bb.a[5], why);
  fflush(stdout); return !bad; }

int main(int c, char **v) {
  setvbuf(stdout, nullptr, _IONBF, 0);
  fesetround(FE_UPWARD);
  volatile D one = 1, three = 3; if (!(one / three > -(-one / three))) { puts("rounding mode not active"); return 2; }
  FILE *f = fopen(v[1], "r"); N = atoi(v[2]); int th = c > 3 ? atoi(v[3]) : 8; long z[6]; const D S = 1.0 / 1048576;
  if (!f || fscanf(f, "%d %d %d", &nt, &na, &nh) != 3) return 2;
  for (long &q : z) if (fscanf(f, "%ld", &q) != 1) return 2;
  t0 = z[0] * S; dt = z[1] * S; a0 = z[2] * S; da = z[3] * S; h0 = z[4] * S; dh = z[5] * S;
  CT.resize((nt + 3) * (na + 3)); CF.resize(nh + 3);
  for (auto *w : {&CT, &CF}) for (D &q : *w) { long k; if (fscanf(f, "%ld", &k) != 1) return 2; q = k * S; }
  fclose(f);
  LN2 = {-0x1.62e42fefa39efp-1, 0x1.62e42fefa39f0p-1};
  EPS = pt(1) / pt(N); K = pt(1) + EPS; CC = c > 4 ? pt(atof(v[4])) / pt(1000000) : pt(0); printf("c = %s / 10^6\n", c > 4 ? v[4] : "0");
  Q062 = pt(62) / pt(100); Q39 = pt(39) / pt(10); Q115 = pt(115) / pt(100); Q9 = pt(9) / pt(10); Qn = pt(88) / pt(10000);
  int ok = 1;
  // structure of the table: zero for alpha outside [a0, a0+na da], zero for eta >= ln 20, constant ends
  I L20 = mk(0, 0); { D l = 2.99573227355399, u = 2.995732273553992; ok &= expd(l).p <= 20 && lo(expd(u)) >= 20; L20 = mk(l, u); }
  auto T = [&](int i, int j) { return CT[i * (na + 3) + j]; };
  for (int i = 0; i < nt + 3; i++) for (int j = 0; j < na + 3; j++) {
    if ((i >= nt || j < 3 || j >= na) && T(i, j) != 0) ok = 0;
    if (i < 4 && T(i, j) != T(i + 1, j)) { if (i < 3) ok = 0; }
    // support of B_i B_j: p <= t0 + (i+1) dt, alpha >= a0 + (j-3) da ; for i<3+... constant to the left is harmless
    if (T(i, j) != 0 && !((pt(t0) + pt(i + 1) * pt(dt) - pt(a0) - pt(j - 3) * pt(da)).p <= lo(L20))) ok = 0; }
  for (int i = nh; i < nh + 3; i++) if (CF[i] != 0) ok = 0;
  for (int i = 0; i < 3; i++) if (CF[i] != CF[i + 1]) ok = 0;
  if (!((pt(h0) + pt(nh) * pt(dh)).p <= lo(L20))) ok = 0;
  printf("N = %d  table structure %s\n", N, ok ? "ok" : "BAD");
  D CTm = 0, CFm = 0; for (D q : CT) CTm = mx(CTm, fabs(q)); for (D q : CF) CFm = mx(CFm, fabs(q));
  const D E1 = L20.p;
  if (!((pt(a0) + pt(na) * pt(da)).p <= AHI && (pt(E0) + pt(AHI)).p <= t0 && E0 < h0 - 1 && ALO + 1 < a0)) ok = 0;
  printf("table structure %s,  sup|S| <= %.3f\n", ok ? "ok" : "BAD", CTm + CFm);
  I xl = expd(-X0); x0lo = pt(lo(xl)); ix0 = expd(X0); qmax = pt((pt(1) - xl).p);
  sig = pt(mx(0, lo(EPS / (pt(2) * K) * (pt(2) - inv(sq(x0lo))))));
  q0c = pt(lo(pt(2) + pt(1.5) * EPS * sq(sq(x0lo)) * x0lo - CC)); if (!(lo(q0c) > 0)) return 2;
  auto grid = [](D a, D b, int n) { vector<D> g; for (int i = 0; i <= n; i++) g.push_back(i == n ? b : i == 0 ? a : a + (b - a) * i / n); return g; };
  auto lgrid = [](D a, D b, int n) { vector<D> g; for (int i = 0; i <= n; i++) g.push_back(i == n ? b : i == 0 ? a : a * exp(log(b / a) * i / n)); return g; };
  vector<D> ge = grid(E0, E1, 80), ga = grid(ALO, AHI, 90), gx = lgrid(X0, XM, 50), gt = grid(h0, E1, 40), gr = grid(0, 1, 16), gz = lgrid(X0, 600, 80);
  size_t ne = ge.size() - 1, nA = ga.size() - 1, nx = gx.size() - 1, nT = gt.size() - 1;
  auto B2 = [&](size_t q) { size_t i = q / nA, j = q % nA; return Box{{0, 0, ge[i], ge[i + 1], ga[j], ga[j + 1]}}; };
  ok &= par("side conditions", ne * nA, th, [&](size_t q) { rec<test0>(B2(q), 0); });
  ok &= par("x in [x0,1]", ne * nA, th, [&](size_t q) { rec<test2>(B2(q), 0); });
  ok &= par("x in [x0,1], h -> 0", nA, th, [&](size_t q) { rec<end1>(Box{{0, 0, 0, 0, ga[q], ga[q + 1]}}, 0); });
  ok &= par("x in [x0,1], A -> 0", ne + 1, th, [&](size_t q) { rec<end2>(q == ne ? Box{{0, 0, E0 - 1, E0, 0, 0}} : Box{{0, 0, ge[q], ge[q + 1], 0, 0}}, 0); });
  auto TB = [&](size_t j, D x0, D x1) { return j == nT ? Box{{x0, x1, h0 - 1, h0, 0, 0}} : Box{{x0, x1, gt[j], gt[j + 1], 0, 0}}; };
  ok &= par("tail A >= A1, x in [x0,1]", (nT + 1) * 16, th, [&](size_t q) { rec<tail1>(TB(q / 16, gr[q % 16], gr[q % 16 + 1]), 0); });
  ok &= par("tail A >= A1, T >= 1e6", (nT + 1) * 81, th, [&](size_t q) { size_t i = q % 81; rec<tail2>(TB(q / 81, gz[i], i == 80 ? INFINITY : gz[i + 1]), 0); });
  {  // crude bounds; s >= |S|, s1 >= |S_eta|, |S_alpha|, |S_alpha - S_eta|; 0 <= E0 <= D0, |G0| <= 0.2875 <= 0.47 D0, 0.62 <= D0 <= 82
    I s = pt(CTm) + pt(CFm), s1 = pt(2) * pt(CTm) * (inv(pt(dt)) + inv(pt(da))) + pt(2) * pt(CFm) / pt(dh), one = pt(1);
    I iD = inv(Q062), ab = (one + s) * iD, eb = (one + s + s1) * iD, gb = (pt(1.47) * (one + s) + s1) * iD;
    auto end = [&](D hm, D Am, const char *n) {
      I tau = pt(hm) * pt(Am), q2 = sq(one - pt(xl.p)); bool g = lo(q2 - tau * (ab + eb)) > 0 && lo(q2 * (one - CC) - tau * (one + pt(hm) * (eb + pt(2) * gb))) > 0;
      printf("%-28s %s\n", n, g ? "proved" : "FAILED"); return g; };
    ok &= end(expd(E0).p, expd(AHI).p, "x <= x0, h -> 0"); ok &= end(20, expd(ALO).p, "x <= x0, A -> 0");
    I tau = expd(AHI) * pt(20);
    bool g = lo(pt(.005) * expd(XM) * sq(inv(one + tau * iD)) - pt(2) - CC - tau * (one + pt(21) * eb + pt(40) * gb)) > 0;
    printf("%-28s %s\n", "x <= e^-200", g ? "proved" : "FAILED"); ok &= g;
    I B = pt(2) + CC + (one + s) * pt(82) + pt(21) * (one + s + s1) + pt(40) * (pt(1.47) * (one + s) + s1);
    g = lo(pt(.005) * expd(41) * sq(inv(one + pt(TS))) - B) > 0; vector<D> gy = lgrid(X0, 41, 400);
    for (int i = 0; i < 400; i++) { XV X = xvals(gy[i], gy[i + 1]); g = g && lo(expd(AHI) * X.x * pt(lo(X.psi)) - B) > 0; }
    printf("%-28s %s\n", "tail A >= A1, T <= 1e6", g ? "proved" : "FAILED"); ok &= g; }
  if (!ok && !getenv("GO")) { puts("NOT proved"); return 1; }
  size_t tot = nx * ne * nA;
  ok &= par("main range", tot, th, [&](size_t k) { size_t q = (k * 7919) % tot; Box b = B2(q % (ne * nA)); size_t i = q / (ne * nA); b.a[0] = gx[i]; b.a[1] = gx[i + 1]; rec<test3>(b, 0); });
  puts(ok ? "ALL PROVED" : "NOT proved"); return !ok; }
