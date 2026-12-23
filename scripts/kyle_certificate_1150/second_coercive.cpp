// Second, separately written check of F_G > 0 on the main range, and of the conditions for x in [x0,1].
// Differences from verify.cpp: default rounding mode with explicit widening of every result; g is differentiated
// twice by automatic differentiation of its definition (no hand-made formulas for E and Gamma); spline ranges come
// from a Taylor expansion at the box centre with a bound of the third derivatives; exp from libm, widened.
// MODIFIED COPY of second.cpp (coercive form); usage: second_coercive table_K1150.txt N threads C6     clang++ -O3 -std=c++17 -ffp-contract=off
#include <atomic>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
using std::vector; typedef double D;
static inline D dn(D x) { return x - std::fabs(x) * 2.3e-16 - 1e-300; }
static inline D up(D x) { return x + std::fabs(x) * 2.3e-16 + 1e-300; }
struct I { D l, u; I() {} I(D a) : l(a), u(a) {} I(D a, D b) : l(a), u(b) {} };
static inline I operator+(I a, I b) { return {dn(a.l + b.l), up(a.u + b.u)}; }
static inline I operator-(I a, I b) { return {dn(a.l - b.u), up(a.u - b.l)}; }
static inline I operator*(I a, I b) { D p = a.l * b.l, q = a.l * b.u, r = a.u * b.l, s = a.u * b.u;
  return {dn(std::fmin(std::fmin(p, q), std::fmin(r, s))), up(std::fmax(std::fmax(p, q), std::fmax(r, s)))}; }
static inline I inv(I a) { if (!(a.l > 0)) return {-INFINITY, INFINITY}; return {dn(1 / a.u), up(1 / a.l)}; }
static inline I ex(I a) { return {std::exp(a.l) * (1 - 1e-15), std::exp(a.u) * (1 + 1e-15)}; }
static inline I sq(I a) { D m = std::fmax(std::fabs(a.l), std::fabs(a.u)), k = a.l > 0 ? a.l : a.u < 0 ? -a.u : 0; return {dn(k * k), up(m * m)}; }
static inline D mag(I a) { return std::fmax(std::fabs(a.l), std::fabs(a.u)); }
static inline I around(I c, D r) { return {dn(c.l - r), up(c.u + r)}; }
static bool okI(I a) { return std::isfinite(a.l) && std::isfinite(a.u); }

struct J { I v, e, a, ee, ea, aa; J() {} J(D c) : v(c), e(0.), a(0.), ee(0.), ea(0.), aa(0.) {}
  J(I v, I e, I a, I ee, I ea, I aa) : v(v), e(e), a(a), ee(ee), ea(ea), aa(aa) {} };
static J operator+(const J &x, const J &y) { return {x.v + y.v, x.e + y.e, x.a + y.a, x.ee + y.ee, x.ea + y.ea, x.aa + y.aa}; }
static J operator*(const J &x, const J &y) {
  return {x.v * y.v, x.e * y.v + x.v * y.e, x.a * y.v + x.v * y.a, x.ee * y.v + I(2) * x.e * y.e + x.v * y.ee,
          x.ea * y.v + x.e * y.a + x.a * y.e + x.v * y.ea, x.aa * y.v + I(2) * x.a * y.a + x.v * y.aa}; }
static J operator-(const J &x, const J &y) { return x + J(-1) * y; }
static J inv(const J &x) { I i = inv(x.v), i2 = sq(i), i3 = i2 * i, m = I(-1) * i2, t = I(2) * i3;
  return {i, m * x.e, m * x.a, t * sq(x.e) + m * x.ee, t * x.e * x.a + m * x.ea, t * sq(x.a) + m * x.aa}; }

static int N, nt, na, nh; static D t0, dt, a0, da, h0, dh; static vector<D> C, F;
static inline D c(int i, int j) { return C[i * (na + 3) + j]; }
struct M3 { D m[4]; }; static vector<M3> T3; static vector<D> F3;
static void third() {
  T3.resize(nt * na); F3.resize(nh);
  for (int i = 0; i < nt; i++) for (int j = 0; j < na; j++) { M3 q{{0, 0, 0, 0}};
    auto df = [&](int p, int r, int k, int l) { static const int B[4][4] = {{1, 0, 0, 0}, {-1, 1, 0, 0}, {1, -2, 1, 0}, {-1, 3, -3, 1}}; D s = 0;
      for (int x = 0; x <= p; x++) for (int y = 0; y <= r; y++) s += B[p][x] * B[r][y] * c(i + k + x, j + l + y); return std::fabs(s); };
    for (int p = 0; p < 4; p++) { int o = 3 - p; for (int k = 0; k < 4 - o; k++) for (int l = 0; l < 4 - p; l++) q.m[p] = std::fmax(q.m[p], df(o, p, k, l)); }
    T3[i * na + j] = q; }
  for (int i = 0; i < nh; i++) F3[i] = std::fabs(F[i + 3] - 3 * F[i + 2] + 3 * F[i + 1] - F[i]); }
static int locate(I z, D o, D s, int n, I &u) { I t = (z - I(o)) * inv(I(s)); D m = std::fmin(std::fmax(t.l, 0), n), M = std::fmin(std::fmax(t.u, 0), n);
  int k = (int)std::fmin(std::floor(m), n - 1); u = {std::fmax(dn(m - k), 0), std::fmin(up(M - k), 1)}; return M > k + 1 ? (u.u = up(M - k), k) : k; }
static void wts(I u, I w[3][4]) { I v = I(1) - u, s = inv(I(6)), h(.5);   // point arguments: tiny u-intervals
  w[0][0] = v * v * v * s; w[0][3] = u * u * u * s; w[0][1] = (I(4) + u * u * (I(3) * u - I(6))) * s; w[0][2] = (I(4) + v * v * (I(3) * v - I(6))) * s;
  w[1][0] = I(-1) * h * v * v; w[1][3] = h * u * u; w[1][1] = u * (I(1.5) * u - I(2)); w[1][2] = I(-1) * v * (I(1.5) * v - I(2));
  w[2][0] = v; w[2][3] = u; w[2][1] = I(3) * u - I(2); w[2][2] = I(3) * v - I(2); }
static void rng(D l, D h, D o, D s, int n, int &a, int &b) { a = (int)std::fmin(std::fmax(std::floor((l - o) / s - 1e-9), 0), n - 1); b = (int)std::fmin(std::fmax(std::floor((h - o) / s + 1e-9), 0), n - 1); }
static J spline(D ec, D re, D ac, D ra) {  // eta in ec +- re, alpha in ac +- ra
  I pc = I(ec) + I(ac), u; D rp = up(re + ra); I W[3][4], X[3][4]; int i = locate(pc, t0, dt, nt, u); wts(u, W); int j = locate(I(ac), a0, da, na, u); wts(u, X);
  auto dv = [&](int p, int q) { I s(0.); for (int x = 0; x < 4; x++) { I y(0.); for (int z = 0; z < 4; z++) y = y + I(c(i + x, j + z)) * X[q][z]; s = s + y * W[p][x]; } return s; };
  I s = dv(0, 0), sp = dv(1, 0), sa = dv(0, 1), spp = dv(2, 0), spa = dv(1, 1), saa = dv(0, 2);
  int k = locate(I(ec), h0, dh, nh, u); I Y[3][4]; wts(u, Y); I f[3]; for (int q = 0; q < 3; q++) { f[q] = I(0.); for (int x = 0; x < 4; x++) f[q] = f[q] + I(F[k + x]) * Y[q][x]; }
  I it = inv(I(dt)), ia = inv(I(da)), ih = inv(I(dh)); D rt = up(rp * it.u), rs = up(ra * ia.u), rh = up(re * ih.u);
  if (re > 0 || ra > 0) { D m[4] = {0, 0, 0, 0}, f3 = 0; int a, b, A, B; rng(pc.l - rp, pc.u + rp, t0, dt, nt, a, b); rng(ac - ra, ac + ra, a0, da, na, A, B);
    bool out = ac - ra > a0 + na * da + 1e-9 || ac + ra < a0 - 1e-9 || pc.l - rp > t0 + nt * dt + 1e-9;  // tensor part vanishes identically
    if (!out) for (int x = a; x <= b; x++) for (int y = A; y <= B; y++) for (int q = 0; q < 4; q++) m[q] = std::fmax(m[q], T3[x * na + y].m[q]);
    rng(ec - re, ec + re, h0, dh, nh, a, b); if (ec + re > h0 - 1e-9 && ec - re < h0 + nh * dh + 1e-9) for (int x = a; x <= b; x++) f3 = std::fmax(f3, F3[x]);
    const D g = 1 + 1e-13;
    spp = around(spp, g * (m[0] * rt + m[1] * rs)); spa = around(spa, g * (m[1] * rt + m[2] * rs)); saa = around(saa, g * (m[2] * rt + m[3] * rs));
    sp = around(sp, g * (mag(spp) * rt + mag(spa) * rs)); sa = around(sa, g * (mag(spa) * rt + mag(saa) * rs)); s = around(s, g * (mag(sp) * rt + mag(sa) * rs));
    f[2] = around(f[2], g * f3 * rh); f[1] = around(f[1], g * mag(f[2]) * rh); f[0] = around(f[0], g * mag(f[1]) * rh); }
  sp = sp * it; sa = sa * ia; spp = spp * it * it; spa = spa * it * ia; saa = saa * ia * ia; f[1] = f[1] * ih; f[2] = f[2] * ih * ih;
  return {s + f[0], sp + f[1], sp + sa, spp + f[2], spp + spa, spp + I(2) * spa + saa}; }

struct FF { I v, g[3]; };
static I EPS, K, CC;  // CC = c: C is replaced by C - c(1-x)^2
static FF eval(D xc, D rx, D ec, D re, D ac, D ra) {
  I et = around(I(ec), re), al = around(I(ac), ra), Xi = around(I(xc), rx); if (Xi.l < 0) Xi.l = 0;
  I hh = ex(et), AA = ex(al); J h(hh, hh, 0., hh, 0., 0.), A(AA, 0., AA, 0., 0., AA);
  J Dj = J(1) * h; { J k; k = J(0); k.v = I(39) * inv(I(10)); Dj = k * h; k.v = I(62) * inv(I(100)); Dj = Dj + k; k.v = I(9) * inv(I(20)); J q = inv(h + J(.5)) * k; k.v = I(9) * inv(I(10)); Dj = Dj + k - q;
    k.v = I(88) * inv(I(10000)); J th = inv(J(1) + k * A); k.v = I(115) * inv(I(100)); Dj = Dj + k * th; }
  J S = spline(ec, re, ac, ra), iD = inv(Dj), T = h * A * iD, r = inv(J(1) + T), m1 = J(1) - r; m1.v = T.v * r.v; if (m1.v.u > 1) m1.v.u = 1;
  J s = J(1) + m1 * S, g = r * s; I E = g.e, Ee = g.ee, Ea = g.ea, G = g.a - g.e, Ge = g.ea - g.ee, Ga = g.aa - g.ea;
  I P = g.v + g.e, Pe = g.e + g.ee, Pa = g.a + g.ea;
  if (T.v.l > 1) { I ih = ex(I(-et.u, -et.l)); J eh(ih, I(-1) * ih, 0., ih, 0., 0.); J m = inv(eh + A * iD), M = m * s; P = ih * M.e; Pe = ih * (M.ee - M.e); Pa = ih * M.ea; }
  I x = ex(I(-Xi.u, -Xi.l)), ix = ex(Xi), z = ex(I(0.) - K * Xi), iK = inv(K);
  I qx = I(1) - x; I Cx = z * (z - I(1)) * iK - CC * sq(qx), Cd = z * (I(1) - I(2) * z) - I(2) * CC * qx * x;
  auto psi = [&](D t) { return (ex(EPS * I(t)) + EPS * ex(I(-t))) * iK - I(1); };
  I ps(std::fmax(psi(Xi.l).l, 0), psi(Xi.u).u), pd = EPS * (ex(EPS * Xi) - x) * iK; if (pd.l < 0) pd.l = 0;
  I w = I(1) + hh, w2 = sq(w), tau = hh * AA, X1 = x * ps, X1d = x * (pd - ps), o(1);
  FF R;
  R.v = Cx + AA * w2 * X1 + tau * w * x + P * ix - g.v * (o + tau) + (hh - o) * E + I(2) * hh * G;
  R.g[0] = Cd + AA * w2 * X1d - tau * w * x + P * ix;
  R.g[1] = I(2) * AA * w * hh * X1 + tau * x * (o + I(2) * hh) + Pe * ix - E * (o + tau) - g.v * tau + hh * E + (hh - o) * Ee + I(2) * hh * (G + Ge);
  R.g[2] = AA * w2 * X1 + tau * w * x + Pa * ix - g.a * (o + tau) - g.v * tau + (hh - o) * Ea + I(2) * hh * Ga;
  if (Xi.u < 1) { I zz = ix - o, ag = o - g.v, xm = x - o;   // the same derivatives, regrouped so that terms of size tau stay together
    R.g[1] = I(2) * AA * w * hh * X1 + tau * (xm + ag + I(2) * hh * x) + Pe * zz - E * tau + hh * (E + Ee + I(2) * (G + Ge));
    R.g[2] = AA * w2 * X1 + tau * (xm + ag + hh * x) + Pa * zz - g.a * tau + hh * (Ea + I(2) * Ga); }
  return R; }
struct Box { D a[6]; };
static bool F3d(const Box &b, int &ax) { D m[3], r[3]; for (int i = 0; i < 3; i++) { m[i] = .5 * (b.a[2 * i] + b.a[2 * i + 1]); r[i] = up(std::fmax(b.a[2 * i + 1] - m[i], m[i] - b.a[2 * i])); }
  FF B = eval(m[0], r[0], m[1], r[1], m[2], r[2]); ax = 0; if (B.v.l > 0 && okI(B.v)) return true;
  FF c = eval(m[0], 0, m[1], 0, m[2], 0); D e = 0, big = -1; ax = 0; for (int i = 0; i < 3; i++) if (r[i] > r[ax]) ax = i;
  bool fin = okI(B.g[0]) && okI(B.g[1]) && okI(B.g[2]) && okI(c.v); if (!fin) return false;
  for (int i = 0; i < 3; i++) { D q = up(mag(B.g[i]) * r[i]); e = up(e + q); if (q > big) { big = q; ax = i; } }
  if (c.v.u <= 0) { ax = -1; return false; }
  return dn(c.v.l - e) > 0; }
// x in [x0,1]: side conditions, and one of the two criteria, with the scaled quantities a/tau, E/tau, Gamma/tau
static I SIG, QC, QM, IX0;
// first-order jets: value and the derivatives in eta and alpha (the second-order entries of J are not used here)
static J f1(I v, I e, I a) { return {v, e, a, 0., 0., 0.}; }
static J crits(D ec, D re, D ac, D ra, int which) { I h = ex(around(I(ec), re)), A = ex(around(I(ac), ra)), o(1); J S2 = spline(ec, re, ac, ra);
  J H = f1(h, h, 0.), AA = f1(A, 0., A), S = f1(S2.v, S2.e, S2.a), Se = f1(S2.e, S2.ee, S2.ea), Sa = f1(S2.a, S2.ea, S2.aa); auto k = [](I c) { return f1(c, 0., 0.); };
  J th = inv(J(1) + k(I(88) * inv(I(10000))) * AA), iq = inv(H + J(.5)), q = J(1) - J(.5) * iq, c9 = k(I(9) * inv(I(10))), c39 = k(I(39) * inv(I(10))), c1 = k(I(115) * inv(I(100)));
  J D0 = k(I(62) * inv(I(100))) + c39 * H + c9 * H * iq + c1 * th, iD = inv(D0), kap = (c39 * H + c9 * H * iq * (J(.5) * iq)) * iD, rho = J(-1) * c1 * th * (J(1) - th) * iD; (void)q;
  J r = inv(J(1) + H * AA * iD), M = J(1) + (J(1) - J(2) * r) * S, ab = r * iD * (J(1) - r * S), eb = r * r * iD * (Se - (J(1) - kap) * M), gb = r * r * iD * ((rho - kap) * M + Sa - Se);
  J Z = ab + inv(AA) * (J(1) + eb + J(2) * gb), w = J(1) + H, Y = w + (ab - eb) * k(IX0);
  if (which == 3) return J(1) + J(2) * (J(1) - r) * S + H * AA * iD * (kap * M + Se) - k(I(.00501));
  if (which == 4) return Z;
  return which == 1 ? J(4) * (k(QC) + AA * w * w * k(SIG)) * Z - Y * Y : H * AA * Z - k(QM) * Y; }
static bool crit(D ec, D re, D ac, D ra, int which, D &mid, int &ax) { J B = crits(ec, re, ac, ra, which), c = crits(ec, 0, ac, 0, which); D p = up(mag(B.e) * re), q = up(mag(B.a) * ra); mid = c.v.u; ax = p > q ? 1 : 2;
  return okI(B.e) && okI(B.a) && (B.v.l > 0 || dn(c.v.l - up(p + q)) > 0); }
static bool diag(const Box &b, int &ax) { D ec = .5 * (b.a[2] + b.a[3]), ac = .5 * (b.a[4] + b.a[5]), re = up(std::fmax(b.a[3] - ec, ec - b.a[2])), ra = up(std::fmax(b.a[5] - ac, ac - b.a[4])); ax = re > ra ? 1 : 2;
  I et(b.a[2], b.a[3]), al(b.a[4], b.a[5]), h = ex(et), A = ex(al), S0 = I(0.), o(1); J S = spline(ec, re, ac, ra); (void)S0;
  I th = inv(o + I(88) * inv(I(10000)) * A), q = h * inv(h + I(.5)), D0 = I(62) * inv(I(100)) + I(39) * inv(I(10)) * h + I(9) * inv(I(10)) * q + I(115) * inv(I(100)) * th;
  I Dh = I(39) * inv(I(10)) * h + I(9) * inv(I(10)) * q * (I(.5) * inv(h + I(.5))), DA = I(-1) * I(115) * inv(I(100)) * th * (o - th);
  I iD = inv(D0), kap = Dh * iD, rho = DA * iD, T = h * A * iD, r = inv(o + T), M = o + (o - I(2) * r) * S.v, r1 = T * r;
  I ab = r * iD * (o - r * S.v), br = S.e - (o - kap) * M, eb = r * r * iD * br, gb = r * r * iD * ((rho - kap) * M + S.a - S.e);
  if (!((o + r1 * S.v).l > 0 && (o - r * S.v).l > 0 && (o - r * S.v - r * br).l > 0 && eb.u <= (o + h).l)) return false;
  D q0; int a0x; if (!((o + I(2) * r1 * S.v + T * (kap * M + S.e)).l > .005) && !crit(ec, re, ac, ra, 3, q0, a0x)) { ax = a0x; return false; }
  I iA = ex(I(-al.u, -al.l)), Z = ab + iA * (o + eb + I(2) * gb);
  if (!(Z.l > 0) && !crit(ec, re, ac, ra, 4, q0, a0x)) { ax = a0x; return false; }
  D q1, q2; int a1, a2; bool k1 = crit(ec, re, ac, ra, 1, q1, a1), k2 = k1 || crit(ec, re, ac, ra, 2, q2, a2);
  if (k1 || k2) return true;
  ax = q2 > 0 && !(q1 > 0) ? a2 : a1;
  if (b.a[3] - b.a[2] > .02 || b.a[5] - b.a[4] > .02) return false;  // otherwise F itself on [0, X0]
  Box B = b; B.a[0] = 0; B.a[1] = 5e-4; int d; return F3d(B, d); }
static std::atomic<long> tested, acc; static std::atomic<int> bad;
template <bool (*T)(const Box &, int &)> static void rec(const Box &b, int d) { if (bad) return; tested++; int ax; if (T(b, ax)) { acc++; return; }
  if (ax < 0 || d > 80) { if (!bad.exchange(1)) printf("FAILED %s at xi[%.12g,%.12g] eta[%.12g,%.12g] al[%.12g,%.12g]\n", ax < 0 ? "(F <= 0)" : "(depth)", b.a[0], b.a[1], b.a[2], b.a[3], b.a[4], b.a[5]); return; }
  D m = .5 * (b.a[2 * ax] + b.a[2 * ax + 1]); Box l = b, r = b; l.a[2 * ax + 1] = m; r.a[2 * ax] = m; rec<T>(l, d + 1); rec<T>(r, d + 1); }
int main(int n, char **v) { FILE *f = fopen(v[1], "r"); N = atoi(v[2]); int th = n > 3 ? atoi(v[3]) : 8; long z; if (fscanf(f, "%d %d %d", &nt, &na, &nh) != 3) return 2;
  D *q[6] = {&t0, &dt, &a0, &da, &h0, &dh}; for (D *p : q) { if (fscanf(f, "%ld", &z) != 1) return 2; *p = z / 1048576.0; }
  C.resize((nt + 3) * (na + 3)); F.resize(nh + 3); for (D &p : C) { if (fscanf(f, "%ld", &z) != 1) return 2; p = z / 1048576.0; } for (D &p : F) { if (fscanf(f, "%ld", &z) != 1) return 2; p = z / 1048576.0; } fclose(f); third();
  EPS = inv(I(N)); K = I(1) + EPS; CC = n > 4 ? I(std::atof(v[4])) * inv(I(1000000)) : I(0.); I x0 = ex(I(-5e-4)); IX0 = I(ex(I(5e-4)).u); QM = I((I(1) - x0).u); I xl(x0.l);
  SIG = I(std::fmax(0, (EPS * inv(I(2) * K) * (I(2) - inv(xl * xl))).l)); QC = I((I(2) + I(1.5) * EPS * xl * xl * xl * xl * xl - CC).l);
  const D E0 = -78, E1 = std::log(20.) + 1e-12, A0 = -32, A1 = 52; const int ne = 63, nA = 71, nx = 41; bool all = true;  // another grid than verify.cpp
  auto run = [&](const char *name, long tot, auto g) { tested = acc = 0; bad = 0; std::atomic<long> k{0}; vector<std::thread> t; for (int i = 0; i < th; i++) t.emplace_back([&] { for (long s; (s = k++) < tot && !bad;) g(s); }); for (auto &p : t) p.join();
    printf("%-22s %s tested %ld accepted %ld\n", name, bad ? "FAILED" : "proved", tested.load(), acc.load()); fflush(stdout); all = all && !bad; };
  auto at = [](D a, D b, int i, int m) { return i == 0 ? a : i == m ? b : a + (b - a) * i / m; };
  auto xs = [](int i, int m) { return i == 0 ? 5e-4 : i == m ? 200. : 5e-4 * std::exp(std::log(4e5) * i / m); };
  run("x in [x0,1]", (long)ne * nA, [&](long s) { int i = s / nA, j = s % nA; rec<diag>(Box{{0, 0, at(E0, E1, i, ne), at(E0, E1, i + 1, ne), at(A0, A1, j, nA), at(A0, A1, j + 1, nA)}}, 0); });
  long tot = (long)ne * nA * nx;
  run("main range", tot, [&](long k) { long s = k * 7907 % tot; int l = s % nx; s /= nx; int i = s / nA, j = s % nA; rec<F3d>(Box{{xs(l, nx), xs(l + 1, nx), at(E0, E1, i, ne), at(E0, E1, i + 1, ne), at(A0, A1, j, nA), at(A0, A1, j + 1, nA)}}, 0); });
  puts(all ? "ALL PROVED" : "NOT proved"); return !all; }
