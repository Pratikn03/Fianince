// Own outward-rounded interval arithmetic. Directed rounding by error-free transformations (TwoSum, FMA residuals):
// an end is moved to the neighbouring double exactly when the residual shows that the rounded value is on the wrong side.
// No libm function is used in a proof step (std::fma and std::sqrt are IEEE operations; their residuals are tested).
#pragma once
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
typedef double D;
[[noreturn]] inline void die(const char* s) { printf("ABORT: %s\n", s); fflush(stdout); _Exit(3); }
static inline D nextup(D x) { if (x == 0) return 4.9406564584124654e-324; int64_t i; memcpy(&i, &x, 8); i += x > 0 ? 1 : -1; memcpy(&x, &i, 8); return x; }
static inline D nextdn(D x) { return -nextup(-x); }
static inline D twosumerr(D a, D b, D s) { D bb = s - a; return (a - (s - bb)) + (b - bb); }
static inline D addD(D a, D b) { D s = a + b; return twosumerr(a, b, s) < 0 ? nextdn(s) : s; }
static inline D addU(D a, D b) { D s = a + b; return twosumerr(a, b, s) > 0 ? nextup(s) : s; }
static const D TINY = 1e-280, GUARD = 1e-290;
static inline D mulD(D a, D b) { if (a == 0 || b == 0) return 0; D p = a * b; if (std::fabs(p) < TINY) return p - GUARD; return std::fma(a, b, -p) < 0 ? nextdn(p) : p; }
static inline D mulU(D a, D b) { if (a == 0 || b == 0) return 0; D p = a * b; if (std::fabs(p) < TINY) return p + GUARD; return std::fma(a, b, -p) > 0 ? nextup(p) : p; }
static inline D divres(D a, D b, D q) { D r = std::fma(-q, b, a); return b > 0 ? r : -r; }  // sign of a/b - q
static inline D divD(D a, D b) { if (a == 0) return 0; D q = a / b; if (std::fabs(q) < TINY || std::fabs(a) < TINY) return q - GUARD - std::fabs(q) * 1e-15; return divres(a, b, q) < 0 ? nextdn(q) : q; }
static inline D divU(D a, D b) { if (a == 0) return 0; D q = a / b; if (std::fabs(q) < TINY || std::fabs(a) < TINY) return q + GUARD + std::fabs(q) * 1e-15; return divres(a, b, q) > 0 ? nextup(q) : q; }
static inline D dmin(D a, D b) { return a < b ? a : b; }
static inline D dmax(D a, D b) { return a > b ? a : b; }
struct iv {
  D lo, hi;
  iv() : lo(0), hi(0) {}
  iv(D x) : lo(x), hi(x) { chk(); }
  iv(D a, D b) : lo(a), hi(b) { chk(); }
  void chk() const { if (!(lo <= hi && lo > -1e300 && hi < 1e300)) die("interval with non-finite or unordered ends"); }
};
static inline iv operator+(iv a, iv b) { return iv(addD(a.lo, b.lo), addU(a.hi, b.hi)); }
static inline iv operator-(iv a) { return iv(-a.hi, -a.lo); }
static inline iv operator-(iv a, iv b) { return iv(addD(a.lo, -b.hi), addU(a.hi, -b.lo)); }
static inline iv operator*(iv a, iv b) {
  if (a.lo >= 0) {
    if (b.lo >= 0) return iv(mulD(a.lo, b.lo), mulU(a.hi, b.hi));
    if (b.hi <= 0) return iv(mulD(a.hi, b.lo), mulU(a.lo, b.hi));
    return iv(mulD(a.hi, b.lo), mulU(a.hi, b.hi));
  }
  if (a.hi <= 0) return -((-a) * b);
  if (b.lo >= 0 || b.hi <= 0) return b * a;
  return iv(dmin(mulD(a.lo, b.hi), mulD(a.hi, b.lo)), dmax(mulU(a.lo, b.lo), mulU(a.hi, b.hi)));
}
static inline iv operator/(iv a, iv b) {
  if (b.hi < 0) return (-a) / (-b);
  if (!(b.lo > 0)) die("division by an interval containing 0");
  return iv(divD(a.lo, a.lo >= 0 ? b.hi : b.lo), divU(a.hi, a.hi >= 0 ? b.lo : b.hi));
}
static inline iv sqr(iv a) { if (a.lo >= 0) return iv(mulD(a.lo, a.lo), mulU(a.hi, a.hi)); if (a.hi <= 0) return iv(mulD(a.hi, a.hi), mulU(a.lo, a.lo)); D m = dmax(-a.lo, a.hi); return iv(0, mulU(m, m)); }
static inline iv hull(iv a, iv b) { return iv(dmin(a.lo, b.lo), dmax(a.hi, b.hi)); }
static inline D mag(iv a) { return dmax(-a.lo, a.hi); }
static inline iv isqrt(iv a) {
  if (!(a.lo > 0)) die("sqrt of a non-positive number");
  D l = std::sqrt(a.lo), h = std::sqrt(a.hi);
  if (std::fma(-l, l, a.lo) < 0) l = nextdn(l);
  if (std::fma(-h, h, a.hi) > 0) h = nextup(h);
  return iv(l, h);
}
static inline iv rat(long a, long b) { return iv((D)a) / iv((D)b); }
// ln 2 lies between two neighbouring doubles (checked in exact rationals by test_iv.py)
static const iv LN2(0x1.62e42fefa39efp-1, 0x1.62e42fefa39f0p-1);
struct ExpTab {
  iv c[8], T[64], step;  // c[n] = 1/n!, T[j] = 2^(j/64)
  ExpTab() {
    c[0] = iv(1); for (int n = 1; n < 8; n++) c[n] = c[n - 1] / iv((D)n);
    step = LN2 / iv(64);
    for (int j = 0; j < 64; j++) {  // Taylor degree 24 at y=j*step in [0,.6931]; remainder <= 2 y^25/25! < 1e-28
      iv y = iv((D)j) * step, s(1), t(1); for (int n = 1; n <= 24; n++) { t = t * y / iv((D)n); s = s + t; }
      T[j] = s + iv(0, 1e-28);
    }
  }
};
static const ExpTab ET;
static inline iv expr(iv x) {  // short interval x, |x| < 690: enclosure of exp on x
  D kk = std::floor(x.lo * 92.332482616893656); iv r = x - iv(kk) * ET.step;
  if (!(r.lo > -.012 && r.hi < .012)) die("exp: reduction");
  iv s = ET.c[6]; for (int n = 5; n >= 0; n--) s = s * r + ET.c[n];
  s = s + iv(-1e-17, 1e-17);  // |r|^7/7! e^{|r|} < 7.3e-18
  int k = (int)kk, j = ((k % 64) + 64) % 64, q = (k - j) / 64;
  D f = std::ldexp(1., q);  // exact power of two, q > -1000
  return s * ET.T[j] * iv(f);
}
static inline iv iexp(iv x) {
  if (x.hi > 600) die("exp: large argument");
  if (x.hi < -600) return iv(0, 1e-259);  // e^-600 < 2.7e-261
  if (x.lo < -600) return iv(0, expr(iv(x.hi)).hi);
  if (x.hi - x.lo < 1e-9) return expr(x);
  return iv(expr(iv(x.lo)).lo, expr(iv(x.hi)).hi);
}
// 1/sqrt(2 pi): bounds checked in test_iv.py by exact rationals (Machin's formula)
static const iv ISQ2PI(0.39894228040143265, 0.39894228040143272);
static inline iv phi(iv x) { return iexp(-(sqr(x) * iv(.5))) * ISQ2PI; }
// int_0^x phi for a point (or very short) x >= 0: phi(x) sum x^(2n+1)/(2n+1)!!
static inline iv Phi0pos(iv x) {
  iv t = x, s = x, x2 = sqr(x); int n = 1;
  for (;; n++) { t = t * x2 / iv((D)(2 * n + 1)); s = s + t; if (t.hi < 1e-22 * s.lo + 1e-300 && x2.hi < .5 * (2 * n + 3)) break; if (n > 2000) die("Phi0"); }
  s = s + iv(0, mulU(2, t.hi));  // the later terms fall at least by the factor 1/2
  return s * phi(x);
}
static inline iv Phi0(iv x) { if (x.lo >= 0) return Phi0pos(x); if (x.hi <= 0) return -Phi0pos(-x); die("Phi0: sign"); }
// L(z) for a point z and a double th > 0, |th z| <= 1/2, by series without cancellation
static inline iv Lz(D z, D th) {
  if (z == 0) return iv(0);
  iv y = iv(th) * iv(z); if (mag(y) > .5) die("L: range");
  if (z > 0) {  // (1-e^{-y})/th = z sum (-y)^n/(n+1)!
    iv s(0); const int M = 18; iv f[M + 1]; f[0] = iv(1); for (int n = 1; n <= M; n++) f[n] = f[n - 1] / iv((D)(n + 1));
    s = f[M]; for (int n = M - 1; n >= 0; n--) s = f[n] - y * s;
    return iv(z) * (s + iv(-1e-22, 1e-22));  // |rest| <= y^19/20! < 1e-24
  }
  // ln(1+y)/th = z (2/(2+y)) sum q^n/(2n+1), q = (y/(2+y))^2 <= 1/9
  iv e = iv(2) + y, q = sqr(y / e), s(0); const int M = 22;
  for (int n = M; n >= 0; n--) s = s * q + iv(1) / iv((D)(2 * n + 1));
  return iv(z) * (iv(2) / e) * (s + iv(0, 1e-22));  // rest <= q^23/47*9/8 < 3e-24
}
