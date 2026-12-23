// Program of scripts/check_kyle_fee_envelopes.py (Technical Appendix, sec:kyle_fee_envelopes).
// Outward-rounded enclosure of all solutions of the limit problem (LP_z).  Compile with -O2/-O3 -ffp-contract=off (no fused operations).
// Every bound is a double obtained by round-to-nearest operations followed by an explicit outward step (up/dn) after EACH operation.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <random>
#include <vector>
#include <cfloat>
#include <limits>
static_assert(FLT_EVAL_METHOD == 0 && std::numeric_limits<double>::is_iec559 && sizeof(long long) == 8, "IEEE binary64 without excess precision is needed");
#ifdef __FAST_MATH__
#error "fast math is not allowed"
#endif
using std::max; using std::min; using std::vector;
constexpr double EPS = 4.5e-16, TINY = 1e-300, INF = 1e9;  // INF stands for +infinity: a bound B = INF says nothing about Q, and it is only used through
// the lower weight exp(-(INF-y)^2/2), whose bound is 0, and through B-A > 50 in form()
static inline double up(double x) { return x + (std::fabs(x) * EPS + TINY); }
static inline double dn(double x) { return x - (std::fabs(x) * EPS + TINY); }
// exp for t in [-690, 2]: argument reduction with a split ln 2 (k*LN2H exact for |k|<2^11), Taylor degree 14 on |r|<0.3472.
// relative error < 1e-14 (remainder 0.3472^15/15!*1.4 < 2e-19; rounding of r: < 3e-16 absolute; Horner: < 2e-15); padded by 1e-13.
static inline double expr0(double t) {
    const double LN2H = 0x1.62e42fee00000p-1, LN2L = 0x1.a39ef35793c76p-33, IL = 1.4426950408889634;
    double k = std::nearbyint(t * IL);
    double r = (t - k * LN2H) - k * LN2L;
    double s = 1.0 / 87178291200.0;
    const double c[14] = {1.0 / 6227020800.0, 1.0 / 479001600.0, 1.0 / 39916800.0, 1.0 / 3628800.0, 1.0 / 362880.0, 1.0 / 40320.0,
                          1.0 / 5040.0, 1.0 / 720.0, 1.0 / 120.0, 1.0 / 24.0, 1.0 / 6.0, 0.5, 1.0, 1.0};
    for (int i = 0; i < 14; i++) s = s * r + c[i];
    union { long long i; double d; } u;
    u.i = ((long long)k + 1023) << 52;
    return s * u.d;
}
static inline double expu(double t) { double e = expr0(t < -690 ? -690 : t); return e * (1 + 1e-13) + TINY; }
static inline double expl(double t) { double e = expr0(t < -690 ? -690 : t) * (1 - 1e-13); return t < -690 ? 0.0 : e; }
struct Iv { double l, h; };
static inline Iv operator+(Iv a, Iv b) { return {dn(a.l + b.l), up(a.h + b.h)}; }
static inline Iv operator-(Iv a, Iv b) { return {dn(a.l - b.h), up(a.h - b.l)}; }
static inline Iv operator*(Iv a, Iv b) {
    double p = a.l * b.l, q = a.l * b.h, r = a.h * b.l, s = a.h * b.h;
    return {dn(min(min(p, q), min(r, s))), up(max(max(p, q), max(r, s)))};
}
static inline Iv operator/(Iv a, Iv b) {
    if (b.l <= 0) { std::puts("DIV"); std::exit(9); }
    double p = a.l / b.l, q = a.l / b.h, r = a.h / b.l, s = a.h / b.h;
    return {dn(min(min(p, q), min(r, s))), up(max(max(p, q), max(r, s)))};
}
static inline Iv pt(double x) { return {x, x}; }
static inline Iv sqrti(Iv a) { return {max(0.0, dn(std::sqrt(max(0.0, a.l)))), up(std::sqrt(max(0.0, a.h)))}; }
static const Iv ISQ2PI = {0.39894228040143265, 0.39894228040143270};  // 1/sqrt(2 pi)=0.398942280401432677939946...
static inline Iv phi(Iv t) {  // t.l>=0 or t.h<=0 or a point
    double a = std::fabs(t.l), b = std::fabs(t.h), hi = max(a, b), lo = (t.l <= 0 && t.h >= 0) ? 0 : min(a, b);
    return Iv{expl(-up(hi * hi) / 2), expu(-dn(lo * lo) / 2)} * ISQ2PI;
}
static Iv sf_pt(double x) {  // 1-Phi(x) at the double x
    if (x < 0) { Iv s = sf_pt(-x); return pt(1) - s; }
    Iv f = phi(pt(x)), X = pt(x);
    if (x > 7) return {0.0, up(f.h / x)};
    Iv term = X, s = X, x2 = X * X;  // Phi-1/2 = phi(x) sum x^(2k+1)/(2k+1)!!
    if (x == 0) return {0.5, 0.5};
    int k = 1;
    for (; k < 400; k++) {
        term = term * x2 / pt(2 * k + 1); s = s + term;
        if (2 * k + 3 > 2 * x2.h && term.h < 1e-19 * s.l) break;
    }
    if (k >= 400) { std::puts("SF"); std::exit(9); }
    s.h = up(s.h + 2 * term.h);  // ratio of later terms < 1/2
    Iv r = pt(0.5) - f * s;
    return {max(0.0, r.l), r.h};
}
static Iv sf(Iv x) { return {sf_pt(x.h).l, sf_pt(x.l).h}; }

struct Grid {  // x-cells for v=z+x, y nodes, q lattice
    int n, ny, m, nq; double dx, dy, dq, Y;
    vector<double> x, y; vector<Iv> SF, PH;  // tables of 1-Phi, phi on the lattice dq*k, |k|<=nt
    int nt;
    Grid(int n_, double dx_, int ny_, double dy_, int m_, double qmax) : n(n_), ny(ny_), m(m_), dx(dx_), dy(dy_) {
        dq = dy / m; Y = ny * dy; nq = (int)std::floor(qmax / dq + 0.5);
        for (int i = 0; i <= n; i++) x.push_back(i * dx);
        for (int j = -ny; j <= ny; j++) y.push_back(j * dy);
        nt = ny * m + nq + m;
        SF.resize(nt + 1); PH.resize(nt + 1);
        for (int k = 0; k <= nt; k++) { SF[k] = sf_pt(k * dq); PH[k] = phi(pt(k * dq)); }
    }
    Iv S(int k) const { return k >= 0 ? SF[k] : pt(1) - SF[-k]; }
    Iv P(int k) const { return PH[k < 0 ? -k : k]; }
};
// dx, dy, dq must be dyadic so that nodes are exact doubles.
struct Zbox {
    double zl, zu; Iv z, kap, M, massT, phK; double sk; vector<double> m0l, m0u, mbu, mbl; double U; vector<Iv> sfz;
    Zbox(const Grid& g, double a, double b) : zl(a), zu(b) {
        Iv Z{a, b}; z = Z;
        Iv s1 = sf_pt(a), s2 = sf_pt(b);
        kap = {dn(1 - up(2 * s1.h)), up(1 - dn(2 * s2.l))};
        // 2z(phi(z)-z sf(z)): enclosed by E a^2 bound; M = sqrt(.)/z = sqrt(2(phi/z - sf)), decreasing in z
        Iv t = (phi(pt(a)) / pt(a) - s1) * pt(2); M = sqrti(t);
        const double Ea2 = up(up(2 * b) * up(phi(pt(a)).h - dn(a * s1.l)));  // phi-z sf decreasing in z
        vector<Iv> sl, su, pl, pu;
        for (int i = 0; i <= g.n; i++) {
            Iv va = pt(a) + pt(g.x[i]), vb = pt(b) + pt(g.x[i]);
            sl.push_back(sf(va)); su.push_back(sf(vb)); pl.push_back(phi(va)); pu.push_back(phi(vb));
        }
        sfz.resize(g.n + 1);
        for (int i = 0; i <= g.n; i++) sfz[i] = {su[i].l, sl[i].h};
        for (int i = 0; i < g.n; i++) {
            Iv ma = sl[i] - sl[i + 1], mb = su[i] - su[i + 1];  // cell mass decreasing in z
            m0u.push_back(ma.h); m0l.push_back(max(0.0, mb.l));
            // conditional mean of V in the cell increases with z; also inside the cell
            double lo = dn(a + g.x[i]), hi = up(b + g.x[i + 1]);
            if (ma.l > 0) lo = max(lo, ((pl[i] - pl[i + 1]) / ma).l);
            if (mb.l > 0) hi = min(hi, ((pu[i] - pu[i + 1]) / mb).h);
            mbl.push_back(lo); mbu.push_back(hi);
        }
        U = up(std::sqrt(Ea2));
        massT = sfz[g.n]; phK = {pu[g.n].l, pl[g.n].h};
        // p(y) <= sqrt2 |y| + sk, sk = 2 sqrt(log(sqrt2/kappa)); crude upper bound of the logarithm by a verified search
        double s = 0; Iv tgt = pt(1.4142135623730952) / kap;  // up of sqrt 2
        while (expl(up(s * s / 4) > 2 ? 2 : dn(s * s / 4)) < tgt.h) { s += 0.01; if (s * s / 4 > 2) break; }
        if (s * s / 4 > 2) { // use exp(-t) form
            s = 0; while (expu(-dn(s * s / 4)) > dn(1 / tgt.h)) s += 0.01;
        }
        sk = up(s);
    }
};
struct Env { vector<double> A, B, Am, Bm; };  // A<=Q(z+x_i)<=B, Am<=-Q(-z-x_i)<=Bm at nodes i=0..n
struct Work { vector<double> wu, wl, wum, wlm; };

// upper bound of p(y) over all measurable Q with Q in [A_i,B_{i+1}] on cell i (and mirrored on the left)
static double p_up(const Grid& g, const Zbox& Z, const double* A, const double* B, const double* Am, const double* Bm, double y, Work& W) {
    const int n = g.n;
    W.wu.resize(n); W.wl.resize(n); W.wum.resize(n); W.wlm.resize(n);
    double *wu = W.wu.data(), *wl = W.wl.data(), *wum = W.wum.data(), *wlm = W.wlm.data();
    for (int i = 0; i < n; i++) {
        double lo = A[i], hi = B[i + 1], d1 = lo - y, d2 = y - hi;
        double dmin = max(0.0, dn(max(d1, d2))), dmax = up(max(std::fabs(d1), std::fabs(d2)));
        wu[i] = expu(-dn(dmin * dmin) / 2); wl[i] = expl(-up(dmax * dmax) / 2);
    }
    for (int i = 0; i < n; i++) {
        double lo = -Bm[i + 1], hi = -Am[i], d1 = lo - y, d2 = y - hi;
        double dmin = max(0.0, dn(max(d1, d2))), dmax = up(max(std::fabs(d1), std::fabs(d2)));
        wum[i] = expu(-dn(dmin * dmin) / 2); wlm[i] = expl(-up(dmax * dmax) / 2);
    }
    double dt = max(0.0, dn(A[n] - y)), wT = expu(-dn(dt * dt) / 2);
    double dtm = max(0.0, dn(y + Am[n])), wTm = expu(-dn(dtm * dtm) / 2);
    double y2 = y * y, bl = expl(-up(y2) / 2), bu = expu(-dn(y2) / 2);
    const double *mu = Z.m0u.data(), *ml = Z.m0l.data(), *Vu = Z.mbu.data(), *Vl = Z.mbl.data();
    double c = 0;  // floating-point Dinkelbach iteration; its accuracy is irrelevant for validity
    for (int it = 0; it < 40; it++) {
        double nu = 0, de = bl * Z.kap.l;
        for (int i = 0; i < n; i++) {
            double w = Vu[i] > c ? mu[i] * wu[i] : ml[i] * wl[i], u = -Vl[i] > c ? mu[i] * wum[i] : ml[i] * wlm[i];
            nu += w * Vu[i] - u * Vl[i]; de += w + u;
        }
        nu += wT * Z.phK.h; de += wT * Z.massT.h;
        double c2 = nu / de;
        if (std::fabs(c2 - c) < 1e-10 * (1 + std::fabs(c))) { c = c2; break; }
        c = c2;
    }
    // rigorous: p <= c + G+/Zlo
    double pos = 0, neg = 0, ze = 0;
    for (int i = 0; i < n; i++) {
        double t = up(Vu[i] - c), tm = up(-Vl[i] - c);
        double a = up(up(t * mu[i]) * wu[i]), b = dn(dn(-t * ml[i]) * wl[i]);
        double am = up(up(tm * mu[i]) * wum[i]), bm = dn(dn(-tm * ml[i]) * wlm[i]);
        pos = up(pos + (t > 0 ? a : 0.0)); neg = dn(neg + (t > 0 ? 0.0 : max(0.0, b)));
        pos = up(pos + (tm > 0 ? am : 0.0)); neg = dn(neg + (tm > 0 ? 0.0 : max(0.0, bm)));
        ze = dn(ze + dn(ml[i] * wl[i])); ze = dn(ze + dn(ml[i] * wlm[i]));
    }
    // the at most two (z varies: a few) cells that may contain c: extra (wu-wl) m0 (cell width + z width)
    double ext = up(g.dx + up(Z.zu - Z.zl));
    for (int i = 0; i < n; i++) {
        double a = dn(Z.zl + g.x[i]), b = up(Z.zu + g.x[i + 1]);
        if (a <= c && c <= b) pos = up(pos + up(up(mu[i] * up(wu[i] - wl[i])) * ext));
        if (a <= -c && -c <= b) pos = up(pos + up(up(mu[i] * up(wum[i] - wlm[i])) * ext));
    }
    // band
    if (c >= 0) neg = dn(neg + dn(dn(c * Z.kap.l) * bl)); else pos = up(pos + up(up(-c * Z.kap.h) * bu));
    // tails: right int_K (v-c)_+ phi <= phi(K) + (-c)_+ sf(K); left int_{v>K} (-v-c)_+ phi <= (-c)_+ sf(K)
    double cm = max(0.0, -c);
    double Kl = dn(Z.zl + g.x[n]);
    double Rt = c >= 0 ? (c < Kl ? up(Z.phK.h - dn(c * Z.massT.l)) : Z.phK.h) : up(Z.phK.h + up(cm * Z.massT.h));
    pos = up(pos + up(wT * Rt)); pos = up(pos + up(wTm * up(cm * Z.massT.h)));
    ze = dn(ze + dn(bl * Z.kap.l));
    double G = up(pos - neg);
    return G <= 0 ? up(c) : up(c + up(G / ze));
}
struct PB { vector<double> pu, pl; };  // p at the y nodes: pl<=p<=pu
static bool sym(const Env& e) { return e.A == e.Am && e.B == e.Bm; }
static void p_env(const Grid& g, const Zbox& Z, const Env& e, PB& P) {
    int N = 2 * g.ny + 1; P.pu.assign(N, 0); P.pl.assign(N, 0); Work W; bool s = sym(e);
    for (int j = 0; j < N; j++) P.pu[j] = p_up(g, Z, e.A.data(), e.B.data(), e.Am.data(), e.Bm.data(), g.y[j], W);
    for (int j = 0; j < N; j++) {
        double t = s ? P.pu[N - 1 - j] : p_up(g, Z, e.Am.data(), e.Bm.data(), e.A.data(), e.B.data(), -g.y[j], W);
        P.pl[j] = -t;
    }
    for (int j = 0; j < N; j++) {  // a priori |p| bound
        double b = up(up(1.4142135623730952 * std::fabs(g.y[j])) + Z.sk);
        P.pu[j] = min(P.pu[j], b); P.pl[j] = max(P.pl[j], -b);
    }
    for (int j = N - 2; j >= 0; j--) P.pu[j] = min(P.pu[j], P.pu[j + 1]);  // p is nondecreasing
    for (int j = 1; j < N; j++) P.pl[j] = max(P.pl[j], P.pl[j - 1]);
}
// upper bound of pbar(q) at q = k dq, given node values pu (step function pu[j+1] on cell j)
static double pbar_up(const Grid& g, const double* pu, int k, double sk) {
    int N = 2 * g.ny + 1; double pos = 0, neg = 0;
    // y<-Y : p <= pu[0]
    auto add = [&](double p, double wl, double wu) { if (p > 0) pos = up(pos + up(p * wu)); else neg = dn(neg + max(0.0, dn(-p * wl))); };
    Iv prev = g.S(-g.ny * g.m - k);
    add(pu[0], max(0.0, dn(1 - prev.h)), up(1 - prev.l));
    for (int j = 0; j + 1 < N; j++) {
        Iv nx = g.S((j + 1 - g.ny) * g.m - k);
        add(pu[j + 1], max(0.0, dn(prev.l - nx.h)), up(prev.h - nx.l)); prev = nx;
    }
    // y>Y: p <= sqrt2 y + sk : (sqrt2 q + sk) sf(Y-q) + sqrt2 phi(Y-q)
    int d = g.ny * g.m - k; double q = std::fabs(k * g.dq);
    double t = up(up(up(up(1.4142135623730952 * q) + sk) * g.S(d).h) + up(1.4142135623730952 * g.P(d).h));
    pos = up(pos + t);
    return up(pos - neg);
}
// upper bound of pbar(q)-pbar(0), q = k dq >= 0, k even: int p(y) [phi(y-q)-phi(y)] dy; the bracket changes sign once, at y=q/2.
static double diff_up(const Grid& g, const double* pu, const double* pl, int k, double sk) {
    int N = 2 * g.ny + 1, h = k / 2; double pos = 0, neg = 0;
    auto add = [&](double p, Iv w) { double wl = max(0.0, w.l), wu = max(0.0, w.h); if (p > 0) pos = up(pos + up(p * wu)); else neg = dn(neg + dn(-p * wl)); };
    for (int j = 0; j + 1 < N; j++) {
        int a = (j - g.ny) * g.m, b = a + g.m;
        if (a >= h) add(pu[j + 1], (g.S(a - k) - g.S(b - k)) - (g.S(a) - g.S(b)));
        else if (b <= h) add(-pl[j], (g.S(a) - g.S(b)) - (g.S(a - k) - g.S(b - k)));
        else {
            add(pu[j + 1], (g.S(h - k) - g.S(b - k)) - (g.S(h) - g.S(b)));
            add(-pl[j], (g.S(a) - g.S(h)) - (g.S(a - k) - g.S(h - k)));
        }
    }
    int d = g.ny * g.m - k; double q = k * g.dq;
    pos = up(pos + up(up(up(up(1.4142135623730952 * q) + sk) * g.S(d).h) + up(1.4142135623730952 * g.P(d).h)));
    d = g.ny * g.m; pos = up(pos + up(up(sk * g.S(d).h) + up(1.4142135623730952 * g.P(d).h)));
    return up(pos - neg);
}
// lower bound of the same difference
static double diff_lo(const Grid& g, const double* pu, const double* pl, int k) {
    int N = 2 * g.ny + 1, h = k / 2; double pos = 0, neg = 0;
    auto add = [&](double p, Iv w) { double wl = max(0.0, w.l), wu = max(0.0, w.h); if (p > 0) pos = dn(pos + dn(p * wl)); else neg = up(neg + up(-p * wu)); };
    for (int j = 0; j + 1 < N; j++) {
        int a = (j - g.ny) * g.m, b = a + g.m;
        if (a >= h) add(pl[j], (g.S(a - k) - g.S(b - k)) - (g.S(a) - g.S(b)));
        else if (b <= h) add(-pu[j + 1], (g.S(a) - g.S(b)) - (g.S(a - k) - g.S(b - k)));
        else {
            add(pl[j], (g.S(h - k) - g.S(b - k)) - (g.S(h) - g.S(b)));
            add(-pu[j + 1], (g.S(a) - g.S(h)) - (g.S(a - k) - g.S(h - k)));
        }
    }
    // y>Y: p>=pl[last]; y<-Y: p<=pu[0]
    if (pl[N - 1] < 0) neg = up(neg + up(-pl[N - 1] * g.S(g.ny * g.m - k).h));
    if (pu[0] > 0) neg = up(neg + up(pu[0] * g.S(g.ny * g.m).h));
    return dn(pos - neg);
}
static double massbound(const Grid& g, const Zbox& Z, const Env& e, int i, bool right) {
    const vector<double>&a = right ? e.A : e.Am, &o = right ? e.Am : e.A;
    double s = 0; for (int k = 0; k < i; k++) s = dn(s + dn(a[k] * Z.m0l[k]));
    for (int k = 0; k < g.n; k++) s = dn(s + dn(o[k] * Z.m0l[k]));
    double r = up(Z.M.h - s); if (r < 0) return -1;
    return Z.sfz[i].l > 0 ? up(r / Z.sfz[i].l) : INF;
}
// one step; returns false if the envelope is empty (no solution in it)
static bool step(const Grid& g, const Zbox& Z, Env& e, PB& P) {
    p_env(g, Z, e, P);
    int N = 2 * g.ny + 1; bool s = sym(e);
    for (int side = 0; side < (s ? 1 : 2); side++) {
        vector<double> u(N), lneg(N), lo_(N);  // u: upper p for this side's orientation; lneg: upper bound of -p
        for (int j = 0; j < N; j++) { u[j] = side == 0 ? P.pu[j] : -P.pl[N - 1 - j]; }
        for (int j = 0; j < N; j++) { double l = side == 0 ? P.pl[j] : -P.pu[N - 1 - j]; lneg[N - 1 - j] = -l; lo_[j] = l; }
        // pbar(q) >= -[upper bound of the smoothed -p] ; -p(-.) is nondecreasing: evaluate at -q
        vector<double>&A = side == 0 ? e.A : e.Am, &B = side == 0 ? e.B : e.Bm;
        int ka = 0, kb = 0;
        if (pbar_up(g, u.data(), 0, Z.sk) < 0) return false;
        // candidates are even multiples 2k of dq
        const int nq = g.nq / 2; const double dq = 2 * g.dq;
        auto okA = [&](int k, double x) { return pbar_up(g, u.data(), 2 * k, Z.sk) <= x || diff_up(g, u.data(), lo_.data(), 2 * k, Z.sk) <= x; };
        auto okB = [&](int k, double x) { return -pbar_up(g, lneg.data(), -2 * k, Z.sk) >= x || diff_lo(g, u.data(), lo_.data(), 2 * k) >= x; };
        for (int i = 0; i <= g.n; i++) {
            const double x = g.x[i];
            int lo = min(nq, max(ka, (int)std::floor(A[i] / dq))), a = lo - 1, b = lo, st = 2;
            while (b <= nq && okA(b, x)) { a = b; b += st; st *= 2; }
            b = min(b, nq + 1);
            while (b - a > 1) { int c = (a + b) / 2; if (okA(c, x)) a = c; else b = c; }
            if (a >= lo) { ka = a; A[i] = max(A[i], a * dq); }
            int c0 = (int)std::ceil(min(B[i], nq * dq) / dq); c0 = min(nq, c0);
            if (okB(c0, x)) {
                int bb = c0, aa = c0 - 2; st = 4;
                while (aa >= kb && okB(aa, x)) { bb = aa; aa -= st; st *= 2; }
                aa = max(aa, kb - 1);
                while (bb - aa > 1) { int c = (aa + bb) / 2; if (okB(c, x)) bb = c; else aa = c; }
                kb = max(0, bb); B[i] = min(B[i], bb * dq);
            }
        }
        for (int i = 1; i <= g.n; i++) A[i] = max(A[i], A[i - 1]);
        for (int i = 0; i <= g.n; i++) { double b = massbound(g, Z, e, i, side == 0); if (b < 0) return false; B[i] = min(B[i], b); }
        for (int i = g.n - 1; i >= 0; i--) B[i] = min(B[i], B[i + 1]);
        for (int i = 0; i <= g.n; i++) if (A[i] > B[i]) return false;
    }
    if (s) { e.Am = e.A; e.Bm = e.B; }
    return true;
}
static double T0() { return clock() / double(CLOCKS_PER_SEC); }
static Env init(const Grid& g, const Zbox& Z) {
    Env e;
    for (int i = 0; i <= g.n; i++) { e.A.push_back(0); e.B.push_back(Z.sfz[i].l > 0 ? min(INF, up(Z.M.h / Z.sfz[i].l)) : INF); }
    e.Am = e.A; e.Bm = e.B; return e;
}
static Env refine(const Grid& c, const Env& e, const Grid& f) {
    auto R = [&](const vector<double>& A, const vector<double>& B, vector<double>& a, vector<double>& b) {
        for (int i = 0; i <= f.n; i++) {
            int lo = min(c.n, (int)std::floor(f.x[i] / c.dx)), hi = (int)std::ceil(f.x[i] / c.dx);
            a.push_back(A[lo]); b.push_back(hi <= c.n ? B[hi] : INF);
        } };
    Env r; R(e.A, e.B, r.A, r.B); R(e.Am, e.Bm, r.Am, r.Bm); return r;
}
struct Form { double num, zu; };  // omega(y) >= num/(4 zu) if num>0
// For all y in [ya,yb] and all measurable Q in the envelope: Z(y) N(y) >= num, Z(y) <= zu,
// N = E[6(V-m)(Q-r)-t(V-m)^2-(Q-r)^2/t | y] - 6 (E[V|y]-m)(E[Q|y]-r) <= 6 Cov(V,Q|y) - 2 sd(V|y) sd(Q|y) = 4 omega.
static Form form(const Grid& g, const Zbox& Z, const Env& e, double ya, double yb) {
    static vector<double> Wu, Wl, Lo, Hi, Va, Vb, Mu, Ml; const int n = g.n; const Form BAD{-1, 1};
    Wu.clear(); Wl.clear(); Lo.clear(); Hi.clear(); Va.clear(); Vb.clear(); Mu.clear(); Ml.clear();
    for (int s = 0; s < 2; s++) for (int i = 0; i < n; i++) {
        double lo = s ? -e.Bm[i + 1] : e.A[i], hi = s ? -e.Am[i] : e.B[i + 1];
        double va = dn(Z.zl + g.x[i]), vb = up(Z.zu + g.x[i + 1]);
        double dmin = max(0.0, dn(max(lo - yb, ya - hi))), dmax = up(max(yb - lo, hi - ya));
        Wu.push_back(expu(-dn(dmin * dmin) / 2)); Wl.push_back(expl(-up(dmax * dmax) / 2)); Lo.push_back(lo); Hi.push_back(hi);
        Va.push_back(s ? -vb : va); Vb.push_back(s ? -va : vb); Mu.push_back(Z.m0u[i]); Ml.push_back(Z.m0l[i]);
    }
    const double ym = max(std::fabs(ya), std::fabs(yb)), y0 = (ya <= 0 && yb >= 0) ? 0 : min(std::fabs(ya), std::fabs(yb));
    const Iv wb{expl(-up(ym * ym) / 2), expu(-dn(y0 * y0) / 2)};
    double S = wb.l * Z.kap.l, sv = 0, sq = 0, vv = Z.kap.l * wb.l * Z.zl * Z.zl / 3, qq = 0; const int N = 2 * n;  // floating-point centres
    for (int i = 0; i < N; i++) {
        double hi = min(Hi[i], 40.0), lo = max(Lo[i], -40.0), w = Ml[i] * std::sqrt(Wu[i] * Wl[i]), a = (Va[i] + Vb[i]) / 2, q = (lo + hi) / 2;
        S += w; sv += w * a; sq += w * q; vv += w * a * a; qq += w * q * q;
    }
    const double m = sv / S, r = sq / S, t = std::sqrt((qq / S - r * r) / (vv / S - m * m));
    if (!(t > 1e-3 && t < 1e3)) return BAD;
    double num = 0, zl = dn(wb.l * Z.kap.l), zu = up(wb.h * Z.kap.h), nvl = 0, nvu = 0, nql = 0, nqu = 0;
    auto addl = [](double& s, double f, double wu, double wl) { s = dn(s + dn(f * (f < 0 ? wu : wl))); };
    auto addu = [](double& s, double f, double wu, double wl) { s = up(s + up(f * (f > 0 ? wu : wl))); };
    const double dmaxr = max(std::fabs(yb - r), std::fabs(ya - r));
    // sup over Q beyond E0 of (Q-r)^2 exp(-(Q-y)^2/2) <= 2 (4/e) exp(-dt^2/4) + 2 (y-r)^2 exp(-dt^2/2), dt=(E0-y)_+ ; 8/e < 2.9430356
    auto supQ = [&](double dt) { return up(up(2.9430356 * expu(-dn(dt * dt) / 4)) + up(up(2 * up(dmaxr * dmaxr)) * expu(-dn(dt * dt) / 2))); };
    for (int i = 0; i < N; i++) {
        double wu = up(Wu[i] * Mu[i]), wl = dn(Wl[i] * Ml[i]);
        zu = up(zu + wu);
        if (Hi[i] - Lo[i] > 50) {  // practically unbounded cell
            const bool R = Lo[i] >= 0; double E0 = R ? Lo[i] : -Hi[i], rr = R ? r : -r, yy = R ? yb : -ya;
            double vfar = up(max(std::fabs(Va[i] - m), std::fabs(Vb[i] - m)));
            if (E0 < rr || !(R ? Va[i] >= m : Vb[i] <= m)) return BAD;  // then the cross term is >= 0
            double sup = supQ(max(0.0, dn(E0 - yy))), s1 = up(std::sqrt(sup));
            num = dn(num - up(Mu[i] * up(up(up(t * up(vfar * vfar)) * Wu[i]) + up(sup / t))));
            nqu = up(nqu + up(Mu[i] * s1)); nql = dn(nql - up(Mu[i] * s1));
            nvu = up(nvu + up(vfar * wu)); nvl = dn(nvl - up(vfar * wu));
            continue;
        }
        double best = INF * INF;  // concave in v and in Q separately: minimum at a corner
        for (double v : {Va[i], Vb[i]}) for (double q : {Lo[i], Hi[i]}) {
            Iv V = pt(v) - pt(m), D = pt(q) - pt(r), f = pt(6) * V * D - pt(t) * (V * V) - (D * D) / pt(t);
            best = min(best, f.l);
        }
        addl(num, best, wu, wl); zl = dn(zl + wl);
        addl(nvl, dn(Va[i] - m), wu, wl); addu(nvu, up(Vb[i] - m), wu, wl);
        addl(nql, dn(Lo[i] - r), wu, wl); addu(nqu, up(Hi[i] - r), wu, wl);
    }
    const Iv M = pt(m), Rr = pt(r), T = pt(t), v2 = Z.kap - pt(2) * Z.z * phi(Z.z);  // band: int v^2 phi = kappa - 2 z phi(z)
    Iv bf = Z.kap * (pt(6) * M * Rr - Rr * Rr / T - T * (M * M)) - T * v2; bf = bf * wb; num = dn(num + bf.l);
    const Iv bv = Z.kap * wb * M, bq = Z.kap * wb * Rr;
    nvl = dn(nvl - bv.h); nvu = up(nvu - bv.l); nql = dn(nql - bq.h); nqu = up(nqu - bq.l);
    for (int s = 0; s < 2; s++) {  // tails |v|>z+X
        double E0 = s ? e.Am[n] : e.A[n], rr = s ? -r : r, mm = s ? -m : m, yy = s ? -ya : yb;
        if (E0 < rr || dn(Z.zl + g.x[n]) < mm) return BAD;
        double dt = max(0.0, dn(E0 - yy)), wT = expu(-dn(dt * dt) / 2), sup = supQ(dt), am = std::fabs(m);
        double Kh = up(Z.zu + g.x[n]);  // int_K (v-m)^2 phi <= (1+m^2) sf(K) + (K+2|m|) phi(K)
        double v2t = up(up(Z.massT.h * up(1 + up(am * am))) + up(Z.phK.h * up(Kh + 2 * am)));
        num = dn(num - up(up(up(t * v2t) * wT) + up(up(sup / t) * Z.massT.h)));
        double a1 = up(up(Z.phK.h + up(am * Z.massT.h)) * wT), a2 = up(up(std::sqrt(sup)) * Z.massT.h);
        nvu = up(nvu + a1); nvl = dn(nvl - a1); nqu = up(nqu + a2); nql = dn(nql - a2); zu = up(zu + up(wT * Z.massT.h));
    }
    double x = max(std::fabs(nvl), std::fabs(nvu)), yq = max(std::fabs(nql), std::fabs(nqu));
    num = dn(num - up(up(6 * up(x * yq)) / zl));
    return {num, zu};
}
struct Result { bool ok; int boxes; double hullA, hullB, Y, Rlo, U, w1, w2; };  // w1, w2: sup of B-A over 0<=x<=1, 0<=x<=2
static Result run(double za, double zb, int lf, int ly, int iters, bool control, double* tab) {
    Result res{}; const double gx = 0.0625;
    static const Grid g(80, gx, 128, 0.125, 8, 14.0);
    Zbox Z(g, za, zb); PB P; const int J = 10; Env H; bool have = false;
    vector<Env> st{init(g, Z)};
    while (!st.empty()) {
        Env e = st.back(); st.pop_back(); bool ok = true; if (++res.boxes > 4000) return res;
        auto w = [&]() { return max(e.B[J] - e.A[J], e.Bm[J] - e.Am[J]); };
        for (int k = 0; k < 10; k++) { double w0 = w(); if (!step(g, Z, e, P)) { ok = false; break; } if (k && (w() < 0.35 || w() > .93 * w0)) break; }
        if (!ok) continue;
        if (w() < 0.35) {
            if (!have) { H = e; have = true; }
            else for (int i = 0; i <= g.n; i++) { H.A[i] = min(H.A[i], e.A[i]); H.Am[i] = min(H.Am[i], e.Am[i]); H.B[i] = max(H.B[i], e.B[i]); H.Bm[i] = max(H.Bm[i], e.Bm[i]); }
            continue;
        }
        const bool r = e.B[J] - e.A[J] >= e.Bm[J] - e.Am[J]; const double mid = r ? (e.A[J] + e.B[J]) / 2 : (e.Am[J] + e.Bm[J]) / 2;
        Env a = e, b = e; auto &aB = r ? a.B : a.Bm, &bA = r ? b.A : b.Am;
        for (int i = 0; i <= J; i++) aB[i] = min(aB[i], mid);  // Q(x_J)<=mid
        for (int i = J; i <= g.n; i++) bA[i] = max(bA[i], mid);  // Q(x_J)>=mid
        st.push_back(b); st.push_back(a);
    }
    if (!have) return res;
    for (int i = 0; i <= g.n; i++) { H.A[i] = H.Am[i] = min(H.A[i], H.Am[i]); H.B[i] = H.Bm[i] = max(H.B[i], H.Bm[i]); }
    res.hullA = H.A[J]; res.hullB = H.B[J];
    for (int k = 0; k < 30; k++) if (!step(g, Z, H, P)) return res;
    const double dx = std::ldexp(1, -lf), dy = std::ldexp(1, -ly);
    static Grid* fg = nullptr; static int klf = -1, kly = -1;
    if (!fg || klf != lf || kly != ly) { delete fg; fg = new Grid(int(5 / dx), dx, int(18 / dy), dy, 8, 16.0); klf = lf; kly = ly; }
    const Grid& f = *fg; Zbox F(f, za, zb); Env e = refine(g, H, f);
    for (int k = 0; k < iters; k++) {
        double o = 0, q = 0; for (int i = 0; i <= f.n; i++) o += min(5.0, e.B[i] - e.A[i]);
        if (!step(f, F, e, P)) return res;
        for (int i = 0; i <= f.n; i++) q += min(5.0, e.B[i] - e.A[i]);
        if (q > o * 0.99999) break;
    }
    if (control) for (int i = 0; i <= f.n; i++) { e.A[i] = e.Am[i] = max(0.0, e.A[i] - 1.5); e.B[i] += 1.5; e.Bm[i] = e.B[i]; }  // negative control: a much wider envelope
    p_env(f, F, e, P);
    double s = 0; for (int i = 0; i < f.n; i++) s = dn(s + dn(dn(2 * e.A[i]) * F.m0l[i]));
    res.Rlo = dn(za * s); res.U = F.U;
    for (int i = 0; i < f.n && f.x[i] < 2; i++) { double w = up(e.B[i + 1] - e.A[i]); res.w2 = max(res.w2, w); if (f.x[i] < 1) res.w1 = max(res.w1, w); }
    if (tab) for (int q = 0; q < 8; q++) { static const double tx[8] = {.125, .25, .5, 1, 1.5, 2, 2.5, 3}; int i = int(tx[q] / dx); tab[2 * q] = e.A[i]; tab[2 * q + 1] = e.B[i]; }
    // positivity of the form on |y|<=Y (the envelope is symmetric, so y>=0 suffices)
    const double sy = 0.0625; double Y = 0;
    for (int j = 0; j < 200; j++) {
        Form q = form(f, F, e, j * sy, (j + 1) * sy); if (!(q.num > 0)) break;
        Y += sy;
    }
    res.Y = Y; res.ok = Y > 0; return res;
}
static int selftest() {  // floating-point test of all bounds on random asymmetric envelopes and random monotone Q inside them
    std::mt19937_64 R(1); std::uniform_real_distribution<double> u(0, 1);
    Grid g(80, 0.0625, 144, 0.125, 8, 14.0); long bad = 0, n = 0, pos = 0; double tight = 1e9;
    for (int rep = 0; rep < 40; rep++) {
        double zl = 0.3 + u(R), dz = 0.01 * u(R), z = zl + dz * u(R); Zbox Z(g, zl, zl + dz); Env e;
        const int sub = 8, M = g.n * sub; vector<double> q[2];
        for (int s = 0; s < 2; s++) {
            vector<double> c(M + 1, 0.0); double sl = 1 + 4 * u(R);
            for (int i = 1; i <= M; i++) { if (i % 40 == 0) sl = std::exp(3 * u(R) - 1); c[i] = c[i - 1] + sl * g.dx / sub; if (u(R) < 0.004) c[i] += u(R); }
            q[s] = c; auto &A = s ? e.Am : e.A, &B = s ? e.Bm : e.B; double w = 0.02 + 0.5 * u(R) * (rep % 3);
            for (int i = 0; i <= g.n; i++) { A.push_back(max(0.0, c[i * sub] - w * u(R))); B.push_back(c[i * sub] + w * u(R)); }
            for (int i = 1; i <= g.n; i++) A[i] = max(A[i], A[i - 1]);
            for (int i = g.n - 1; i >= 0; i--) B[i] = min(B[i], B[i + 1]);
        }
        auto p = [&](double y) {
            double N = 0, D = (1 - 2 * sf_pt(z).l) * std::exp(-y * y / 2);
            for (int s = 0; s < 2; s++) for (int i = 0; i < M; i++) {
                double x = (i + .5) * g.dx / sub, qq = (q[s][i] + q[s][i + 1]) / 2 * (s ? -1 : 1), v = (z + x) * (s ? -1 : 1);
                double w = std::exp(-v * v / 2 - (y - qq) * (y - qq) / 2) * 0.3989422804014327 * g.dx / sub; N += v * w; D += w;
            }
            return N / D; };
        for (int j = -30; j <= 30; j++) {  // the covariance form
            double y = j * 0.25, k = 1 - 2 * sf_pt(z).l, w0 = std::exp(-y * y / 2), s0 = k * w0, sv = 0, sq = 0, vq = 0, qq = 0;
            double vv = w0 * (k - 2 * z * std::exp(-z * z / 2) * 0.3989422804014327);
            for (int s = 0; s < 2; s++) for (int i = 0; i < M; i++) {
                double x = (i + .5) * g.dx / sub, Q = (q[s][i] + q[s][i + 1]) / 2 * (s ? -1 : 1), v = (z + x) * (s ? -1 : 1);
                double w = std::exp(-v * v / 2 - (y - Q) * (y - Q) / 2) * 0.3989422804014327 * g.dx / sub;
                s0 += w; sv += v * w; sq += Q * w; vv += v * v * w; qq += Q * Q * w; vq += v * Q * w;
            }
            sv /= s0; sq /= s0;
            double c = vq / s0 - sv * sq, N4 = 6 * c - 2 * std::sqrt((vv / s0 - sv * sv) * (qq / s0 - sq * sq));
            Form f = form(g, Z, e, y - 0.02, y + 0.03); n++; if (f.num > 0) { pos++; bad += N4 < f.num / f.zu - 2e-3; }
        }
        PB P; p_env(g, Z, e, P); vector<double> ng;
        const int S = 4; const double h = g.dy / S; vector<double> yy, pp;
        for (int j = 0; j <= 2 * g.ny * S; j++) { yy.push_back(-g.Y + j * h); pp.push_back(p(yy.back())); }
        for (size_t j = 0; j < P.pu.size(); j++) {
            double t = pp[j * S]; if (std::fabs(yy[j * S]) > 11) continue;
            n++; bad += !(P.pl[j] - 2e-3 <= t && t <= P.pu[j] + 2e-3); tight = min(tight, P.pu[j] - P.pl[j]);
        }
        for (double v : P.pl) ng.push_back(v);
        for (int k = 0; k <= 80; k += 8) {
            double qv = k * g.dq, I = 0, J = 0;
            for (size_t j = 0; j < yy.size(); j++) { double a = std::exp(-(yy[j] - qv) * (yy[j] - qv) / 2) * 0.3989422804014327 * h; I += pp[j] * a; J += pp[j] * std::exp(-yy[j] * yy[j] / 2) * 0.3989422804014327 * h; }
            vector<double> m; for (int j = (int)P.pl.size() - 1; j >= 0; j--) m.push_back(-P.pl[j]);
            n += 4; bad += I > pbar_up(g, P.pu.data(), k, Z.sk) + 2e-3; bad += I < -pbar_up(g, m.data(), -k, Z.sk) - 2e-3;
            bad += I - J > diff_up(g, P.pu.data(), P.pl.data(), k, Z.sk) + 2e-3; bad += I - J < diff_lo(g, P.pu.data(), P.pl.data(), k) - 2e-3;
        }
    }
    printf("selftest: %ld comparisons (%ld with a positive form), %ld violations, smallest p-gap %.4f\n", n, pos, bad, tight); return bad != 0 || pos < 20;
}
static int prim() {  // end points of exp, 1-Phi and phi in hexadecimal; the Python script compares them with 50-digit values
    std::mt19937_64 R(7); std::uniform_real_distribution<double> u(0, 1);
    for (int i = 0; i < 1500; i++) {
        double t = i % 2 ? 2 - 6 * u(R) : 2 - 692 * u(R), x = 14 * u(R) - 5; Iv a = sf_pt(x), b = phi(pt(x));
        printf("E %a %a %a\nS %a %a %a\nP %a %a %a\n", t, expl(t), expu(t), x, a.l, a.h, x, b.l, b.h);
    }
    printf("C 0x0p0 %a %a\n", ISQ2PI.l, ISQ2PI.h); return 0;
}
int main(int ac, char** av) {
    if (ac == 2 && !std::strcmp(av[1], "selftest")) return selftest();
    if (ac == 2 && !std::strcmp(av[1], "prim")) return prim();
    if (ac == 2) {  // upper bound of U(z)=sqrt(2z(phi(z)-z(1-Phi(z)))) at a point
        double z = atof(av[1]); Iv Z{std::nextafter(z, 0.0), std::nextafter(z, 9.0)};  // contains the decimal number that was typed
        Iv t = (phi(Z) - Z * sf(Z)) * pt(2) * Z; printf("U %.17g <= %.17g\n", z, sqrti(t).h); return 0;
    }
    if (ac < 7) return 2;
    double za = atof(av[1]), zb = atof(av[2]); int N = atoi(av[3]), lf = atoi(av[4]), ly = atoi(av[5]), it = atoi(av[6]); bool ctl = ac > 7 && atoi(av[7]);
    vector<double> z; for (int i = 0; i <= N; i++) z.push_back(i == 0 ? za : i == N ? zb : za + (zb - za) * i / N);  // consecutive boxes share end points
    bool all = true;
    for (int i = 0; i < N; i++) {
        double tab[16] = {0}, t = T0(); Result r = run(z[i], z[i + 1], lf, ly, it, ctl, tab);
        printf("BOX %.17g %.17g ok %d Y %.17g w1 %.17g w2 %.17g Rlo %.17g U %.17g boxes %d hull %.3f %.3f t %.1f tab", z[i], z[i + 1], r.ok, r.Y, r.w1, r.w2, r.Rlo, r.U, r.boxes, r.hullA, r.hullB, T0() - t);
        for (double q : tab) printf(" %.17g", q);
        puts(""); fflush(stdout); all &= r.ok;
    }
    return all ? 0 : 1;
}
