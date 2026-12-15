// Branch and bound for the Tammes problem with 9 points on S^3, in exact integer arithmetic.
// Same algorithm as lean/TammesSearch.lean. Prints "open 0" when every box is closed.
//   c++ -O2 -std=c++20 -pthread -o tammes_bb tammes_bb.cpp && ./tammes_bb
#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <thread>
#include <vector>
using namespace std;
typedef int64_t I;

static const I U = 16384, U2 = U * U;  // coordinates are in units of 1/U
static const I CC = 43490624;          // ceil(c * U2)
static const I RHO = 82, RATIO = 3;

struct Box { I lo[8][4], hi[8][4]; };  // 8 points (x, y, z, h); the pole is (0, 0, 0, 1)

static const I CENTER[8][4] = {
    {0, 0, 16168, 2654}, {15243, 0, -5389, 2654}, {-7621, 13201, -5389, 2654}, {-7621, -13201, -5389, 2654},
    {0, 0, -12989, -9986}, {-12246, 0, 4330, -9986}, {6123, -10605, 4330, -9986}, {6123, 10605, 4330, -9986}};

static I mulmin(I a, I b, I c, I d) { return min(min(a * c, a * d), min(b * c, b * d)); }
static I minsq(I a, I b) { return a <= 0 && 0 <= b ? 0 : min(a * a, b * b); }
static I maxsq(I a, I b) { return max(a * a, b * b); }
static I isqrt(I n) {
    if (n <= 0) return 0;
    I r = (I)sqrtl((long double)n);
    while (r * r > n) r--;
    while ((r + 1) * (r + 1) <= n) r++;
    return r;
}

// Cut the slab [max(t0, p), q] off [p, q] if test excludes it; returns the new upper end.
template <class T> static I cutHi(T test, I t0, I p, I q) {
    if (t0 > q) return q;
    I s = max(t0, p);
    if (!test(s, q)) return q;
    return s <= p ? p - 1 : s;
}
template <class T> static I cutLo(T test, I t1, I p, I q) {
    if (p > t1) return p;
    I s = min(t1, q);
    if (!test(p, s)) return p;
    return q <= s ? q + 1 : s;
}

// The steps below return false when the box is excluded.

static bool sphereCoord(I rmn, I rmx, I &p, I &q) {
    auto tooBig = [=](I a, I b) { return U2 < rmn + minsq(a, b); };
    auto tooSmall = [=](I a, I b) { return rmx + maxsq(a, b) < U2; };
    I t0 = isqrt(U2 - rmn) + 1;
    q = cutHi(tooBig, t0, p, q);
    if (q < p) return false;
    p = cutLo(tooBig, -t0, p, q);
    if (q < p) return false;
    I dn = U2 - rmx;
    if (dn > 1) {
        I r = isqrt(dn - 1);
        if (-r <= p && p < r) p = cutLo(tooSmall, r, p, q);
        if (q < p) return false;
        if (q <= r && -r < q) q = cutHi(tooSmall, -r, p, q);
    }
    return p <= q;
}

static bool sphereStep(Box &b, int i) {
    I mn[4], mx[4], smn = 0, smx = 0;
    for (int k = 0; k < 4; k++) {
        smn += mn[k] = minsq(b.lo[i][k], b.hi[i][k]);
        smx += mx[k] = maxsq(b.lo[i][k], b.hi[i][k]);
    }
    if (U2 < smn || smx < U2) return false;
    for (int k = 0; k < 4; k++)
        if (!sphereCoord(smn - mn[k], smx - mx[k], b.lo[i][k], b.hi[i][k])) return false;
    return true;
}

// Shave [p, q] against the other factor [a, b], where rest bounds the other three products from below.
static bool shave(I a, I b, I rest, I &p, I &q) {
    auto test = [=](I x, I y) { return CC < rest + mulmin(a, b, x, y); };
    I R = CC - rest;
    if (R >= 0) {
        if (a > 0) q = cutHi(test, R / a + 1, p, q);
        else if (b < 0) p = cutLo(test, -(R / -b + 1), p, q);
    } else {
        I Rm = -R - 1;
        q = cutHi(test, b > 0 ? -(Rm / b) : p, p, q);
        if (q < p) return false;
        p = cutLo(test, a < 0 ? Rm / -a : q, p, q);
    }
    return p <= q;
}

static bool pairStep(Box &b, int i, int j) {
    I m[4], tot = 0;
    for (int k = 0; k < 4; k++) tot += m[k] = mulmin(b.lo[i][k], b.hi[i][k], b.lo[j][k], b.hi[j][k]);
    if (CC < tot) return false;
    for (int k = 0; k < 4; k++) {
        if (!shave(b.lo[i][k], b.hi[i][k], tot - m[k], b.lo[j][k], b.hi[j][k])) return false;
        if (!shave(b.lo[j][k], b.hi[j][k], tot - m[k], b.lo[i][k], b.hi[i][k])) return false;
    }
    return true;
}

static bool propagate(Box &b) {
    for (int round = 0; round < 2; round++) {
        for (int i = 0; i < 7; i++) b.hi[i + 1][3] = min(b.hi[i + 1][3], b.hi[i][3]);
        for (int i = 6; i >= 0; i--) b.lo[i][3] = max(b.lo[i][3], b.lo[i + 1][3]);
        for (int i = 0; i < 8; i++)
            if (!sphereStep(b, i)) return false;
        for (int i = 0; i < 8; i++)
            for (int j = i + 1; j < 8; j++)
                if (!pairStep(b, i, j)) return false;
    }
    return true;
}

// Is the box within RHO of the optimum, with its lower four points in some order?
static bool isFinal(const Box &b) {
    int s[4] = {0, 1, 2, 3};
    do {
        bool in = true;
        for (int i = 0; i < 8 && in; i++)
            for (int k = 0; k < 4 && in; k++) {
                I x = CENTER[i < 4 ? i : 4 + s[i - 4]][k];
                in = x - RHO <= b.lo[i][k] && b.hi[i][k] <= x + RHO;
            }
        if (in) return true;
    } while (next_permutation(s, s + 4));
    return false;
}

// Coordinate 4i+k to split, or 32 if every interval has width at most 1.
static int choose(const Box &b) {
    int widest = 32;
    I W = 1;
    for (int n = 0; n < 32; n++) {
        I w = b.hi[n / 4][n % 4] - b.lo[n / 4][n % 4];
        if (W < w) { W = w; widest = n; }
    }
    if (widest == 32) return 32;
    int pi = 8, pj = 8;
    I worst = 4 * CC;
    for (int i = 0; i < 8; i++)
        for (int j = i + 1; j < 8; j++) {
            I d = 0;
            for (int k = 0; k < 4; k++) d += (b.lo[i][k] + b.hi[i][k]) * (b.lo[j][k] + b.hi[j][k]);
            if (worst < d) { worst = d; pi = i; pj = j; }
        }
    if (pi == 8) return widest;
    int best = 32;
    I bw = 0;
    for (int t = 0; t < 2; t++) {
        int a = t ? pj : pi, c = t ? pi : pj;
        for (int k = 0; k < 4; k++) {
            I wd = b.hi[a][k] - b.lo[a][k];
            if (wd * RATIO < W) continue;
            I w = wd * max(-b.lo[c][k], b.hi[c][k]);
            if (bw < w) { bw = w; best = 4 * a + k; }
        }
    }
    return best == 32 ? widest : best;
}

// Depth-first search; boxes it cannot close within `fuel` splits are appended to `open`.
static void leaves(int fuel, Box b, vector<Box> &open, uint64_t &boxes) {
    boxes++;
    if (!propagate(b) || isFinal(b)) return;
    int n = choose(b);
    if (fuel == 0 || n == 32) { open.push_back(b); return; }
    int i = n / 4, k = n % 4;
    I mid = (b.lo[i][k] + b.hi[i][k]) >> 1;
    Box lower = b, upper = b;
    lower.hi[i][k] = mid;
    upper.lo[i][k] = mid;
    leaves(fuel - 1, lower, open, boxes);
    leaves(fuel - 1, upper, open, boxes);
}

static Box root() {
    Box b;
    for (int i = 0; i < 8; i++) {
        for (int k = 0; k < 3; k++) { b.lo[i][k] = -U; b.hi[i][k] = U; }
        b.lo[i][3] = -12489;
        b.hi[i][3] = 2655;
    }
    b.lo[0][0] = b.hi[0][0] = b.lo[0][1] = b.hi[0][1] = b.lo[1][1] = b.hi[1][1] = 0;
    b.lo[0][2] = b.lo[1][0] = b.lo[2][1] = 0;
    b.lo[3][3] = -6595;
    return b;
}

int main() {
    vector<Box> frontier;
    uint64_t top = 0;
    leaves(16, root(), frontier, top);
    atomic<size_t> next(0);
    atomic<uint64_t> boxes(top), open(0);
    vector<thread> pool;
    for (unsigned t = 0; t < max(1u, thread::hardware_concurrency()); t++)
        pool.emplace_back([&] {
            for (size_t a; (a = next++) < frontier.size();) {
                vector<Box> out;
                uint64_t n = 0;
                leaves(400, frontier[a], out, n);
                boxes += n;
                open += out.size();
            }
        });
    for (auto &t : pool) t.join();
    printf("frontier %zu, boxes %llu, open %llu\n", frontier.size(), (unsigned long long)boxes.load(),
           (unsigned long long)open.load());
    return open != 0;
}
