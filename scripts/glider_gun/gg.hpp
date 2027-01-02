// Shared bitboard B3/S23 toolkit for the Round-1 Track-A searches.
// Board<W> is a (64*W) x (64*W) dead-boundary board; W = 1 or 2.
#pragma once
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <map>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using u64 = uint64_t;
using Pt = std::pair<int, int>;
using Cells = std::vector<Pt>;

template <int W> struct Board {
    static constexpr int N = 64 * W;
    u64 r[W][N];
    Board() { std::memset(r, 0, sizeof r); }
    bool get(int x, int y) const {
        if ((unsigned)x >= (unsigned)N || (unsigned)y >= (unsigned)N) return false;
        return (r[x >> 6][y] >> (x & 63)) & 1;
    }
    void set(int x, int y) {
        if ((unsigned)x < (unsigned)N && (unsigned)y < (unsigned)N) r[x >> 6][y] |= 1ULL << (x & 63);
    }
    void clr(int x, int y) {
        if ((unsigned)x < (unsigned)N && (unsigned)y < (unsigned)N) r[x >> 6][y] &= ~(1ULL << (x & 63));
    }
#define GG_ALL for (int w = 0; w < W; ++w) for (int y = 0; y < N; ++y)
    int pop() const { int c = 0; GG_ALL c += __builtin_popcountll(r[w][y]); return c; }
    bool empty() const { u64 a = 0; GG_ALL a |= r[w][y]; return !a; }
    bool hits(const Board& o) const { u64 a = 0; GG_ALL a |= r[w][y] & o.r[w][y]; return a; }
    bool covers(const Board& o) const { u64 a = 0; GG_ALL a |= o.r[w][y] & ~r[w][y]; return !a; }
    bool operator==(const Board& o) const { u64 a = 0; GG_ALL a |= r[w][y] ^ o.r[w][y]; return !a; }
    Board operator|(const Board& o) const { Board z; GG_ALL z.r[w][y] = r[w][y] | o.r[w][y]; return z; }
    Board operator&(const Board& o) const { Board z; GG_ALL z.r[w][y] = r[w][y] & o.r[w][y]; return z; }
    Board operator^(const Board& o) const { Board z; GG_ALL z.r[w][y] = r[w][y] ^ o.r[w][y]; return z; }
    Board minus(const Board& o) const { Board z; GG_ALL z.r[w][y] = r[w][y] & ~o.r[w][y]; return z; }
    Board& operator|=(const Board& o) { GG_ALL r[w][y] |= o.r[w][y]; return *this; }
    // (this ^ ref) & mask == 0 ?
    bool same_on(const Board& ref, const Board& mask) const {
        u64 a = 0; GG_ALL a |= (r[w][y] ^ ref.r[w][y]) & mask.r[w][y]; return !a;
    }
    bool near_edge(int m) const {
        u64 a = 0;
        for (int w = 0; w < W; ++w) for (int y = 0; y < m; ++y) a |= r[w][y] | r[w][N - 1 - y];
        u64 lo = (1ULL << m) - 1, hi = ~0ULL << (64 - m);
        for (int y = 0; y < N; ++y) a |= (r[0][y] & lo) | (r[W - 1][y] & hi);
        return a;
    }
    Cells cells() const {
        Cells c;
        for (int y = 0; y < N; ++y) for (int w = 0; w < W; ++w)
            for (u64 v = r[w][y]; v; v &= v - 1) c.push_back({w * 64 + __builtin_ctzll(v), y});
        return c;
    }
    static Board of(const Cells& c, int ox = 0, int oy = 0) {
        Board b; for (auto [x, y] : c) b.set(x + ox, y + oy); return b;
    }
    Board shifted(int dx, int dy) const {  // slow-ish generic shift
        Board z;
        for (int y = 0; y < N; ++y) {
            int sy = y - dy; if (sy < 0 || sy >= N) continue;
            if constexpr (W == 1) z.r[0][y] = dx >= 0 ? (dx < 64 ? r[0][sy] << dx : 0) : (-dx < 64 ? r[0][sy] >> -dx : 0);
            else {
                unsigned __int128 v = ((unsigned __int128)r[1][sy] << 64) | r[0][sy];
                v = dx >= 0 ? (dx < 128 ? v << dx : 0) : (-dx < 128 ? v >> -dx : 0);
                z.r[0][y] = (u64)v; z.r[1][y] = (u64)(v >> 64);
            }
        }
        return z;
    }
    u64 hash() const {
        u64 h = 0x9e3779b97f4a7c15ULL;
        GG_ALL if (u64 v = r[w][y]) {
            v ^= (u64)(y + 1000 * w) * 0xbf58476d1ce4e5b9ULL;
            v = (v ^ (v >> 30)) * 0x94d049bb133111ebULL;
            h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return h;
    }
};

template <int W> static inline void rowl(const Board<W>& g, int w, int y, u64& l, u64& rr) {
    u64 m = g.r[w][y];
    l = m << 1; rr = m >> 1;
    if constexpr (W == 2) { if (w == 1) l |= g.r[0][y] >> 63; else rr |= g.r[1][y] << 63; }
}

template <int W> inline Board<W> step(const Board<W>& g) {
    constexpr int N = Board<W>::N;
    Board<W> out;
    for (int w = 0; w < W; ++w) {
        alignas(16) u64 h0[N + 2], h1[N + 2];
        h0[0] = h1[0] = h0[N + 1] = h1[N + 1] = 0;
        for (int y = 0; y < N; ++y) {
            u64 m = g.r[w][y], l, rr; rowl<W>(g, w, y, l, rr);
            u64 x = l ^ rr;
            h0[y + 1] = x ^ m; h1[y + 1] = (l & rr) | (x & m);
        }
        for (int y = 0; y < N; ++y) {
            u64 a0 = h0[y], a1 = h1[y], b0 = h0[y + 1], b1 = h1[y + 1], c0 = h0[y + 2], c1 = h1[y + 2];
            u64 ab0 = a0 ^ b0, s0 = ab0 ^ c0, k1 = (a0 & b0) | (ab0 & c0);
            u64 ab1 = a1 ^ b1, t1 = ab1 ^ c1, u2 = (a1 & b1) | (ab1 & c1);
            u64 s1 = t1 ^ k1, v2 = t1 & k1, s2 = u2 ^ v2, s3 = u2 & v2;
            out.r[w][y] = ~s3 & ((~s2 & s1 & s0) | (s2 & ~s1 & ~s0 & g.r[w][y]));
        }
    }
    return out;
}

template <int W> inline Board<W> dil(const Board<W>& g) {
    constexpr int N = Board<W>::N;
    Board<W> out;
    for (int w = 0; w < W; ++w) {
        u64 h[N + 2]; h[0] = h[N + 1] = 0;
        for (int y = 0; y < N; ++y) { u64 l, rr; rowl<W>(g, w, y, l, rr); h[y + 1] = g.r[w][y] | l | rr; }
        for (int y = 0; y < N; ++y) out.r[w][y] = h[y] | h[y + 1] | h[y + 2];
    }
    return out;
}

// 64x64 window of a 128x128 board with its corner at (x0, y0); cells off the board are dead.
inline Board<1> crop(const Board<2>& g, int x0, int y0) {
    Board<1> z;
    for (int y = 0; y < 64; ++y) {
        int sy = y + y0; if (sy < 0 || sy >= 128) continue;
        unsigned __int128 v = ((unsigned __int128)g.r[1][sy] << 64) | g.r[0][sy];
        z.r[0][y] = (u64)(x0 >= 0 ? v >> x0 : v << -x0);
    }
    return z;
}

// Does a hit b moved by (dx, dy)? Builds no board; cells moved off the board are ignored.
inline bool hits_at(const Board<2>& a, const Board<2>& b, int dx, int dy, int rows = 128) {  // rows: height of a
    if (dx <= -128 || dx >= 128) return false;
    for (int y = std::max(0, dy), e = std::min(rows, 128 + dy); y < e; ++y) {
        unsigned __int128 v = ((unsigned __int128)b.r[1][y - dy] << 64) | b.r[0][y - dy]; if (!v) continue;
        v = dx >= 0 ? v << dx : v >> -dx;
        if ((v & (((unsigned __int128)a.r[1][y] << 64) | a.r[0][y])) != 0) return true;
    }
    return false;
}

// ---- cells / D4 helpers ----
inline Cells norm(Cells c, int* mx = nullptr, int* my = nullptr) {
    if (c.empty()) return c;
    int a = 1 << 30, b = 1 << 30;
    for (auto [x, y] : c) { a = std::min(a, x); b = std::min(b, y); }
    for (auto& [x, y] : c) { x -= a; y -= b; }
    std::sort(c.begin(), c.end());
    if (mx) *mx = a; if (my) *my = b;
    return c;
}
inline Pt d4pt(int x, int y, int d) {  // d&4: mirror x first; then d&3 quarter turns (x,y)->(-y,x)
    if (d & 4) x = -x;
    for (int i = 0; i < (d & 3); ++i) { int t = -y; y = x; x = t; }
    return {x, y};
}
inline Cells d4(const Cells& c, int d) { Cells o; for (auto [x, y] : c) o.push_back(d4pt(x, y, d)); return o; }
inline int d4mul(int a, int b) {  // apply a, then b
    auto f = [&](int x, int y) { auto p = d4pt(x, y, a); return d4pt(p.first, p.second, b); };
    for (int c = 0; c < 8; ++c) if (d4pt(1, 0, c) == f(1, 0) && d4pt(0, 1, c) == f(0, 1)) return c;
    return -1;
}
inline std::vector<Cells> orients(const Cells& c) {
    std::set<Cells> s; for (int d = 0; d < 8; ++d) s.insert(norm(d4(c, d))); return {s.begin(), s.end()};
}
inline Cells from_rle(const std::string& s) {
    Cells c; int x = 0, y = 0, n = 0;
    std::istringstream in(s); std::string line;
    while (std::getline(in, line)) {
        if (!line.empty() && (line[0] == 'x' || line[0] == '#')) continue;
        for (char ch : line) {
            if (isdigit(ch)) n = n * 10 + ch - '0';
            else if (ch == 'b' || ch == 'o') { int k = n ? n : 1; n = 0; if (ch == 'o') for (int i = 0; i < k; ++i) c.push_back({x + i, y}); x += k; }
            else if (ch == '$') { y += n ? n : 1; n = 0; x = 0; }
            else if (ch == '!') return c;
        }
    }
    return c;
}
inline std::string to_rle(const Cells& raw) {
    Cells c = norm(raw); if (c.empty()) return "!";
    std::set<Pt> s; int W = 0, H = 0;
    for (auto [x, y] : c) { s.insert({y, x}); W = std::max(W, x + 1); H = std::max(H, y + 1); }
    std::string o; int cy = 0, cx = 0, run = 0;
    auto num = [&](int k, char ch) { if (k > 1) o += std::to_string(k); if (k > 0) o += ch; };
    for (auto [y, x] : s) {
        if (y != cy || x != cx) { num(run, 'o'); run = 0; }
        if (y != cy) { num(y - cy, '$'); cy = y; cx = 0; }
        if (x != cx) { num(x - cx, 'b'); cx = x; }
        ++run; ++cx;
    }
    num(run, 'o'); o += '!';
    return o;
}

// ---- gliders ----
// Glider state: phase 0..3 pattern, velocity (dx,dy) per 4 ticks.
struct GliderForm { int dx, dy, phase; };
inline Cells cells_step(const Cells& c) {
    std::map<Pt, int> n; std::set<Pt> s(c.begin(), c.end());
    for (auto [x, y] : c) for (int i = -1; i <= 1; ++i) for (int j = -1; j <= 1; ++j) if (i || j) ++n[{x + i, y + j}];
    Cells o; for (auto& [p, k] : n) if (k == 3 || (k == 2 && s.count(p))) o.push_back(p);
    return o;
}
// Base glider heading (+1,+1): bob$2bo$3o, bounding-box origin (0,0), phase 0.
inline const Cells& glider0() { static Cells g = {{1, 0}, {2, 1}, {0, 2}, {1, 2}, {2, 2}}; return g; }
struct GliderTab {
    std::map<Cells, std::tuple<int, int, int, int, int>> m;  // norm cells -> (vx,vy,phase, ox,oy)
    // (ox,oy): bbox-min of this form minus reference position, where the reference position of a
    // glider is the image under its heading's D4 element of phase-0 centre cell, moving (vx,vy)/4 ticks.
    GliderTab() {
        for (int d = 0; d < 4; ++d) {
            Cells g = glider0(); for (auto& [x, y] : g) { x -= 1; y -= 1; }
            for (int p = 0; p < 4; ++p) {
                Cells h = d4(g, d); int mx, my; Cells n = norm(h, &mx, &my);
                auto v = d4pt(1, 1, d);
                m.emplace(n, std::make_tuple(v.first, v.second, p, mx, my));
                g = cells_step(g);
            }
        }
    }
};
inline const GliderTab& gtab() { static GliderTab t; return t; }
struct Gl { int vx, vy, x, y, t; };  // phase-0 centre at (x,y) at (possibly extrapolated) tick t; t mod 4 normalised by caller
inline bool as_glider(const Cells& comp, int t, Gl& out) {
    if (comp.size() != 5) return false;
    int mx, my; Cells n = norm(comp, &mx, &my);
    auto it = gtab().m.find(n); if (it == gtab().m.end()) return false;
    auto [vx, vy, p, ox, oy] = it->second;
    out = {vx, vy, mx - ox, my - oy, t - p};
    return true;
}
// Canonical: lane (x*vy - y*vx style) and time at which the glider crosses x == 0.
inline std::tuple<int, int, int, int> gl_key(const Gl& g) {  // (vx,vy,lane,time at x==0)
    return {g.vx, g.vy, g.x * g.vy - g.y * g.vx, g.t - 4 * g.x * g.vx};
}

template <int W> std::vector<Board<W>> comps(Board<W> rem) {
    std::vector<Board<W>> out;
    while (!rem.empty()) {
        Board<W> c;
        for (int w = 0, done = 0; w < W && !done; ++w) for (int y = 0; y < Board<W>::N; ++y)
            if (rem.r[w][y]) { c.r[w][y] = rem.r[w][y] & -rem.r[w][y]; done = 1; break; }
        for (;;) { auto n = dil(c) & rem; if (n == c) break; c = n; }
        rem = rem.minus(c); out.push_back(c);
    }
    return out;
}
// Strip isolated gliders (Chebyshev gap >= 3 from everything else). If edge>0 only those near the edge.
template <int W> void strip(Board<W>& g, int t, std::vector<Gl>& out, int edge = 0) {
    for (auto& c : comps(g)) {
        if (c.pop() != 5 || (edge && !c.near_edge(edge))) continue;
        Gl q; if (!as_glider(c.cells(), t, q)) continue;
        if (dil(dil(c)).hits(g ^ c)) continue;
        g = g ^ c; out.push_back(q);
    }
}
inline double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
template <class F> void pfor(size_t n, F f, unsigned nt = 0) {
    if (!nt) nt = getenv("GG_THREADS") ? atoi(getenv("GG_THREADS")) : std::max(1u, std::thread::hardware_concurrency());
    std::atomic<size_t> i{0}; std::vector<std::thread> v;
    for (unsigned k = 0; k < nt; ++k) v.emplace_back([&] { for (size_t j; (j = i++) < n;) f(j); });
    for (auto& t : v) t.join();
}
