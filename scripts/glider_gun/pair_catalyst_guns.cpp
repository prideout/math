// Spark-collision guns: oscillator A x oscillator B, plus up to DEPTH still lifes that act on
// the debris of their meeting sparks.
//
// P = lcm(pA, pB). For every orientation, offset and phase lag at which the two would disturb each
// other, the run starts at the head of the longest undisturbed stretch. Pairs in which both
// oscillators are healthy again within HEAL ticks are kept; catalysts are then added in
// first-contact order around the debris. Every leaf runs several periods: gun = stripped board
// repeats with period P and the number of stripped gliders grows.
//
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/pair_catalyst_guns.cpp -o /tmp/gg/pair
//   /tmp/gg/pair POOL CATFILE DEPTH OUT SECONDS P[,P..] [NAMEFILTER_A] [NAMEFILTER_B] [SEED]
#include "gg.hpp"
#include <numeric>
using B = Board<2>;
struct Osc { int q; std::string name; Cells c; };
struct Ori { int q, w, h; std::vector<B> ph, ph4, dph; B ever, dev, drot, sta, dsta; };  // drawn at (0,0); d* and sta at (4,4)
struct Cat { std::string name; Cells c; B b0; int w, h; };
static std::vector<Cat> cats; static std::vector<Osc> pool; static FILE* fo; static std::mutex mu; static double tend;
static std::atomic<long> tried{0}, touch{0}, healed{0}, sims{0}, leaves{0}, guns{0}, skipped{0}; static std::set<std::string> seen; static int DEPTH;
static const bool x0full = getenv("FULL"), nodup = getenv("NODEDUP"); static std::atomic<long> dups{0}; static std::unordered_set<u64> states;
struct Env { int P; std::vector<B> e; B ever; std::string name; };
struct Node { B g, hist, C, Ch; int t, lc, lx, ly; std::vector<Gl> gl; std::string used; };

static B conv(const B& h, const Cat& c) {
    B z;
    for (auto [x, y] : c.c) for (int r = 0; r + y < 128; ++r) {
        u64 a = h.r[0][r + y], b = h.r[1][r + y];
        if (x) { a = (a >> x) | (b << (64 - x)); b >>= x; }
        z.r[0][r] |= a; z.r[1][r] |= b;
    }
    return z;
}
static bool tidy(B& g, int t, std::vector<Gl>& gl) { if (!g.near_edge(3)) return true; strip(g, t, gl, 14); return !g.near_edge(3); }
static const int LEAFBRK = getenv("LEAFBRK") ? atoi(getenv("LEAFBRK")) : 40, GOBRK = getenv("GOBRK") ? atoi(getenv("GOBRK")) : 20;  // longest time a pair may stay broken
static void leaf(const Env& E, const Node& n, int th) {
    ++leaves; const int P = E.P; B g = n.g; auto gl = n.gl; int n1 = 0, brk = 0; B ref;
    int T1 = ((120 + P - 1) / P) * P + n.t;
    for (int t = n.t + 1; t <= T1 + 4 * P; ++t) {
        g = step(g); if (!tidy(g, t, gl)) return;
        if (t > th + 1) {
            const B& e = E.e[t % P];
            if (g.covers(e)) { brk = 0; if (gl.empty() && g == (e | n.C)) return; }  // back on the cycle with no glider out: an oscillator
            else if (++brk > LEAFBRK) return;
        }
        if (t < T1) continue;
        const int dt = t - T1; if (dt % P && !(dt < P && P % dt == 0)) continue;
        B a = g; std::vector<Gl> q; strip(a, t, q); int tot = gl.size() + q.size();  // gliders ever emitted, including in flight
        if (!dt) { if (!tot) return; ref = a; n1 = tot; continue; }
        if (dt < P) { if (a == ref) return; continue; }  // smaller period
        if (!(a == ref) || tot < n1 + dt / P) return;
    }
    std::vector<Gl> q; strip(g, 0, q); std::string r = to_rle(g.cells());
    std::lock_guard<std::mutex> lk(mu); ++guns;
    if (!seen.insert(E.name + n.used).second) return;
    fprintf(fo, "%d %s cats=%s %s\n", P, E.name.c_str(), n.used.empty() ? "-" : n.used.c_str(), r.c_str()); fflush(fo);
}
// Does the still life c (halo h) come back after its first contact? A failure on a 64x64 window centred
// on it is final: what the window leaves out is 28+ cells away. A success is confirmed on the full board.
template <class BB> static bool recovers_on(BB g, const BB& c, const BB& h, int t) {
    int th = -1, ok = 0, t0 = t;
    for (++t; t < t0 + 50; ++t) {
        g = step(g); if constexpr (sizeof(BB) == sizeof(B)) if (g.near_edge(2)) return th >= 0 && ok >= 2;
        bool in = g.same_on(c, h);
        if (th < 0) { if (!in) th = t; else if (t > t0 + 16) return false; }
        else if (in) { if (++ok >= 4) return true; } else { ok = 0; if (t - th > 30) return false; }
    }
    return false;
}
static bool recovers(const B& g, const B& c, const B& h, int t, int x, int y) {
    if (x0full) return recovers_on(g, c, h, t);
    const int x0 = x - 30, y0 = y - 30; if (!recovers_on<Board<1>>(crop(g, x0, y0), crop(c, x0, y0), crop(h, x0, y0), t)) return false;
    return recovers_on(g, c, h, t);
}
static void go(const Env& E, const Node& n, int depth, int th) {
    leaf(E, n, th); if (!depth || now() > tend) return;
    B g = n.g, hist = n.hist; auto gl = n.gl; int brk = 0;
    for (int t = n.t; t <= th + 40; ++t) {
        if (t > n.t) { g = step(g); if (!tidy(g, t, gl)) return; }
        if (t < th) continue;
        if (g.covers(E.e[t % E.P])) brk = 0; else if (++brk > GOBRK) return;
        B env = E.e[t % E.P] | n.C, df = g ^ env; if (df.empty()) { if (t > th + 2) return; continue; }
        B nh = hist | dil(dil(df));
        for (int ci = 0; ci < (int)cats.size(); ++ci) {
            const Cat& k = cats[ci]; B o = conv(nh, k).minus(conv(hist, k));
            for (int y = 5; y + k.h < 123; ++y) for (int w = 0; w < 2; ++w) for (u64 v = o.r[w][y]; v; v &= v - 1) {
                int x = w * 64 + __builtin_ctzll(v); if (x < 5 || x + k.w > 123) continue;
                if (t == n.t && n.lc >= 0 && std::tie(ci, y, x) <= std::tie(n.lc, n.ly, n.lx)) continue;
                B c = B::of(k.c, x, y), h = dil(c);
                if (h.hits(g) || dil(h).hits(E.ever) || h.hits(n.C)) continue;
                if (n.Ch.hits(h)) { B u = n.C | c; if (!(step(u) == u)) continue; }
                ++sims; Node m; m.g = g | c; if (!recovers(m.g, c, h, t, x, y)) continue;
                m.hist = hist; m.C = n.C | c; m.Ch = dil(m.C); m.t = t; m.lc = ci; m.lx = x; m.ly = y; m.gl = gl;
                m.used = n.used + (n.used.empty() ? "" : "+") + k.name;
                go(E, m, depth - 1, th);
            }
        }
        hist = nh;
    }
}
int main(int ac, char** av) {
    DEPTH = atoi(av[3]); fo = fopen(av[4], "w"); double T0 = now(); tend = T0 + atof(av[5]);
    std::set<int> Ps; { std::string s = av[6]; for (auto& c : s) if (c == ',') c = ' '; std::istringstream i(s); int p; while (i >> p) Ps.insert(p); }
    std::string fa = ac > 7 ? av[7] : "", fb = ac > 8 ? av[8] : ""; u64 rs = ac > 9 ? atoll(av[9]) : 1;
    { std::ifstream in(av[2]); std::string nm, rl; while (in >> nm >> rl) for (auto& o : orients(from_rle(rl))) { Cat k{nm, o, B::of(o), 0, 0}; for (auto [x, y] : o) { k.w = std::max(k.w, x + 1); k.h = std::max(k.h, y + 1); } cats.push_back(k); } }
    { std::ifstream in(av[1]); std::string nm, rl; int q; while (in >> q >> nm >> rl) pool.push_back({q, nm, from_rle(rl)}); }
    auto prep = [&](const Osc& O, int d) { Ori r; r.q = O.q; Cells c = norm(d4(O.c, d)); B g = B::of(c, 20, 20); B ev; std::vector<B> ph; for (int i = 0; i < O.q; ++i) { ph.push_back(g); ev |= g; g = step(g); }
        Cells e = ev.cells(); int mx, my; Cells en = norm(e, &mx, &my); r.w = r.h = 0; for (auto [x, y] : en) { r.w = std::max(r.w, x + 1); r.h = std::max(r.h, y + 1); }
        for (auto& b : ph) { r.ph.push_back(b.shifted(-mx, -my)); r.ph4.push_back(b.shifted(4 - mx, 4 - my)); r.dph.push_back(dil(r.ph4.back())); } r.ever = ev.shifted(-mx, -my);
        B st = ev; for (auto& b : ph) st = st & b; B e4 = ev.shifted(4 - mx, 4 - my), s4 = st.shifted(4 - mx, 4 - my); r.dev = dil(e4); r.drot = dil(e4.minus(s4)); r.sta = s4; r.dsta = dil(s4); return r; };
    struct Pair { int a, b, d, lag; }; std::vector<Pair> jobs; std::map<std::pair<int,int>, Ori> cache;
    for (int P : Ps) for (int a = 0; a < (int)pool.size(); ++a) for (int b = a; b < (int)pool.size(); ++b) {
        int qa = pool[a].q, qb = pool[b].q; if (std::lcm(qa, qb) != P) continue;
        auto hit = [&](const std::string& x, const std::string& y) { return (fa.empty() || x.find(fa) != std::string::npos) && (fb.empty() || y.find(fb) != std::string::npos); };
        if (!hit(pool[a].name, pool[b].name) && !hit(pool[b].name, pool[a].name)) continue;
        if (getenv("HIQ") && std::max(qa, qb) < atoi(getenv("HIQ"))) continue;
        if (!cache.count({a, 0})) cache[{a, 0}] = prep(pool[a], 0);
        for (int d = 0; d < 8; ++d) { if (!cache.count({b, d})) cache[{b, d}] = prep(pool[b], d); for (int l = 0; l < std::gcd(qa, qb); ++l) jobs.push_back({a, b, d, l}); }
    }
    // placements are addressed by index and visited in a pseudo-random order without storing them
    struct J2 { int j, dx, dy; }; std::vector<u64> pre{0}; std::vector<int> jw;
    for (auto& J : jobs) { const Ori &A = cache[{J.a, 0}], &Bo = cache[{J.b, J.d}]; bool big = std::max(A.w, Bo.w) > 70 || std::max(A.h, Bo.h) > 70;
        int w = A.w + Bo.w + 5, h = A.h + Bo.h + 5; jw.push_back(w); pre.push_back(pre.back() + (big ? 0 : (u64)w * h)); }
    const u64 N = pre.back(); u64 K = (u64)(N * 0.6180339887) | 1; while (std::gcd(K, N) != 1) K += 2;
    auto at = [&](u64 i) { u64 v = (u64)(((unsigned __int128)i * K + rs * 1000003ULL) % N); int j = std::upper_bound(pre.begin(), pre.end(), v) - pre.begin() - 1; u64 r = v - pre[j];
        const Ori& Bo = cache.at({jobs[j].b, jobs[j].d}); return J2{j, (int)(r % jw[j]) - Bo.w - 2, (int)(r / jw[j]) - Bo.h - 2}; };
    std::map<std::string, int> hs; 
    if (!N) { puts("no pairs"); return 0; }
    std::atomic<long> visited{0};
    auto one = [&](size_t i) {
        const J2 cur = at(i); const Pair& J = jobs[cur.j]; const Ori &A = cache.at({J.a, 0}), &Bo = cache.at({J.b, J.d}); int P = std::lcm(A.q, Bo.q);
        int x0 = std::min(0, cur.dx), y0 = std::min(0, cur.dy), x1 = std::max(A.w, cur.dx + Bo.w), y1 = std::max(A.h, cur.dy + Bo.h);
        int ox = 64 - (x0 + x1) / 2, oy = 64 - (y0 + y1) / 2; if (x1 - x0 > 100 || y1 - y0 > 100) return;
        const int dx = cur.dx, dy = cur.dy; if (!hits_at(A.dev, Bo.dev, dx, dy)) return;
        if (!hits_at(A.drot, Bo.dev, dx, dy) && !hits_at(A.dev, Bo.drot, dx, dy)) return;  // some rotor must be involved
        if (hits_at(A.dsta, Bo.sta, dx, dy)) return;                                       // stators may not touch
        ++tried; char fr[64], hit[64]; bool any = false;
        for (int t = 0; t < P; ++t) any |= hit[t] = hits_at(A.dph[t % A.q], Bo.dph[(t + J.lag) % Bo.q], dx, dy, A.h + 8);
        if (!any) return;  // the two never share a neighbour
        auto mk = [&](int t, B& p, B& q) { p = A.ph[t % A.q].shifted(ox, oy); q = Bo.ph[(t + J.lag) % Bo.q].shifted(ox + dx, oy + dy); };
        int nf = 0; for (int t = 0; t < P; ++t) fr[t] = hit[t] && hits_at(A.dph[t % A.q], Bo.ph4[(t + J.lag) % Bo.q], dx, dy, A.h + 8) && hits_at(A.ph4[t % A.q], Bo.ph4[(t + J.lag) % Bo.q], dx, dy, A.h + 8) ? 2 : 0;
        for (int t = 0; t < P; ++t) if (fr[t] != 2) {
            if (fr[(t + 1) % P] == 2) { fr[t] = 0; continue; } if (!hit[t]) { fr[t] = 1; continue; }
            B p, q, p1, q1; mk(t, p, q); mk((t + 1) % P, p1, q1); fr[t] = step(p | q) == (p1 | q1);
        }
        for (int t = 0; t < P; ++t) { if (fr[t] == 2) fr[t] = 0; nf += fr[t]; }
        if (nf == P || nf < 6) return;
        int bs = 0, bl = 0; for (int t = 0; t < P; ++t) if (!fr[(t + P - 1) % P] && fr[t]) { int l = 0; while (fr[(t + l) % P]) ++l; if (l > bl) { bl = l; bs = t; } }
        if (bl < 5) return; ++touch;
        {   // does the pair heal at all, and with debris left over? (builds no phases)
            B p, q; mk(bs, p, q); B g = p | q; int ok = 0; bool go_on = false;
            for (int t = 1; t <= bl + 21; ++t) { g = step(g); if (t < bl + 1) continue; mk((bs + t) % P, p, q); if (g.covers(p | q)) { if (++ok >= 3) { go_on = !(g == (p | q)); break; } } else ok = 0; if (g.near_edge(3)) break; }
            if (!go_on) return;
        }
        B ea = A.ever.shifted(ox, oy), eb = Bo.ever.shifted(ox + dx, oy + dy); Env E; E.P = P; E.ever = ea | eb;
        for (int t = 0; t < P; ++t) { B p, q; mk((t + bs) % P, p, q); E.e.push_back(p | q); }
        int th = bl + 1; B g = E.e[0]; int ok = 0; bool heal = false; bool deb = false;
        for (int t = 1; t <= th + 20; ++t) { g = step(g); if (t < th) continue; const B& v = E.e[t % P]; if (g.covers(v)) { if (++ok >= 3) { heal = true; deb = !(g == v); break; } } else ok = 0; if (g.near_edge(3)) break; }
        if (!heal || !deb) return;
        if (!nodup) {  // mirror images and rotations of a pair already seen
            const Cells c0 = E.e[0].cells(); u64 k = ~0ULL; for (int d = 0; d < 8; ++d) k = std::min(k, B::of(norm(d4(c0, d))).hash());
            std::lock_guard<std::mutex> lk(mu); if (!states.insert(k).second) { ++dups; return; }
        }
        ++healed;
        std::ostringstream nm; nm << pool[J.a].name << "(0)x" << pool[J.b].name << "(d" << J.d << ",lag" << J.lag << ",dx" << cur.dx << ",dy" << cur.dy << ")"; E.name = nm.str();
        Node n; n.g = E.e[0]; n.t = 0; n.lc = -1; go(E, n, DEPTH, th);
        std::lock_guard<std::mutex> lk(mu); ++hs[pool[J.a].name + " x " + pool[J.b].name];
    };
    const u64 BL = 2048; std::atomic<bool> stop{false};
    const u64 B0 = getenv("START") ? atoll(getenv("START")) / BL : 0;  // resume where an earlier run stopped
    if (B0 * BL >= N) { puts("START past the end"); return 0; }
    const u64 B1 = getenv("END") ? std::min<u64>(N / BL + 1, atoll(getenv("END")) / BL) : N / BL + 1;
    pfor(B1 - B0, [&](size_t b) { b += B0; if (stop) return; if (now() > tend) { stop = true; return; } u64 e = std::min<u64>(N, (b + 1) * BL); for (u64 i = b * BL; i < e; ++i) one(i); visited += e - b * BL; });
    skipped = N - B0 * BL - visited;
    printf("P=%s placements %ld touching %ld healed-with-debris %ld catalyst sims %ld leaves %ld guns %ld distinct %zu duplicates %ld skipped %ld/%zu %.1fs\n", av[6], tried.load(), touch.load(), healed.load(), sims.load(), leaves.load(), guns.load(), seen.size(), dups.load(), skipped.load(), (size_t)N, now() - T0);
    std::vector<std::pair<int, std::string>> v; for (auto& [k, c] : hs) v.push_back({c, k}); std::sort(v.rbegin(), v.rend()); for (size_t i = 0; i < v.size() && i < 6; ++i) printf("   %6d %s\n", v[i].first, v[i].second.c_str());
}
