// Symmetric hassler hunt: a common active object and its images under a symmetry group, plus up to
// DEPTH orbits of still lifes, added in first-contact order. Anything that ends in a cycle is reported.
//
// Groups (x' = x-image about centre sx/2, sy/2; the board is 64x64): C2 (3 centres), one mirror
// (2 orthogonal, 1 diagonal), D2 (3 orthogonal, 2 diagonal), C4 (2). Seeds are taken in all 8
// orientations, at every offset up to RANGE from the centre at which the images do not touch.
// A still life must be whole again within 16 ticks of its first contact (oscillators with p <= 23
// leave it no more time), and a run ends when the active part dies or reaches the edge.
//
//   clang++ -O3 -std=c++20 -pthread -march=native scripts/glider_gun/sym_hassler_hunt.cpp -o /tmp/gg/hunt
//   /tmp/gg/hunt SEEDS CATFILE DEPTH OUT SECONDS MINPERIOD [RANGE]     env: GG_THREADS, START, TMAX, GROUP (name prefixes, e.g. C2,M)
// SEEDS and CATFILE have lines "name rle". Output lines: "PERIOD kind name rle", kind = osc | gun.
#include "gg.hpp"
#include <numeric>
using B = Board<1>;
struct Cat { std::string name; Cells c; int w, h; };
static std::vector<Cat> cats; static std::vector<std::pair<std::string, Cells>> seeds;
struct Grp { std::string name; std::vector<std::array<int, 6>> m; };  // (x,y) -> (a x + b y + c, d x + e y + f)
static std::vector<Grp> grps; static FILE* fo; static std::mutex mu; static double tend; static int DEPTH, MINP; static const int TMAX = getenv("TMAX") ? atoi(getenv("TMAX")) : 34;  // last tick at which a still life may first be touched
static std::atomic<long> starts{0}, sims{0}, leaves{0}, hits{0}; static std::map<int, long> hist_p; static std::unordered_set<u64> seen;
static B image(const B& b, const Grp& G) { B o; for (auto [x, y] : b.cells()) for (auto& m : G.m) o.set(m[0] * x + m[1] * y + m[2], m[3] * x + m[4] * y + m[5]); return o; }
static bool inside(const Cells& c, int ox, int oy, const Grp& G) { for (auto [x, y] : c) for (auto& m : G.m) { int X = x + ox, Y = y + oy, u = m[0] * X + m[1] * Y + m[2], v = m[3] * X + m[4] * Y + m[5]; if (u < 3 || v < 3 || u > 60 || v > 60) return false; } return true; }
static B conv(const B& h, const Cat& c) { B z; for (auto [x, y] : c.c) for (int r = 0; r + y < 64; ++r) z.r[0][r] |= h.r[0][r + y] >> x; return z; }
static bool tidy(B& g, int t, std::vector<Gl>& gl) { if (!g.near_edge(3)) return true; strip(g, t, gl, 10); return !g.near_edge(3); }
struct Node { B g, hist, C, Ch; int t, ci, lx, ly; std::string used; };
static u64 canon(const std::vector<B>& S) { u64 k = ~0ULL; int m = 1 << 30; for (auto& b : S) m = std::min(m, b.pop()); for (auto& b : S) if (b.pop() == m) { auto c = b.cells(); for (int d = 0; d < 8; ++d) k = std::min(k, B::of(norm(d4(c, d))).hash()); } return k; }
static void leaf(const Node& n, const std::string& nm) {
    ++leaves; B g = n.g; std::vector<Gl> gl; std::array<B, 48> ring; const int T1 = n.t + 72;
    for (int t = n.t + 1; t <= T1; ++t) {
        B p = g; g = step(g); if (g == p || g == n.C || !tidy(g, t, gl)) return;  // still, dead or out of bounds
        if (t > T1 - 48) ring[t % 48] = g;
    }
    auto back = [&](int k) -> const B& { return ring[(T1 - k) % 48]; };
    if (g == back(2) || g == back(6)) return;  // blinkers, toads and other ash with p | 6
    for (int p = 1; p < 47; ++p) if (g == back(p)) {
        if (p < MINP) return;
        std::vector<B> S{g}; for (int i = 1; i < p; ++i) S.push_back(step(S.back())); u64 k = canon(S);
        std::lock_guard<std::mutex> lk(mu); if (!seen.insert(k).second) return; ++hits; ++hist_p[p];
        fprintf(fo, "%d osc %s%s %s\n", p, nm.c_str(), n.used.c_str(), to_rle(g.cells()).c_str()); fflush(fo); return;
    }
    // a gun repeats only once its gliders are taken away
    auto cut = [](B b) { std::vector<Gl> q; strip(b, 0, q); return b; };
    B a = cut(g); if (a == g || a == n.C) return;
    for (int p = std::max(MINP, 14); p < 47; ++p) if (a == cut(back(p))) {
        if (cut(back(1)) == a || cut(back(2)) == a) return;
        B z = g; std::vector<Gl> q; int c0 = -1; bool ok = true;  // does it go on?
        for (int t = 1; t <= 6 * p && ok; ++t) { z = step(z); if (!tidy(z, t, q)) ok = false; if (ok && t % p == 0) { B w = z; auto v = q; strip(w, t, v); if (!(w == a)) ok = false; if (t == p) c0 = v.size(); if (t == 6 * p && (int)v.size() < c0 + 5) ok = false; } }
        if (!ok) return;
        u64 k = canon({a}); std::lock_guard<std::mutex> lk(mu); if (!seen.insert(k).second) return; ++hits; ++hist_p[-p];
        fprintf(fo, "%d gun %s%s %s\n", p, nm.c_str(), n.used.c_str(), to_rle(a.cells()).c_str()); fflush(fo); return;
    }
}
static bool recovers(B g, const B& c, const B& h, int t) {
    int th = -1, ok = 0; const int t0 = t;
    for (++t; t < t0 + 40; ++t) {
        g = step(g); bool in = g.same_on(c, h); if (!in && !g.hits(h)) return false;
        if (th < 0) { if (!in) th = t; else if (t > t0 + 16) return false; }
        else if (in) { if (++ok >= 3) return true; } else { ok = 0; if (t - th > 16) return false; }
    }
    return false;
}
static void go(const Node& n, int depth, const Grp& G, const std::string& nm) {
    leaf(n, nm); if (!depth || now() > tend) return;
    B g = n.g, hist = n.hist; std::vector<Gl> gl;
    for (int t = n.t; t <= TMAX; ++t) {
        if (t > n.t) { g = step(g); if (!tidy(g, t, gl)) return; }
        B df = g ^ n.C; if (df.empty()) return; B nh = hist | dil(dil(df)); if (nh == hist) continue;
        for (int ci = 0; ci < (int)cats.size(); ++ci) {
            const Cat& k = cats[ci]; B o = conv(nh, k).minus(conv(hist, k)); o.r[0][0] = 0;
            for (auto [x, y] : o.cells()) {
                if (!inside(k.c, x, y, G)) continue;
                if (t == n.t && n.ci >= 0 && std::tie(ci, y, x) <= std::tie(n.ci, n.ly, n.lx)) continue;
                B one = B::of(k.c, x, y), c = image(one, G);
                auto f = [&] { for (auto p : c.cells()) return p; return Pt{0, 0}; }(); if (!one.get(f.first, f.second)) continue;  // one member of each orbit
                B h = dil(c); if (h.hits(g) || h.hits(n.C)) continue; if (!(step(c | n.C) == (c | n.C))) continue;
                // no earlier contact through another image
                if (c.hits(hist)) continue;
                ++sims; if (!recovers(g | c, c, h, t)) continue;
                Node m; m.g = g | c; m.hist = hist; m.C = n.C | c; m.Ch = dil(m.C); m.t = t; m.ci = ci; m.lx = x; m.ly = y; m.used = n.used + "+" + k.name;
                go(m, depth - 1, G, nm);
            }
        }
        hist = nh;
    }
}
int main(int ac, char** av) {
    DEPTH = atoi(av[3]); fo = fopen(av[4], "w"); const double T0 = now(); tend = T0 + atof(av[5]); MINP = atoi(av[6]); const int R = ac > 7 ? atoi(av[7]) : 12;
    { std::ifstream in(av[2]); std::string a, r; while (in >> a >> r) for (auto& o : orients(from_rle(r))) { Cat k{a, o, 0, 0}; for (auto [x, y] : o) { k.w = std::max(k.w, x + 1); k.h = std::max(k.h, y + 1); } cats.push_back(k); } }
    { std::ifstream in(av[1]); std::string a, r; while (in >> a >> r) seeds.push_back({a, from_rle(r)}); }
    std::array<int, 6> I{1, 0, 0, 0, 1, 0};
    auto mir = [](int s) { return std::array<int, 6>{-1, 0, s, 0, 1, 0}; }; auto miy = [](int s) { return std::array<int, 6>{1, 0, 0, 0, -1, s}; }; auto rot = [](int a, int b) { return std::array<int, 6>{-1, 0, a, 0, -1, b}; };
    std::array<int, 6> dg{0, 1, 0, 1, 0, 0}; auto ad = [](int s) { return std::array<int, 6>{0, -1, s, -1, 0, s}; };
    for (auto [a, b] : {std::pair{63, 63}, {64, 63}, {64, 64}}) { auto z = "_" + std::to_string(a) + "." + std::to_string(b); grps.push_back({"C2" + z, {I, rot(a, b)}}); grps.push_back({"D2o" + z, {I, mir(a), miy(b), rot(a, b)}}); }
    for (int s : {63, 64}) { auto z = "_" + std::to_string(s); grps.push_back({"M" + z, {I, mir(s)}}); grps.push_back({"D2x" + z, {I, dg, ad(s), rot(s, s)}}); grps.push_back({"C4" + z, {I, {0, -1, s, 1, 0, 0}, rot(s, s), {0, 1, 0, -1, 0, s}}}); }
    grps.push_back({"Mx", {I, dg}});
    struct Job { int s, d, g, x, y; }; std::vector<Job> jobs; std::unordered_set<u64> uniq; std::vector<B> st; const std::string only = getenv("GROUP") ? getenv("GROUP") : "";
    for (int s = 0; s < (int)seeds.size(); ++s) for (int d = 0; d < 8; ++d) { Cells c = norm(d4(seeds[s].second, d)); for (int g = 0; g < (int)grps.size(); ++g) {
        const Grp& G = grps[g]; if (!only.empty()) { bool in = false; std::istringstream q(only); std::string w; while (std::getline(q, w, ',')) in |= G.name.rfind(w, 0) == 0; if (!in) continue; } const bool line = G.name[0] == 'M';
        for (int y = 32 - R - 4; y <= 32 + R; ++y) for (int x = 32 - R - 4; x <= 32 + R; ++x) {
            if (G.name[0] == 'M' && G.name[1] == '_' && y != 30) continue; if (G.name == "Mx" && x + y != 62 && x + y != 63) continue; (void)line;
            if (!inside(c, x, y, G)) continue; B a = B::of(c, x, y), all = image(a, G); if (all.pop() != (int)(c.size() * G.m.size())) continue;
            if (dil(a).hits(all ^ a)) continue;
            u64 k = ~0ULL; auto ac2 = all.cells(); for (int e = 0; e < 8; ++e) k = std::min(k, B::of(norm(d4(ac2, e))).hash()); k ^= G.m.size() * 77777ULL + (u64)G.name[0] * 131 + (u64)G.name[1];
            if (uniq.insert(k).second) { jobs.push_back({s, d, g, x, y}); st.push_back(all); } } } }
    const size_t N = jobs.size(); size_t K = (size_t)(N * 0.618) | 1; while (std::gcd(K, N) != 1) K += 2; const size_t S0 = getenv("START") ? atoll(getenv("START")) : 0; std::atomic<size_t> done{0};
    pfor(N - std::min(S0, N), [&](size_t i) { if (now() > tend) return; size_t j = (size_t)(((unsigned __int128)(i + S0) * K) % N); const Job& J = jobs[j]; const Grp& G = grps[J.g];
        Node n; n.g = st[j]; n.t = 0; n.ci = -1; n.lx = n.ly = 0; ++starts; go(n, DEPTH, G, G.name + ":" + seeds[J.s].first + ":"); if (now() <= tend) ++done; });
    printf("starts %zu/%zu sims %ld leaves %ld distinct cycles %ld %.1fs\nperiods:", done.load() + S0, N, sims.load(), leaves.load(), hits.load(), now() - T0);
    for (auto [p, c] : hist_p) printf(" %s%d:%ld", p < 0 ? "GUN" : "", std::abs(p), c); puts("");
}
