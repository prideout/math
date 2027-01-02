// Glider + still lifes + one abstract spark -> gliders.
//
// Like conduit_dfs with a glider as the seed, but once per run a dying spark (dot, domino,
// duoplet, or 3-row) may appear next to the active region at one tick, as a stand-in for a
// period-d sparker. One catalyst may be left unhealed until the spark arrives. Outputs are
// runs that end in gliders only, other than the incoming one: n = 1 is a reflector, n >= 2 a
// splitter. The time `busy` from first contact to last catalyst repair bounds the repeat time.
//
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/spark_dfs.cpp -o /tmp/gg/spark
//   /tmp/gg/spark CATFILE CATS_BEFORE CATS_TOTAL SPAN OUT SECONDS
#include "gg.hpp"
using B = Board<1>;
struct Cat { std::string name; Cells c; B b0; int w, h; };
static std::vector<Cat> cats; static std::vector<std::pair<std::string, Cells>> sparks;
static int PRE, TOT, SPAN; static FILE* fo; static std::mutex mu; static double tend;
static std::map<std::string, int> best; static std::atomic<long> nodes{0}, sims{0}, spk{0}, outs{0}, skip{0};
struct Node { B g, hist, C, Ch; int t = 0, lc = -1, lx = 0, ly = 0, n = 0, first = 0; bool sp = false, pend = false; std::string nm, ss; std::vector<Gl> gl; };
static const int TEND = 100;

static B conv(const B& h, const Cells& c) { B z; for (auto [x, y] : c) for (int r = 0; r + y < 64; ++r) z.r[0][r] |= h.r[0][r + y] >> x; return z; }
static bool tidy(B& g, int t, std::vector<Gl>& gl) { if (!g.near_edge(3)) return true; strip(g, t, gl, 8); return !g.near_edge(3); }
static void leaf(const Node& n) {
    B g = n.g; auto gl = n.gl; int rec = n.t;
    for (int t = n.t + 1; t <= TEND; ++t) {
        g = step(g); if (!tidy(g, t, gl)) return;
        if (!g.same_on(n.C, n.Ch)) { rec = t; if (t > n.first + SPAN + 4) return; continue; }
        if (t < rec + 2) continue;
        B a = g.minus(n.C); int p = a.pop(); if (p % 5 || p > 30) continue;
        auto g2 = gl; if (p) { strip(a, t, g2); if (!a.empty()) continue; }
        // survivors must really be gliders that get away
        B chk = g; auto g3 = gl; for (int u = 1; u <= 40; ++u) { chk = step(chk); if (!tidy(chk, t + u, g3)) return; }
        { B z = chk.minus(n.C); if (!chk.covers(n.C)) return; strip(z, t + 40, g3); chk = z | n.C; }
        if (!(chk == n.C) || g3.empty()) return;
        std::set<std::tuple<int,int,int,int>> k; for (auto q : g3) { q.x -= 32; q.y -= 32; k.insert(gl_key(q)); }
        if (k.size() == 1) { auto [vx, vy, L, tm] = *k.begin(); if (vx == 1 && vy == 1 && L == 0) return; }
        std::ostringstream o; for (auto [x, y, L, tm] : k) o << ' ' << x << ',' << y << ',' << L << ',' << tm;
        std::ostringstream cs; for (auto [x, y] : n.C.cells()) cs << ' ' << x - 32 << ',' << y - 32;
        int turn = 0; for (auto [x, y, L, tm] : k) turn |= (x + y == 0) ? 1 : x == 1 ? 4 : 2;
        ++outs; std::string key = o.str() + n.nm; int busy = rec - n.first;
        std::lock_guard<std::mutex> lk(mu); auto it = best.find(key); if (it != best.end() && it->second <= busy) return; best[key] = busy;
        fprintf(fo, "n=%zu turn=%d busy=%d |%s |%s |%s | %s\n", k.size(), turn, busy, o.str().c_str(), cs.str().c_str(), n.ss.c_str(), n.nm.c_str()); fflush(fo);
        return;
    }
}
// c is hit within 16 ticks; returns 0 never hit / dead end, 1 heals, 2 hit but does not heal
static int recovers(B g, const B& c, const B& h, int t, int lim) {
    int th = -1, ok = 0, t0 = t;
    for (++t; t < t0 + 16 + lim; ++t) {
        g = step(g); if (g.near_edge(2)) return th < 0 ? 0 : ok >= 2 ? 1 : 2;
        bool in = g.same_on(c, h);
        if (th < 0) { if (!in) th = t; else if (t > t0 + 16) return 0; }
        else if (in) { if (++ok >= 4) return 1; } else { ok = 0; if (t - th > lim) return 2; }
    }
    return 2;
}
static void go(const Node& n);
static void child(const Node& m) { ++nodes; if (!m.pend) leaf(m); go(m); }
static void go(const Node& n) {
    if (now() > tend) { ++skip; return; }
    bool canCat = n.n < TOT && (n.sp || n.n < PRE), canSp = !n.sp && n.n > 0; if (!canCat && !canSp) return;
    B g = n.g, hist = n.hist; auto gl = n.gl; bool root = n.n == 0;
    for (int t = n.t; t <= (root ? 7 : n.first + SPAN); ++t) {
        if (t > n.t) { g = step(g); if (!tidy(g, t, gl)) return; }
        B act = g.minus(n.C), nh = hist | dil(dil(act)); if (act.empty()) return;
        if (canSp && !(root)) {
            B near = dil(act), no = g | n.Ch | dil(n.Ch); B base = step(g);
            for (auto& [sn, sc] : sparks) {
                B o = conv(near, sc).minus(conv(no, sc));
                for (int y = 3; y < 58; ++y) for (u64 v = o.r[0][y]; v; v &= v - 1) {
                    int x = __builtin_ctzll(v); if (x < 3 || x > 58) continue;
                    B s = B::of(sc, x, y); ++spk; Node m; m.g = g | s; if (step(m.g) == base) continue;
                    // everything placed so far must now heal
                    B q = m.g; int ok = 0; bool fine = false; for (int u = 1; u <= SPAN; ++u) { q = step(q); if (q.near_edge(2)) break; if (q.same_on(n.C, n.Ch)) { if (++ok >= 4) { fine = true; break; } } else ok = 0; }
                    if (!fine) continue;
                    m.hist = hist; m.C = n.C; m.Ch = n.Ch; m.t = t; m.n = n.n; m.first = n.first; m.sp = true; m.nm = n.nm; m.gl = gl;
                    std::ostringstream ss; ss << ' ' << t; for (auto [a, b] : sc) ss << ' ' << a + x - 32 << ',' << b + y - 32; m.ss = ss.str();
                    child(m);
                }
            }
        }
        if (canCat && !(root && t < 4)) for (int ci = 0; ci < (int)cats.size(); ++ci) {
            const Cat& k = cats[ci]; B o = conv(nh, k.c).minus(conv(hist, k.c));
            for (int y = 4; y + k.h < 60; ++y) for (u64 v = o.r[0][y]; v; v &= v - 1) {
                int x = __builtin_ctzll(v); if (x < 4) continue; if (x + k.w > 60) break;
                if (t == n.t && n.lc >= 0 && std::tie(ci, y, x) <= std::tie(n.lc, n.ly, n.lx)) continue;
                B c = k.b0.shifted(x, y), h = dil(c); if (h.hits(g) || h.hits(n.C)) continue;
                if (n.Ch.hits(h)) { B u = n.C | c; if (!(step(u) == u)) continue; }
                ++sims; Node m; m.g = g | c; int r = recovers(m.g, c, h, t, SPAN); if (!r || (r == 2 && (n.sp || n.pend))) continue;
                m.pend = n.pend || r == 2; m.hist = hist; m.C = n.C | c; m.Ch = dil(m.C); m.t = t; m.lc = ci; m.lx = x; m.ly = y; m.n = n.n + 1; m.first = root ? t : n.first; m.sp = n.sp; m.ss = n.ss; m.nm = n.nm + (root ? "" : "+") + k.name; m.gl = gl;
                child(m);
            }
        }
        hist = nh;
    }
}
int main(int ac, char** av) {
    std::ifstream in(av[1]); std::string nm, rl;
    while (in >> nm >> rl) for (auto& o : orients(from_rle(rl))) { Cat k{nm, o, B::of(o), 0, 0}; for (auto [x, y] : o) { k.w = std::max(k.w, x + 1); k.h = std::max(k.h, y + 1); } cats.push_back(k); }
    PRE = atoi(av[2]); TOT = atoi(av[3]); SPAN = atoi(av[4]); fo = fopen(av[5], "w"); double T0 = now(); tend = T0 + atof(av[6]);
    for (auto& [n, r] : std::vector<std::pair<std::string, std::string>>{{"dot", "o!"}, {"domino", "2o!"}, {"duo", "o$bo!"}}) if (!getenv("SPARKS") || strstr(getenv("SPARKS"), n.c_str())) for (auto& o : orients(from_rle(r))) sparks.push_back({n, o});
    Cells sc = glider0(); for (auto& [x, y] : sc) { x -= 9; y -= 9; }
    // enumerate first catalysts serially, then run each subtree in parallel
    std::vector<Node> roots; B g = B::of(sc, 32, 32), hist;
    for (int t = 0; t <= 7; ++t) {
        if (t) g = step(g); B nh = hist | dil(dil(g));
        if (t >= 4) for (int ci = 0; ci < (int)cats.size(); ++ci) { const Cat& k = cats[ci]; B o = conv(nh, k.c).minus(conv(hist, k.c));
            for (int y = 4; y + k.h < 60; ++y) for (u64 v = o.r[0][y]; v; v &= v - 1) { int x = __builtin_ctzll(v); if (x < 4 || x + k.w > 60) continue;
                B c = k.b0.shifted(x, y), h = dil(c); if (h.hits(g)) continue; Node m; m.g = g | c; int r = recovers(m.g, c, h, t, SPAN); if (!r) continue;
                m.pend = r == 2; m.hist = hist; m.C = c; m.Ch = h; m.t = t; m.lc = ci; m.lx = x; m.ly = y; m.n = 1; m.first = t; m.nm = k.name; roots.push_back(m); } }
        hist = nh;
    }
    u64 s = 99; for (size_t i = roots.size(); i > 1; --i) { s = s * 6364136223846793005ULL + 1442695040888963407ULL; std::swap(roots[i - 1], roots[(s >> 20) % i]); }
    if (getenv("CHUNK")) { int a, b; sscanf(getenv("CHUNK"), "%d/%d", &a, &b); std::vector<Node> z; for (size_t i = a; i < roots.size(); i += b) z.push_back(roots[i]); roots = z; }
    pfor(roots.size(), [&](size_t i) { child(roots[i]); });
    printf("oriented cats %zu roots %zu | nodes %ld cat sims %ld spark trials %ld outputs %ld distinct %zu cut subtrees %ld %.1fs\n", cats.size(), roots.size(), nodes.load(), sims.load(), spk.load(), outs.load(), best.size(), skip.load(), now() - T0);
}
