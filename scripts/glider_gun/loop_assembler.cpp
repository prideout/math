// Closed-loop assembler for conduit_dfs output.
//
// Walks every chain of conduits in true geometry (each prefix is simulated, so a chain that
// collides with its own catalysts is cut at once). When a chain returns to its starting signal
// with an isometry M of finite order n (M^n = id, n in {1,2,4}), all n images of its catalysts are
// placed, k signals are injected P ticks apart (n*T = k*P, PMIN <= P <= PMAX), and the board is
// checked for period-P recurrence after stripping escaping gliders.
//
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/loop_assembler.cpp -o /tmp/gg/loop
//   /tmp/gg/loop OUT PMIN PMAX TMAX MAXLEGS FILES...
#include "gg.hpp"
using B = Board<2>;
struct Con { int s, d, t, lin, ox, oy, gl, rec; Cells cat; };
static std::map<std::string, std::string> SR = {
    {"B", "ob2o$3o$bo!"}, {"H", "o$3o$obo$2bo!"}, {"R", "b2o$2o$bo!"}, {"P", "3o$obo$obo!"},
    {"C", "2b2o$3o$bo!"}, {"W", "2o$obo$2bo$2b2o!"}, {"I", "2o$b2o$2b2o!"}, {"T", "3o$bo!"},
    {"Q", "2o$2bo$3bo$3bo$3bo$2bo$2o!"}, {"E", "3o$bo$b3o!"}, {"Y", "o$2o$b2o$bo!"}};
struct Iso { int d = 0, x = 0, y = 0; };  // p -> d(p) + (x,y)
static Pt ap(const Iso& m, Pt p) { auto q = d4pt(p.first, p.second, m.d); return {q.first + m.x, q.second + m.y}; }
static Iso mul(const Iso& a, const Iso& b) { auto q = ap(a, {b.x, b.y}); return {d4mul(b.d, a.d), q.first, q.second}; }
static Cells ap(const Iso& m, const Cells& c) { Cells o; for (auto p : c) o.push_back(ap(m, p)); return o; }

static std::vector<Con> con; static std::vector<std::vector<int>> by; static std::vector<Cells> sig; static std::vector<std::string> sn;
static int PMIN, PMAX, TMAX, LEGS; static FILE* fo; static std::mutex mu; static std::set<std::string> seen;
static std::atomic<long> chains{0}, closed{0}, sims{0}, osc{0}, guns{0}, cut{0};

// place catalyst cells; each added catalyst set must be inert and either identical to or separate from the old one
static bool add(B& u, const Cells& c, int cx, int cy) {
    for (auto [x, y] : c) if (x + cx < 8 || y + cy < 8 || x + cx > 119 || y + cy > 119) return false;
    B n = u | B::of(c, cx, cy);
    if (!(step(n) == n)) return false;
    u = n; return true;
}
static void tryloop(const Cells& s0, const B& cats, int nT, const std::string& name) {
    for (int P = PMIN; P <= PMAX; ++P) {
        if (nT % P) continue; int k = nT / P; ++sims;
        B g = cats, s = B::of(s0, 64, 64); std::vector<Gl> gl; bool bad = false; B ref; int ng = 0;
        for (int t = 0; t <= nT + 6 * P; ++t) {
            if (t) { g = step(g); if (g.near_edge(3)) { strip(g, t, gl, 16); if (g.near_edge(3)) { bad = true; break; } } }
            if (t % P == 0 && t / P < k) { if (dil(s).hits(g)) { bad = true; break; } g |= s; }
            if (t == nT + P) { ref = g; ng = gl.size(); strip(ref, t, gl); }
            if (t == nT + 4 * P) { B h = g; std::vector<Gl> q; strip(h, t, q); if (!(h == ref)) { bad = true; break; } }
        }
        if (bad || ref == cats || ref.empty()) continue;
        // exact minimal period
        B h = g; std::vector<Gl> q; strip(h, 0, q); B h0 = h; int mp = 0;
        for (int t = 1; t <= P && !mp; ++t) { g = step(g); if (g.near_edge(3)) strip(g, t, gl, 16); B z = g; std::vector<Gl> q2; strip(z, t, q2); if (z == h0) mp = t; }
        bool gun = (int)gl.size() > ng + 2; (gun ? guns : osc)++;
        std::string r = to_rle(h0.cells());
        std::lock_guard<std::mutex> lk(mu);
        if (seen.insert(r).second) { fprintf(fo, "%s p=%d k=%d %s %s\n", gun ? "GUN" : "OSC", mp, k, name.c_str(), r.c_str()); fflush(fo); }
    }
}
static void walk(int s0, int s, const Iso& m, const B& cats, int T, int legs, const std::string& name) {
    for (int ci : by[s]) {
        const Con& c = con[ci]; int T2 = T + c.t; if (T2 > TMAX) continue;
        if (c.d < s0) continue;  // canonical start = smallest signal id in the cycle
        B u = cats; if (!add(u, ap(m, c.cat), 64, 64)) { ++cut; continue; }
        Iso m2 = mul(m, Iso{c.lin, c.ox, c.oy});
        // simulate the prefix in true geometry
        B g = u, want = B::of(ap(m2, sig[c.d]), 64, 64); B st = B::of(sig[s0], 64, 64);
        if (dil(dil(st)).hits(u)) { ++cut; continue; }
        g |= st; std::vector<Gl> gl; bool live = true, ok = false;
        for (int t = 1; t <= T2 + 4 && live && !ok; ++t) {  // the output may only be separated at phase 1..4
            g = step(g); if (t > T2) want = step(want);
            if (g.near_edge(3)) { strip(g, t, gl, 16); if (g.near_edge(3)) live = false; }
            if (live && t >= T2 && g.covers(u)) { B a = g.minus(u); if (a.covers(want)) { a = a.minus(want); auto g2 = gl; strip(a, t, g2); ok = a.empty(); } }
        }
        if (!ok) { ++cut; continue; }
        ++chains;
        std::string nm = name + sn[s] + std::to_string(c.t) + (c.gl ? "g" : "") + ">";
        if (c.d == s0) {
            Iso q = m2; int n = 1; while (n <= 4 && !(q.d == 0 && q.x == 0 && q.y == 0)) { q = mul(q, m2); ++n; }
            if (n <= 4) {
                ++closed; B v; bool fit = true; Iso j;
                Cells uc = u.cells(); for (auto& [x, y] : uc) { x -= 64; y -= 64; }
                for (int i = 0; i < n && fit; ++i) { fit = add(v, ap(j, uc), 64, 64); j = mul(j, m2); }
                if (fit) tryloop(sig[s0], v, n * T2, nm + "x" + std::to_string(n));
            }
        }
        if (legs > 1) walk(s0, c.d, m2, u, T2, legs - 1, nm);
    }
}
int main(int ac, char** av) {
    fo = fopen(av[1], "w"); PMIN = atoi(av[2]); PMAX = atoi(av[3]); TMAX = atoi(av[4]); LEGS = atoi(av[5]);
    std::map<std::string, int> id; for (auto& [k, v] : SR) { id[k] = sig.size(); sn.push_back(k); sig.push_back(from_rle(v)); }
    std::set<std::string> dup;
    for (int i = 6; i < ac; ++i) {
        std::ifstream in(av[i]); std::string l;
        while (std::getline(in, l)) {
            if (l[0] != 'S') continue;
            char a[8], b[8]; Con c; int ash;
            if (sscanf(l.c_str(), "S %7[A-Z]->%7[A-Z] t=%d d=%d off=%d,%d gl=%d ash=%d rec=%d", a, b, &c.t, &c.lin, &c.ox, &c.oy, &c.gl, &ash, &c.rec) != 9 || ash) continue;
            if (!id.count(a) || !id.count(b) || c.t < 1) continue;
            size_t p = l.find('|'), q = l.find('|', p + 1), e = l.find('|', q + 1);
            std::string cs = l.substr(q + 1, e - q - 1);
            if (!dup.insert(l.substr(0, l.find(" rec")) + cs).second) continue;
            for (auto& ch : cs) if (ch == ',') ch = ' ';
            std::istringstream is(cs); int x, y; while (is >> x >> y) c.cat.push_back({x, y});
            c.s = id[a]; c.d = id[b]; con.push_back(c);
        }
    }
    by.resize(sig.size()); for (int i = 0; i < (int)con.size(); ++i) by[con[i].s].push_back(i);
    printf("conduits %zu (glider-emitting %ld)\n", con.size(), (long)std::count_if(con.begin(), con.end(), [](auto& c) { return c.gl > 0; }));
    double t0 = now();
    std::vector<std::pair<int, int>> jobs; for (int s = 0; s < (int)sig.size(); ++s) for (int c : by[s]) jobs.push_back({s, c});
    // parallelise over first legs by temporarily restricting: run walk on a one-conduit root
    pfor(jobs.size(), [&](size_t i) {
        auto [s, ci] = jobs[i]; const Con& c = con[ci]; if (c.d < s) return;
        // replicate one iteration of walk(): root leg fixed to ci
        static thread_local std::vector<int> only; only = {ci};
        B u; if (!add(u, c.cat, 64, 64)) return;
        Iso m2{c.lin, c.ox, c.oy}; ++chains;
        std::string nm = sn[s] + std::to_string(c.t) + (c.gl ? "g" : "") + ">";
        if (c.d == s) {
            Iso q = m2; int n = 1; while (n <= 4 && !(q.d == 0 && q.x == 0 && q.y == 0)) { q = mul(q, m2); ++n; }
            if (n <= 4) { ++closed; B v; bool fit = true; Iso j; for (int k = 0; k < n && fit; ++k) { fit = add(v, ap(j, c.cat), 64, 64); j = mul(j, m2); } if (fit) tryloop(sig[s], v, n * c.t, nm + "x" + std::to_string(n)); }
        }
        if (LEGS > 1) walk(s, c.d, m2, u, c.t, LEGS - 1, nm);
    });
    printf("chains %ld  cut %ld  closed %ld  sims %ld  osc %ld  guns %ld  %.1fs\n", chains.load(), cut.load(), closed.load(), sims.load(), osc.load(), guns.load(), now() - t0);
}
