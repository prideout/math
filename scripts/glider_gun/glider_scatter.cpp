// Glider x oscillator (+ still-life catalysts) scattering scan.
//
// For every oscillator O (period q), heading, lane and arrival phase, one glider is sent in.
// Kept: runs after which O and every catalyst is back in step and only gliders remain, unless the
// glider merely passes through. DEPTH still lifes may be added, each at the tick when the
// disturbance (board xor undisturbed O) first comes within distance 2 of it.
// Each hit is then tested as a stream: the smallest multiple P of q (P >= 14) for which a
// period-P input stream gives a period-P output stream is its repeat time.
//
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/glider_scatter.cpp -o /tmp/gg/scat
//   /tmp/gg/scat POOL CATFILE DEPTH OUT QMIN QMAX SECONDS [PMAX]
//   POOL lines: period name rle
#include "gg.hpp"
using B = Board<2>;
struct Osc { int q; std::string name; Cells c; std::vector<B> ph; B ever; };
struct Cat { std::string name; Cells c; B b0; int w, h; };
static std::vector<Cat> cats; static std::vector<Osc> pool; static FILE* fo; static std::mutex mu;
static std::set<std::string> seen; static std::atomic<long> runs{0}, sims{0}, hits{0}; static double tend; static int PMAX = 60, DEPTH;
static const int TMAX = 150;
struct Job { int o, d, lane, tau; };
struct Node { B g, hist, C, Ch; int t; int lc, lx, ly; std::vector<Gl> gl; };

static B conv(const B& h, const Cat& c) {
    B z;
    for (auto [x, y] : c.c) for (int r = 0; r + y < 128; ++r) {
        u64 a = h.r[0][r + y], b = h.r[1][r + y];
        if (x) { a = (a >> x) | (b << (64 - x)); b >>= x; }
        z.r[0][r] |= a; z.r[1][r] |= b;
    }
    return z;
}
static std::string gstr(const std::vector<Gl>& v) {
    std::set<std::tuple<int,int,int,int>> k; for (auto g : v) { g.x -= 64; g.y -= 64; k.insert(gl_key(g)); }
    std::ostringstream o; for (auto [a, b, c, e] : k) o << ' ' << a << ',' << b << ',' << c << ',' << e; return o.str();
}
// Smallest repeat time of the stream, or 0.
static int repeat(const Osc& O, int ph0, const B& C, const Cells& gl0, int nout) {
    B inj = B::of(gl0);
    for (int P = O.q; P <= PMAX; P += O.q) {
        if (P < 14) continue;
        B g = O.ph[ph0] | C; std::vector<Gl> gl; bool bad = false; B ref; size_t n0 = 0;
        int warm = (TMAX / P + 2) * P;
        for (int t = 0; t <= warm + 3 * P; ++t) {
            if (t) { g = step(g); if (g.near_edge(3)) { strip(g, t, gl, 12); if (g.near_edge(3)) { bad = true; break; } } }
            if (t % P == 0) { if (dil(dil(inj)).hits(g)) { bad = true; break; } g |= inj; }
            if (t == warm) { ref = g; n0 = gl.size(); }
            if (t == warm + 3 * P && (!(g == ref) || (int)(gl.size() - n0) != 3 * nout)) bad = true;
        }
        if (!bad) return P;
    }
    return 0;
}
static void leaf(const Osc& O, const Job& J, const Node& n, const Cells& gl0, int ph0, const Gl& in) {
    B g = n.g; auto gl = n.gl; bool touched = n.t > 0; int last = 0, first = -1;
    B fr = B::of(gl0);  // the same glider in empty space
    for (int t = n.t + 1; t <= TMAX; ++t) {
        g = step(g);
        B env = O.ph[(ph0 + t) % O.q] | n.C;
        B df = g ^ env;
        if (df.near_edge(4)) { B e = g; strip(e, t, gl, 12); g = e; df = g ^ env; if (df.near_edge(4)) return; }
        if (!(g.covers(env))) { touched = true;  last = t; if (first < 0) first = t; continue; }
        if (!touched) { fr = step(fr); if (df == fr) { if (fr.near_edge(8)) return; continue; } touched = true; if (first < 0) first = last = t; }
        int p = df.pop(); if (p % 5 || p > 30) continue;
        if (p) { B a = df; auto g2 = gl; strip(a, t, g2); if (!a.empty()) continue;
            // gliders must be clear of the oscillator's whole envelope
            if (dil(dil(df)).hits(O.ever | n.Ch)) continue; gl = g2; }
        if (gl.empty()) return;
        if (!touched && gl.size() == 1 && gl_key(gl[0]) == gl_key(in)) return;
        int same = 0; for (auto& q : gl) same += (q.vx == in.vx && q.vy == in.vy && gl_key(q) == gl_key(in));
        if (gl.size() == 1 && same) return;
        std::set<std::tuple<int,int,int,int>> uq; for (auto& q : gl) uq.insert(gl_key(q));
        ++hits;
        int R = repeat(O, ph0, n.C, gl0, gl.size());
        if (!R) return;
        Gl i2 = in; i2.x -= 64; i2.y -= 64;
        int turn = 0; for (auto& q : gl) { int dt = q.vx * in.vx + q.vy * in.vy; turn |= dt == 0 ? 1 : dt > 0 ? 4 : 2; }
        std::ostringstream o; o << O.q << ' ' << O.name << " ph=" << ph0 << " n=" << gl.size() << " turn=" << turn << " R=" << R << " rec=" << last - first;
        std::ostringstream k; k << O.name << gstr(gl) << '/' << gstr({in});
        std::lock_guard<std::mutex> lk(mu);
        if (!seen.insert(k.str()).second) return;
        o << " | " << gstr({in}) << " |" << gstr(gl) << " |"; for (auto [x, y] : n.C.cells()) o << ' ' << x - 64 << ',' << y - 64;
        fprintf(fo, "%s\n", o.str().c_str()); fflush(fo); return;
    }
}
static bool recovers(const Osc& O, int ph0, B g, const B& c, const B& h, int t) {
    int th = -1, ok = 0, t0 = t;
    for (++t; t < t0 + 50; ++t) {
        g = step(g); if (g.near_edge(2)) return th >= 0 && ok >= 2;
        bool in = g.same_on(c, h);
        if (th < 0) { if (!in) th = t; else if (t > t0 + 16) return false; }
        else if (in) { if (++ok >= 4) return true; } else { ok = 0; if (t - th > 34) return false; }
    }
    return false;
}
static void go(const Osc& O, const Job& J, const Node& n, int depth, const Cells& gl0, int ph0, const Gl& in, int tfirst) {
    leaf(O, J, n, gl0, ph0, in);
    if (!depth || now() > tend) return;
    B g = n.g, hist = n.hist; auto gl = n.gl; int idle = 0; bool started = n.t > 0;
    for (int t = n.t; t < TMAX - 40; ++t) {
        B env = O.ph[(ph0 + t) % O.q] | n.C;
        if (t > n.t) {
            g = step(g); B df = g ^ env;
            if (df.near_edge(4)) { strip(g, t, gl, 12); df = g ^ env; if (df.near_edge(4)) return; }
        }
        B df = g ^ env; if (df.empty()) return;
        if (!started) { started = !g.covers(env) || (t > 0 && df.pop() != 5); tfirst = t; }
        else if (t > tfirst + 50) return;
        // once only gliders remain nothing new can happen that a one-glider catalyst run would not show
        if (started && df.pop() % 5 == 0 && g.covers(env)) { B a = df; std::vector<Gl> q; strip(a, t, q); if (a.empty() && ++idle > 6) return; } else idle = 0;
        B nh = hist | dil(dil(df));
        bool allow = started;
        if (allow) for (int ci = 0; ci < (int)cats.size(); ++ci) {
            const Cat& k = cats[ci]; B o = conv(nh, k).minus(conv(hist, k));
            for (int y = 5; y + k.h < 123; ++y) for (int w = 0; w < 2; ++w) for (u64 v = o.r[w][y]; v; v &= v - 1) {
                int x = w * 64 + __builtin_ctzll(v); if (x < 5 || x + k.w > 123) continue;
                if (t == n.t && n.t && std::tie(ci, y, x) <= std::tie(n.lc, n.ly, n.lx)) continue;
                B c = B::of(k.c, x, y), h = dil(c);
                if (h.hits(g) || dil(h).hits(O.ever) || h.hits(n.C)) continue;
                if (n.Ch.hits(h)) { B u = n.C | c; if (!(step(u) == u)) continue; }
                ++sims; Node m; m.g = g | c; if (!recovers(O, ph0, m.g, c, h, t)) continue;
                m.hist = hist; m.C = n.C | c; m.Ch = dil(m.C); m.t = t; m.lc = ci; m.lx = x; m.ly = y; m.gl = gl;
                go(O, J, m, depth - 1, gl0, ph0, in, tfirst);
            }
        }
        hist = started ? nh : (nh);
    }
}
int main(int ac, char** av) {
    DEPTH = atoi(av[3]); fo = fopen(av[4], "w"); int q0 = atoi(av[5]), q1 = atoi(av[6]); double T0 = now(); tend = T0 + atof(av[7]); if (ac > 8) PMAX = atoi(av[8]);
    { std::ifstream in(av[2]); std::string nm, rl; while (in >> nm >> rl) for (auto& o : orients(from_rle(rl))) { Cat k{nm, o, B::of(o), 0, 0}; for (auto [x, y] : o) { k.w = std::max(k.w, x + 1); k.h = std::max(k.h, y + 1); } cats.push_back(k); } }
    { std::ifstream in(av[1]); std::string nm, rl; int q; while (in >> q >> nm >> rl) { if (q < q0 || q > q1) continue; Osc O; O.q = q; O.name = nm; Cells c = from_rle(rl); int W = 0, H = 0; for (auto [x, y] : c) { W = std::max(W, x); H = std::max(H, y); }
        if (W > 74 || H > 74) continue; O.c = c; B g = B::of(c, 64 - W / 2, 64 - H / 2); for (int i = 0; i < q; ++i) { O.ph.push_back(g); O.ever |= g; g = step(g); } if (!(g == O.ph[0])) { fprintf(stderr, "bad %s\n", nm.c_str()); continue; } pool.push_back(O); } }
    std::vector<Job> jobs;
    for (int o = 0; o < (int)pool.size(); ++o) for (int d = 0; d < 4; ++d) for (int L = -126; L <= 126; ++L) for (int tau = 0; tau < pool[o].q; ++tau) jobs.push_back({o, d, L, tau});
    // spread the time budget evenly over the pool
    std::vector<size_t> ord(jobs.size()); for (size_t i = 0; i < ord.size(); ++i) ord[i] = i;
    u64 s = 12345; for (size_t i = ord.size(); i > 1; --i) { s = s * 6364136223846793005ULL + 1442695040888963407ULL; std::swap(ord[i - 1], ord[(s >> 20) % i]); }
    std::atomic<long> skipped{0}, lanes{0};
    pfor(jobs.size(), [&](size_t i) {
        if (now() > tend) { ++skipped; return; }
        const Job& J = jobs[ord[i]]; const Osc& O = pool[J.o];
        // heading d: velocity v = d4(1,1); lane offset along perpendicular axis x only
        auto v = d4pt(1, 1, J.d); Cells base = glider0(); for (auto& [x, y] : base) { x -= 1; y -= 1; } base = d4(base, J.d);
        int bx = 64 - 0, by = 64; // centre point on the lane closest to the middle
        int cx = bx + (J.lane + 200) / 2 - 100, cy = by - v.first * v.second * ((J.lane + 201) / 2 - 100);
        B halo = dil(dil(O.ever)); int s0 = 999;
        // does the lane meet the envelope at all? find the last free start
        for (int k = -75; k <= 75; ++k) { B gb = B::of(base, cx + k * v.first, cy + k * v.second); if (gb.pop() < 5) continue; B gs = gb | step(gb); if (dil(gs).hits(halo)) { s0 = k - 1; break; } }
        if (s0 == 999) return;
        int x = cx + s0 * v.first, y = cy + s0 * v.second; if (x < 6 || y < 6 || x > 121 || y > 121) return;
        ++lanes; Cells gl0 = base; for (auto& [a, b] : gl0) { a += x; b += y; }
        Gl in{v.first, v.second, x, y, 0};
        if (DEPTH) {  // the first strike must leave O healthy again within 15 ticks
            B g = O.ph[J.tau] | B::of(gl0), fr = B::of(gl0); int th = -1, ok = 0, t = 1; bool heal = false;
            for (; t <= TMAX; ++t) {
                g = step(g); fr = step(fr); const B& e = O.ph[(J.tau + t) % O.q];
                if (fr.near_edge(8)) return;
                if (th < 0) { if (!((g ^ e) == fr)) th = t; }
                else { if (g.covers(e)) { if (++ok >= 3) { heal = true; break; } } else ok = 0; if (t > th + 15 || g.near_edge(3)) break; }
            }
            if (!heal) return;
        }
        Node n; n.g = O.ph[J.tau] | B::of(gl0); n.t = 0; n.lc = -1; ++runs;
        go(O, J, n, DEPTH, gl0, J.tau, in, 0);
    });
    printf("pool %zu  runs %ld  catalyst sims %ld  clean hits %ld  streaming %zu  skipped jobs %ld/%zu  %.1fs\n", pool.size(), runs.load(), sims.load(), hits.load(), seen.size(), skipped.load(), jobs.size(), now() - T0);
}
