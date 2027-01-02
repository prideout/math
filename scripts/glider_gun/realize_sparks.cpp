// Replace the abstract spark of every spark_dfs hit by a real oscillator.
//
// For each hit, oscillator, orientation and phase, the oscillator is shifted so that its live
// cells cover the spark at the spark's tick. The glider must then produce exactly the gliders
// of a clean run with oscillator and still lifes restored. Streams of period P = multiples of q
// give the repeat time R (smallest working P >= 14) and the list of working P <= PMAX.
//
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/realize_sparks.cpp -o /tmp/gg/real
//   /tmp/gg/real HITS POOL OUT SECONDS [PMAX]
// Output: q name n turn R Ps | in | out gliders (vx,vy,lane,time) | catalyst+oscillator cells at t=0
#include "gg.hpp"
using B = Board<2>;
struct Osc { int q; std::string name; Cells c; }; struct Hit { Cells cat, sp; int ts; std::string nm; };
int main(int ac, char** av) {
    std::vector<Hit> hs; std::vector<Osc> pool; double T0 = now(), tend = T0 + atof(av[4]); int PMAX = ac > 5 ? atoi(av[5]) : 48;
    auto pts = [](std::string s) { for (auto& c : s) if (c == ',') c = ' '; std::istringstream i(s); Cells v; int x, y; while (i >> x >> y) v.push_back({x, y}); return v; };
    std::set<std::string> dup;
    { std::ifstream in(av[1]); std::string l; while (std::getline(in, l)) { std::vector<std::string> f; std::istringstream i(l); std::string w; while (std::getline(i, w, '|')) f.push_back(w);
        if (f.size() < 5 || !dup.insert(f[2] + f[3]).second) continue; Hit h; h.cat = pts(f[2]); std::istringstream j(f[3]); j >> h.ts; std::string r; std::getline(j, r); h.sp = pts(r); h.nm = f[4].substr(1); hs.push_back(h); } }
    { std::ifstream in(av[2]); std::string nm, rl; int q; while (in >> q >> nm >> rl) pool.push_back({q, nm, from_rle(rl)}); }
    FILE* fo = fopen(av[3], "w"); std::mutex mu; std::set<std::string> seen; std::atomic<long> sims{0}, ok1{0}, cut{0};
    std::vector<std::tuple<int,int,int>> jobs; for (int h = 0; h < (int)hs.size(); ++h) for (int o = 0; o < (int)pool.size(); ++o) for (int d = 0; d < 8; ++d) jobs.push_back({h, o, d});
    Cells gl0 = glider0(); for (auto& [x, y] : gl0) { x += 55; y += 55; }  // centre at (-8,-8) + 64
    B gb = B::of(gl0); Gl gin{1, 1, 56, 56, 0};
    // ALL mode: ignore the abstract spark and try every offset that touches the spark-free reaction
    const bool ALL = getenv("ALL"); std::vector<B> reach;
    if (ALL) { std::set<Cells> u; std::vector<Hit> k; for (auto& h : hs) if (u.insert(h.cat).second) { h.ts = 0; k.push_back(h); } hs = k; jobs.clear();
        for (auto& h : hs) { B c = B::of(h.cat, 64, 64), g = c | gb, e; for (int t = 1; t < 44; ++t) { g = step(g); if (t > 2) e |= g.minus(c); } reach.push_back(dil(dil(e))); }
        for (int h = 0; h < (int)hs.size(); ++h) for (int o = 0; o < (int)pool.size(); ++o) for (int d = 0; d < 8; ++d) jobs.push_back({h, o, d}); }
    pfor(jobs.size(), [&](size_t ji) {
        if (now() > tend) { ++cut; return; }
        auto [hi, oi, d] = jobs[ji]; const Hit& h = hs[hi]; const Osc& O = pool[oi]; int q = O.q;
        std::vector<Cells> ph; Cells c = d4(O.c, d); { B g = B::of(c, 0, 0); int mx, my; c = norm(c, &mx, &my); for (auto& [x, y] : c) { x += 30; y += 30; } g = B::of(c); for (int i = 0; i < q; ++i) { ph.push_back(g.cells()); g = step(g); } }
        B cat = B::of(h.cat, 64, 64), catf = dil(cat);
        B evs; bool have = false;
        for (int p = 0; p < q; ++p) {  // phase at the spark's tick
            std::set<Pt> s(ph[p].begin(), ph[p].end());
            std::vector<Pt> offs;
            if (!ALL) for (auto [ax, ay] : ph[p]) {
                int dx = h.sp[0].first + 64 - ax, dy = h.sp[0].second + 64 - ay; bool all = true;
                for (auto [x, y] : h.sp) all = all && s.count({x + 64 - dx, y + 64 - dy}); if (all) offs.push_back({dx, dy});
            } else for (int dy = -36; dy <= 96; ++dy) for (int dx = -36; dx <= 96; ++dx) offs.push_back({dx, dy});
            for (auto [dx, dy] : offs) {
                if (now() > tend) { ++cut; return; }
                if (ALL) { Board<2>& E0 = evs; if (!have) { B v; for (auto& z : ph) v |= B::of(z); evs = v; have = true; } B v = E0.shifted(dx, dy); if (!v.hits(reach[hi]) || v.hits(catf)) continue; }
                // a spark cell must be a rotor cell
                int p0 = ((p - h.ts) % q + q) % q; std::vector<B> e(q); B ever; bool in = true;
                for (int i = 0; i < q && in; ++i) { const Cells& z = ph[(p0 + i) % q]; for (auto [x, y] : z) if (x + dx < 6 || y + dy < 6 || x + dx > 121 || y + dy > 121) in = false; e[i] = B::of(z, dx, dy); ever |= e[i]; }
                if (!in || catf.hits(ever) || dil(gb).hits(e[0])) continue;
                B C0 = e[0] | cat; bool comp = true; for (int i = 0; i < q && comp; ++i) comp = step(e[i] | cat) == (e[(i + 1) % q] | cat); if (!comp) continue;
                ++sims; B g = C0 | gb; std::vector<Gl> gl; bool good = false; int last = 0, sick = 0;
                for (int t = 1; t <= 130; ++t) {
                    g = step(g); B env = e[t % q] | cat, df = g ^ env; if (df.near_edge(4)) { strip(g, t, gl, 12); df = g ^ env; if (df.near_edge(4)) break; }
                    if (!g.covers(env)) { last = t; if (t > 80) break; if (ALL && !g.covers(e[t % q])) { if (++sick > 24) break; } continue; } sick = 0;
                    int pp = df.pop(); if (t < (ALL ? 24 : h.ts + 2) || pp % 5 || pp > 25 || t < last + 2) continue;
                    if (pp) { B a = df; auto g2 = gl; strip(a, t, g2); if (!a.empty() || dil(dil(df)).hits(ever | cat)) continue; bool same = false; for (auto& z : g2) same |= gl_key(z) == gl_key(gin); if (same && g2.size() == 1) break; gl = g2; }
                    good = !gl.empty(); break;
                }
                if (!good) continue;
                std::set<std::tuple<int,int,int,int>> k; for (auto z : gl) { z.x -= 64; z.y -= 64; k.insert(gl_key(z)); }
                if (k.size() == 1 && std::get<0>(*k.begin()) == 1 && std::get<1>(*k.begin()) == 1) continue;
                ++ok1; std::string Ps; int R = 0, n = k.size();
                for (int P = q; P <= PMAX; P += q) { if (P < 14) continue;
                    B u = C0; std::vector<Gl> v; bool bad = false; B ref; size_t n0 = 0; int warm = (150 / P + 1) * P;
                    for (int t = 0; t <= warm + 2 * P; ++t) { if (t) { u = step(u); if (u.near_edge(3)) { strip(u, t, v, 12); if (u.near_edge(3)) { bad = true; break; } } }
                        if (t % P == 0) { if (dil(gb).hits(u)) { bad = true; break; } u |= gb; } if (t == warm) { ref = u; n0 = v.size(); } }
                    if (bad || !(u == ref) || (int)(v.size() - n0) != 2 * n) continue;
                    if (!R) R = P; Ps += (Ps.empty() ? "" : ",") + std::to_string(P); }
                if (!R) continue;
                std::ostringstream o; int turn = 0; for (auto [a, b, L, t] : k) turn |= a + b == 0 ? 1 : a == 1 ? 4 : 2;
                o << q << ' ' << O.name << " n=" << n << " turn=" << turn << " R=" << R << " Ps=" << Ps << " " << h.nm << " |"; for (auto [a, b, L, t] : k) o << ' ' << a << ',' << b << ',' << L << ',' << t;
                std::ostringstream key; key << q << hi << n << turn << R; for (auto [a, b, L, t] : k) key << a << b << L << ',' << t; 
                o << " |"; for (auto [x, y] : C0.cells()) o << ' ' << x - 64 << ',' << y - 64;
                std::lock_guard<std::mutex> lk(mu); if (!seen.insert(key.str() + O.name).second) continue; fprintf(fo, "%s\n", o.str().c_str()); fflush(fo);
            }
        }
    });
    printf("hits %zu x osc %zu: sims %ld single-shot clean %ld streaming distinct %zu cut %ld/%zu %.1fs\n", hs.size(), pool.size(), sims.load(), ok1.load(), seen.size(), cut.load(), jobs.size(), now() - T0);
}
