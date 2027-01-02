// Removed-catalyst ("open") hassler guns.
//
// Each isolated active still life of a period-P hassler is removed in turn. The freed reaction
// must be put back on its cycle, once per period, by a second object and/or still lifes:
//   MODE solo : open hassler alone                     + up to DEPTH still lifes
//   MODE oi   : open hassler x intact oscillator q | P + up to DEPTH still lifes
//   MODE oo   : open hassler x open hassler            + up to DEPTH still lifes
// Runs start at the head of the longest stretch that needs no missing catalyst. A leaf must be back
// on the cycle within one period and then repeat exactly; GUN if gliders escape, else OSC.
//
// With DEPTH > 0 and a partner, the bare pair is always tested, but still lifes are only added when the
// debris touches the partner within a period and the partner's own cells are whole again by then.
//
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/open_pair_guns.cpp -o /tmp/gg/open
//   /tmp/gg/open MODE POOL CATFILE DEPTH OUT SECONDS P [FILTER_A] [FILTER_B]   env: START, GG_THREADS
#include "gg.hpp"
#include <numeric>
using B = Board<2>;
struct Osc { int q; std::string name; Cells c; };
struct Var { int o, cut; };                       // oscillator, removed component (-1: intact)
struct Ori { int q, w, h; std::vector<B> ph; std::vector<char> fr; std::vector<int> pc; B ever, reach, sta, dsta; };  // at (0,0)
struct Cat { std::string name; Cells c; B b0; int w, h; Board<1> c1, h1; };
static std::vector<Cat> cats; static std::vector<Osc> pool; static std::vector<Var> vars; static FILE* fo; static std::mutex mu; static double tend;
static std::atomic<long> quick{0}, tried{0}, live{0}, sims{0}, leaves{0}, guns{0}, oscs{0}; static std::set<std::string> seen, closedv; static int DEPTH;
struct Site { int ci, x, y, t; };  // a still life that survives its contact with the open hassler alone
struct Env { int P, th; std::vector<B> e; B ever, evb, sta; std::vector<B> eb; std::string name; const std::vector<Site>*solo = nullptr, *solob = nullptr; int tt = -1, ux = 0, uy = 0, vx = 0, vy = 0, bs = 0; };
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
// Classify a complete configuration. Returns false as soon as the cycle is missed.
static void leaf(const Env& E, const Node& n) {
    ++leaves; const int P = E.P; B g = n.g; auto gl = n.gl; int t = n.t, ok = 0; bool back = false;
    for (++t; t <= E.th + P + 4; ++t) {  // must meet the cycle again within one period of the break
        g = step(g); if (!tidy(g, t, gl)) return;
        if (t > E.th + 1 && g.covers(E.e[t % P] | n.C)) { if (++ok >= 2) { back = true; break; } } else ok = 0;
    }
    if (!back) return;
    int T1 = ((120 + P - 1) / P) * P + n.t, n1 = 0; B ref; std::vector<char> hit(1, 0); bool used = n.C.empty();
    for (++t; t <= T1 + 4 * P; ++t) {
        g = step(g); if (!tidy(g, t, gl)) return;
        if (t < T1) continue;
        if (!used && !g.same_on(n.C, n.Ch)) used = true;
        B a = g; std::vector<Gl> q; strip(a, t, q); int tot = gl.size() + q.size();
        if (t == T1) { ref = a; n1 = tot; continue; }
        if (t < T1 + P && a == ref) return;
        if ((t - T1) % P == 0 && !(a == ref)) return;
        if (t == T1 + 4 * P) {
            bool gun = tot >= n1 + 4; (gun ? guns : oscs)++; if (!gun && !used) return;
            std::lock_guard<std::mutex> lk(mu); closedv.insert(E.name); if (!seen.insert(E.name + n.used).second) return;
            fprintf(gun ? fo : stdout, "%s%d %s cats=%s %s\n", gun ? "" : "#OSC ", P, E.name.c_str(), n.used.empty() ? "-" : n.used.c_str(), to_rle((gun ? g : a).cells()).c_str()); if (gun) fflush(fo);
        }
    }
}
static const bool VOIDOK = getenv("VOIDOK");  // keep a still life whose whole neighbourhood has died (default: it has failed)
template <class BB> static bool recovers_on(BB g, const BB& c, const BB& h, int t, int lim) {  // lim: last tick for the first hit
    int th = -1, ok = 0;
    for (++t; t < lim + 44; ++t) {
        g = step(g); if constexpr (sizeof(BB) == sizeof(B)) if (g.near_edge(2)) return th >= 0 && ok >= 2;
        bool in = g.same_on(c, h); if (!in && !VOIDOK && !g.hits(h)) return false;
        if (th < 0) { if (!in) th = t; else if (t > lim) return false; }
        else if (in) { if (++ok >= 4) return true; } else { ok = 0; if (t - th > 30) return false; }
    }
    return false;
}
// first on a 64x64 window centred on c (what it leaves out is 28+ cells away), then on the full board
static bool recovers(const B& g, const B& c, const B& h, int t, int lim, int x, int y) {
    const int x0 = x - 30, y0 = y - 30;
    return recovers_on<Board<1>>(crop(g, x0, y0), crop(c, x0, y0), crop(h, x0, y0), t, lim) && recovers_on(g, c, h, t, lim);
}
static std::atomic<long> late{0}, hurt{0};  // guns of the bare pair whose partner is first touched late / is not whole in time
static void go(const Env& E, const Node& n, int depth, bool done = false) {
    if (!done) leaf(E, n); if (!depth || now() > tend) return;
    B g = n.g, hist = n.hist; auto gl = n.gl;
    for (int t = n.t; t <= E.th + std::min(40, E.P); ++t) {
        if (t > n.t) { g = step(g); if (!tidy(g, t, gl)) return; }
        // every moving cell counts from the start: the vacated site is approached before the break
        B env = E.e[t % E.P] | n.C, df = g.minus(E.sta | n.C); if (t > E.th + 2 && g == env) return;
        B nh = hist | dil(dil(df));
        for (int ci = 0; ci < (int)cats.size(); ++ci) {
            const Cat& k = cats[ci]; B o = conv(nh, k).minus(conv(hist, k));
            for (int y = 5; y + k.h < 123; ++y) for (int w = 0; w < 2; ++w) for (u64 v = o.r[w][y]; v; v &= v - 1) {
                int x = w * 64 + __builtin_ctzll(v); if (x < 5 || x + k.w > 123) continue;
                if (t == n.t && n.lc >= 0 && std::tie(ci, y, x) <= std::tie(n.lc, n.ly, n.lx)) continue;
                B c = B::of(k.c, x, y), h = dil(c);
                if ((t ? h : c).hits(g) || c.hits(E.ever) || h.hits(n.C)) continue;  // t = 0 is mid-cycle: adjacency is fine there
                { B u = n.C | c | E.evb; if (h.hits(n.Ch) || h.hits(dil(E.evb))) { B z = n.C | c; if (!(step(z) == z)) continue; } }
                ++sims; Node m; m.g = g | c; if (!recovers(m.g, c, h, t, std::max(E.th + 6, t + 16), x, y)) continue;
                m.hist = hist; m.C = n.C | c; m.Ch = dil(m.C); m.t = t; m.lc = ci; m.lx = x; m.ly = y; m.gl = gl;
                m.used = n.used + (n.used.empty() ? "" : "+") + k.name;
                go(E, m, depth - 1);
            }
        }
        hist = nh;
    }
}
// Open hassler x intact partner, one still life. Until tick E.tt the partner is untouched, so a still life
// that is hit earlier, out of reach of the partner's own moving cells, fares as it does next to the open hassler alone: E.solo lists the survivors.
static const int PBRK = getenv("PBRK") ? atoi(getenv("PBRK")) : 20;  // longest time the partner may stay broken
static std::atomic<long> early{0}, sT{0}, sB{0}, sL{0};
static void go1(const Env& E, std::vector<Site>* rec) {
    const int lim = rec ? 0 : std::max(0, E.tt - 4), end = E.th + std::min(40, E.P);
    auto put = [&](int ci, int x, int y, const B& g, int t, const std::vector<Gl>& gl) { Node m; B c = B::of(cats[ci].c, x, y); m.g = g | c; m.C = c; m.Ch = dil(c); m.t = t; m.gl = gl; m.used = cats[ci].name; leaf(E, m); };
    const B de = dil(E.evb);
    auto fits = [&](const B& c, const B& h) { return !c.hits(E.ever) && !(h.hits(de) && !(step(c | E.sta).same_on(c, c))); };
    auto test = [&](int ci, int x, int y, const B& c, const B& h, const B& g, int t) { ++sims; ++(rec ? sT : t < lim ? sB : sL); (void)ci; return recovers(g | c, c, h, t, std::max(E.th + 6, t + 16), x, y); };
    B g = E.e[0], hist; std::vector<Gl> gl; int brk = 0;
    if (rec) {  // one object alone: every site it ever touches, with the tick of the first contact
        for (int t = 0; t <= end; ++t) {
            if (t) { g = step(g); if (!tidy(g, t, gl)) return; }
            B nh = hist | dil(dil(g.minus(E.sta))); if (nh == hist) continue;
            for (int ci = 0; ci < (int)cats.size(); ++ci) { const Cat& k = cats[ci]; for (auto [x, y] : conv(nh, k).minus(conv(hist, k)).cells()) {
                if (x < 5 || y < 5 || x + k.w > 123 || y + k.h > 123) continue;
                B c = B::of(k.c, x, y), h = dil(c); if ((t ? h : c).hits(g) || !fits(c, h)) continue;
                if (test(ci, x, y, c, h, g, t)) rec->push_back({ci, x - E.ux, y - E.uy, t}); } }
            hist = nh;
        }
        return;
    }
    // sites first touched before tick lim: by the open hassler only, by the partner only, or by both
    B ha, hb; { B ps = E.evb; for (auto& b : E.eb) ps = ps & b; B z = g; for (int t = 0; t < lim; ++t) { if (t) z = step(z); const B& q = E.eb[(t + E.bs) % E.P]; ha |= z.minus(q | E.sta); hb |= q.minus(ps); } ha = dil(dil(ha)); hb = dil(dil(hb)); }
    for (int who = 0; who < 2; ++who) for (auto& q : *(who ? E.solob : E.solo)) if (q.t < lim) {
        const int x = q.x + (who ? E.vx : E.ux), y = q.y + (who ? E.vy : E.uy); const Cat& k = cats[q.ci]; if (x < 5 || y < 5 || x + k.w > 123 || y + k.h > 123) continue;
        B c = B::of(k.c, x, y); if (c.hits(who ? ha : hb) || !fits(c, dil(c))) continue; ++early; put(q.ci, x, y, E.e[0], 0, {});
    }
    std::vector<B> ch(cats.size()); bool fresh = true; const B both = ha & hb;
    if (lim) { B u = ha | hb; for (int ci = 0; ci < (int)cats.size(); ++ci) { const Cat& k = cats[ci]; B m = conv(ha, k) & conv(hb, k); ch[ci] = conv(u, k); fresh = false;
        for (auto [x, y] : m.cells()) { if (x < 5 || y < 5 || x + k.w > 123 || y + k.h > 123) continue; B c = B::of(k.c, x, y), h = dil(c); if (c.hits(g) || !fits(c, h)) continue; if (test(ci, x, y, c, h, g, 0)) put(ci, x, y, g, 0, {}); } } hist = u; }
    (void)both; (void)fresh;
    for (int t = 0; t <= end; ++t) {
        if (t) { g = step(g); if (!tidy(g, t, gl)) return; }
        if (t < lim) continue;
        if (t > E.tt) { if (g.covers(E.eb[(t + E.bs) % E.P])) brk = 0; else if (++brk > PBRK) return; }
        B nh = hist | dil(dil(g.minus(E.sta))); if (nh == hist) continue;
        for (int ci = 0; ci < (int)cats.size(); ++ci) {
            const Cat& k = cats[ci]; B cn = conv(nh, k), o = cn.minus(ch[ci]); ch[ci] = cn;
            for (int y = 5; y + k.h < 123; ++y) for (int w = 0; w < 2; ++w) for (u64 v = o.r[w][y]; v; v &= v - 1) {
                const int x = w * 64 + __builtin_ctzll(v); if (x < 5 || x + k.w > 123) continue;
                const int x0 = x - 30, y0 = y - 30; Board<1> w1 = crop(g, x0, y0);  // the same tests as elsewhere, on the window
                if ((t ? k.h1 : k.c1).hits(w1) || k.c1.hits(crop(E.ever, x0, y0))) continue;
                if (k.h1.hits(crop(de, x0, y0)) && !(step(k.c1 | crop(E.sta, x0, y0)).same_on(k.c1, k.c1))) continue;
                ++sims; ++sL; const int lm = std::max(E.th + 6, t + 16);
                if (!recovers_on<Board<1>>(w1 | k.c1, k.c1, k.h1, t, lm)) continue;
                B c = B::of(k.c, x, y); if (recovers_on(g | c, c, dil(c), t, lm)) put(ci, x, y, g, t, gl);
            }
        }
        hist = nh;
    }
}
int main(int ac, char** av) {
    const std::string mode = av[1]; DEPTH = atoi(av[4]); fo = fopen(av[5], "w"); double T0 = now(); tend = T0 + atof(av[6]); const int P = atoi(av[7]);
    std::string fa = ac > 8 ? av[8] : "", fb = ac > 9 ? av[9] : "";
    { std::ifstream in(av[3]); std::string nm, rl; while (in >> nm >> rl) for (auto& o : orients(from_rle(rl))) { Cat k{nm, o, B::of(o), 0, 0}; for (auto [x, y] : o) { k.w = std::max(k.w, x + 1); k.h = std::max(k.h, y + 1); } k.c1 = Board<1>::of(o, 30, 30); k.h1 = dil(k.c1); cats.push_back(k); } }
    { std::ifstream in(av[2]); std::string nm, rl; int q; while (in >> q >> nm >> rl) if (P % q == 0) pool.push_back({q, nm, from_rle(rl)}); }
    // isolated still lifes of an oscillator that take part in its cycle
    auto parts = [&](const Cells& c, int q) {
        B g = B::of(c, 20, 20); std::vector<B> ph; for (int i = 0; i < q; ++i) { ph.push_back(g); g = step(g); }
        std::vector<Cells> out; std::set<Cells> dup;
        for (auto& f : ph) for (auto& k : comps(f)) { if (!(step(k) == k) || k.pop() > 30) continue; B h = dil(k); bool act = false, iso = false; int quiet = 0;
            for (auto& z : ph) { if (z.same_on(k, h)) ++quiet; else act = true; } iso = quiet >= q / 4; if (act && iso && dup.insert(k.cells()).second) out.push_back(k.cells()); }
        return out; };
    std::vector<std::vector<Cells>> pc(pool.size());
    for (int o = 0; o < (int)pool.size(); ++o) { vars.push_back({o, -1}); if (pool[o].q == P) { pc[o] = parts(pool[o].c, P); for (int k = 0; k < (int)pc[o].size(); ++k) vars.push_back({o, k}); } }
    {   std::set<Cells> u; std::vector<Var> keep;
        for (auto& V : vars) {
            const Osc& O = pool[V.o]; B g = B::of(O.c, 20, 20), cut; if (V.cut >= 0) cut = B::of(pc[V.o][V.cut]); Cells best;
            for (int i = 0; i < O.q; ++i) { bool w = g.covers(cut); Cells c = g.minus(cut).cells(); g = step(g); if (!w) continue; if (!best.empty() && c.size() > best.size()) continue; for (int d = 0; d < 8; ++d) { Cells n = norm(d4(c, d)); if (best.empty() || n.size() < best.size() || (n.size() == best.size() && n < best)) best = n; } }
            best.push_back({V.cut >= 0, -7}); if (u.insert(best).second) keep.push_back(V);
        }
        fprintf(stderr, "variants %zu -> %zu distinct\n", vars.size(), keep.size()); vars = keep; }
    auto prep = [&](const Var& V, int d) {
        const Osc& O = pool[V.o]; Ori r; r.q = O.q; B g = B::of(O.c, 20, 20), cut; if (V.cut >= 0) cut = B::of(pc[V.o][V.cut]);
        std::vector<B> ph; for (int i = 0; i < O.q; ++i) { ph.push_back(g); g = step(g); }
        std::vector<char> whole(O.q, 1); for (int i = 0; i < O.q; ++i) if (V.cut >= 0) { whole[i] = ph[i].covers(cut); ph[i] = ph[i].minus(cut); }
        // debris reach of the open hassler during one period after the break
        std::vector<char> fr(O.q); for (int i = 0; i < O.q; ++i) fr[i] = whole[i] && step(ph[i]) == ph[(i + 1) % O.q];  // the removed part must be whole at the start tick
        B ev, rc; for (auto& b : ph) ev |= b; rc = ev;
        if (V.cut >= 0) { int bl = 0, bs = 0; for (int t = 0; t < O.q; ++t) if (fr[t] && !fr[(t + O.q - 1) % O.q]) { int l = 0; while (fr[(t + l) % O.q] && l < O.q) ++l; if (l > bl) bl = l, bs = t; }
            B z = ph[bs]; for (int t = 1; t < bl + O.q; ++t) { z = step(z); if (z.near_edge(1)) break; rc |= z; } }
        auto tr = [&](const B& b) { Cells c = d4(b.cells(), d); return c; };
        Cells rcells = tr(rc); int mx, my; norm(rcells, &mx, &my);
        auto mk = [&](const B& b) { return B::of(tr(b), 4 - mx, 4 - my); };
        r.w = r.h = 0; for (auto [x, y] : rcells) { r.w = std::max(r.w, x - mx + 1); r.h = std::max(r.h, y - my + 1); }
        for (auto& b : ph) { r.ph.push_back(mk(b)); r.pc.push_back(b.pop()); } r.fr = fr; r.ever = mk(ev); r.reach = dil(mk(rc)); B st = r.ever; for (auto& b : r.ph) st = st & b; r.sta = st; r.dsta = dil(st); return r; };
    struct Job { int a, b, d, lag; }; std::vector<Job> jobs; std::map<std::pair<int, int>, Ori> cache; std::vector<u64> pre{0}; std::vector<int> jw;
    auto need = [&](int v, int d) -> const Ori& { auto it = cache.find({v, d}); if (it == cache.end()) it = cache.emplace(std::make_pair(v, d), prep(vars[v], d)).first; return it->second; };
    auto nm = [&](int v) { return pool[vars[v].o].name + (vars[v].cut >= 0 ? "-c" + std::to_string(vars[v].cut) : ""); };
    int nopen = 0;
    for (int a = 0; a < (int)vars.size(); ++a) { if (vars[a].cut < 0) continue; if (!fa.empty() && nm(a).find(fa) == std::string::npos) continue; ++nopen;
        const Ori& A = need(a, 0); if (A.w > 80 || A.h > 80) continue;
        if (mode == "solo") { jobs.push_back({a, -1, 0, 0}); jw.push_back(1); pre.push_back(pre.back() + 1); continue; }
        for (int b = 0; b < (int)vars.size(); ++b) { bool op = vars[b].cut >= 0; if (op != (mode == "oo") || (op && b < a)) continue; if (!fb.empty() && nm(b).find(fb) == std::string::npos) continue;
            for (int d = 0; d < 8; ++d) { const Ori& Bo = need(b, d); if (Bo.w > 80 || Bo.h > 80) continue;
                int w = A.w + Bo.w + 5, h = A.h + Bo.h + 5; for (int l = 0; l < Bo.q; ++l) { jobs.push_back({a, b, d, l}); jw.push_back(w); pre.push_back(pre.back() + (u64)w * h); } } } }
    const u64 N = pre.back(); if (!N) { printf("P=%d %s: no jobs (open variants %d)\n", P, mode.c_str(), nopen); return 0; }
    u64 K = (u64)(N * 0.6180339887) | 1; while (std::gcd(K, N) != 1) K += 2;
    std::atomic<u64> vis{0}; std::atomic<bool> stop{false}; const u64 BL = mode == "solo" ? 1 : 1024, B0 = getenv("START") ? atoll(getenv("START")) / BL : 0;
    std::unordered_set<u64> states; std::atomic<long> dups{0}; std::map<std::pair<int, int>, std::vector<Site>> solos;
    auto one = [&](u64 i) {
        u64 v = (u64)(((unsigned __int128)i * K + 1000003ULL) % N); int j = std::upper_bound(pre.begin(), pre.end(), v) - pre.begin() - 1; u64 r = v - pre[j]; const Job& J = jobs[j];
        const Ori& A = cache.at({J.a, 0}); const Ori* Bo = J.b >= 0 ? &cache.at({J.b, J.d}) : nullptr;
        int dx = 0, dy = 0, x0 = 0, y0 = 0, x1 = A.w, y1 = A.h;
        if (Bo) { dx = (int)(r % jw[j]) - Bo->w - 2; dy = (int)(r / jw[j]) - Bo->h - 2; x0 = std::min(0, dx); y0 = std::min(0, dy); x1 = std::max(A.w, dx + Bo->w); y1 = std::max(A.h, dy + Bo->h); }
        if (x1 - x0 > 112 || y1 - y0 > 112) return;
        int ux = 60 - (x0 + x1) / 2, uy = 60 - (y0 + y1) / 2;
        Env E; E.P = P; std::vector<B> e(P); std::vector<char> fr(P, 1);
        if (Bo) {
            int vx = ux + dx, vy = uy + dy;
            if (!hits_at(A.reach, Bo->reach, dx, dy)) return;
            B sb = Bo->sta.shifted(vx, vy); if (A.dsta.shifted(ux, uy).hits(sb)) return;
            B ea = A.ever.shifted(ux, uy); E.evb = Bo->ever.shifted(vx, vy); if (ea.hits(sb) || E.evb.hits(A.sta.shifted(ux, uy))) return; E.ever = ea | E.evb; ++tried;
            if (!DEPTH) {  // follow the pair once round the cycle; go on only if it meets the cycle again
                for (int t = 0; t < P; ++t) fr[t] = A.fr[t % A.q] && Bo->fr[(t + J.lag) % Bo->q];
                int bs = 0, bl = 0; for (int t = 0; t < P; ++t) if (fr[t] && !fr[(t + P - 1) % P]) { int l = 0; while (l < P && fr[(t + l) % P]) ++l; if (l > bl) bl = l, bs = t; }
                if (bl < 3 || bl >= P) return;
                B g = A.ph[bs % A.q].shifted(ux, uy); { B q = Bo->ph[(bs + J.lag) % Bo->q].shifted(vx, vy); if (dil(g).hits(q)) return; g |= q; }
                int ok = 0, th = bl + 1, str = 0; std::vector<Gl> gl; bool back = false;
                for (int t = 1; t <= th + P + 4; ++t) {
                    g = step(g); if (g.near_edge(3)) { if (++str > 3 || !tidy(g, t, gl)) return; } if (t <= th + 1) continue;
                    int ia = (bs + t) % A.q, ib = (bs + t + J.lag) % Bo->q; 
                    if (g.pop() >= A.pc[ia] + Bo->pc[ib] && g.covers(A.ph[ia].shifted(ux, uy)) && g.covers(Bo->ph[ib].shifted(vx, vy))) { if (++ok >= 2) { back = true; break; } } else ok = 0;
                }
                ++quick; if (!back) return;
            }
            // cheap free test first: the separate objects' own flags
            for (int t = 0; t < P; ++t) fr[t] = A.fr[t % A.q] && Bo->fr[(t + J.lag) % Bo->q];
            int nf = 0; for (int t = 0; t < P; ++t) { B p = A.ph[t % A.q].shifted(ux, uy), q = Bo->ph[(t + J.lag) % Bo->q].shifted(vx, vy); if (p.hits(q)) fr[t] = fr[(t + P - 1) % P] = 0; e[t] = p | q; E.eb.push_back(q); }
            for (int t = 0; t < P; ++t) { if (fr[t]) fr[t] = step(e[t]) == e[(t + 1) % P]; nf += fr[t]; } if (nf < 4) return;
        } else { for (int t = 0; t < P; ++t) e[t] = A.ph[t].shifted(ux, uy); fr = A.fr; E.ever = A.ever.shifted(ux, uy); ++tried; }
        int bs = 0, bl = 0; for (int t = 0; t < P; ++t) if (fr[t] && !fr[(t + P - 1) % P]) { int l = 0; while (l < P && fr[(t + l) % P]) ++l; if (l > bl) bl = l, bs = t; }
        if (bl < 3 || bl >= P) return;
        for (int t = 0; t < P; ++t) E.e.push_back(e[(t + bs) % P]); E.th = bl + 1; E.ux = ux; E.uy = uy; E.bs = bs;
        std::ostringstream nn; nn << nm(J.a); if (Bo) nn << "x" << nm(J.b) << "(d" << J.d << ",lag" << J.lag << ",dx" << dx << ",dy" << dy << ")"; E.name = nn.str();
        E.sta = E.ever; for (auto& b : E.e) E.sta = E.sta & b;
        Node n; n.g = E.e[0]; n.t = 0; n.lc = -1; const long g0 = guns; if (Bo && DEPTH) leaf(E, n);  // the bare pair is always tested
        int tt1 = -1;
        if (Bo && DEPTH) {  // add still lifes only if the partner is touched within a period (else it is a solo case) and is whole again by then
            std::vector<B> f; for (int t = 0; t < P; ++t) f.push_back(E.eb[(t + bs) % P]); B g = E.e[0]; bool touch = false, heal = false; int ok = 0, tt = -1; std::vector<Gl> gq; B hb = dil(E.evb);
            for (int t = 1; t <= E.th + P + 4; ++t) { g = step(g); if (!tidy(g, t, gq)) break; if (t < E.th) continue; B df = g ^ f[t % P]; if (df.hits(hb)) touch = true; if (touch && tt < 0) tt = t; if (!g.covers(f[t % P])) ok = 0; else if (touch && ++ok >= 2) { heal = true; break; } }
            tt1 = tt;
            if (!touch || !heal) { if (guns > g0) (touch ? hurt : late)++; return; }
        }
        if (getenv("TRACE") && !Bo) {  // put the removed part back by hand and report the first failing test
            Cells cc = norm(d4(pc[vars[J.a].o][vars[J.a].cut], 0)); Node m; 
            // locate: shift of prep() maps raw cells by (4-mx,4-my); recover it from ph[0]
            const Ori& R = A; B raw = B::of(pool[vars[J.a].o].c, 20, 20).minus(B::of(pc[vars[J.a].o][vars[J.a].cut])); int a1, b1, a2, b2; norm(raw.cells(), &a1, &b1); norm(R.ph[0].cells(), &a2, &b2);
            B c = B::of(pc[vars[J.a].o][vars[J.a].cut]).shifted(a2 - a1 + ux, b2 - b1 + uy), h = dil(c);
            bool lib = false; for (auto& k : cats) lib |= k.c == norm(c.cells());
            B g = E.e[0] | c; int f = -1, l = -1; for (int t = 1; t <= 2 * P; ++t) { g = step(g); if (!g.same_on(c, h)) { if (f < 0) f = t; if (t <= P) l = t; } }
            bool per = true; { B z = E.e[0] | c; for (int t = 0; t < P; ++t) z = step(z); per = z == (E.e[0] | c); }
            printf("TRACE %s size %d inlib %d th %d firsthit %d lasthit %d overlapEver %d overlap0 %d touch0 %d recovers %d periodic %d\n", E.name.c_str(), c.pop(), lib, E.th, f, l, c.hits(E.ever), c.hits(E.e[0]), h.hits(E.e[0]), recovers_on(E.e[0] | c, c, h, 0, E.th + 6), per);
            return;
        }
        if (Bo && DEPTH == 1 && vars[J.b].cut < 0 && !getenv("OLDGO")) {
            const Cells c0 = E.e[0].cells(); u64 k = ~0ULL; for (int d = 0; d < 8; ++d) k = std::min(k, B::of(norm(d4(c0, d))).hash());
            auto table = [&](int key, const Ori& O, int ph, int x, int y) -> const std::vector<Site>* {  // one object alone, same start tick
                const auto K = std::make_pair(key, ph * 100 + bl); { std::lock_guard<std::mutex> lk(mu); auto it = solos.find(K); if (it != solos.end()) return &it->second; }
                Env S; S.P = P; for (int t = 0; t < P; ++t) S.e.push_back(O.ph[(t + ph) % O.q].shifted(x, y)); S.ever = O.ever.shifted(x, y); S.sta = O.sta.shifted(x, y); S.th = E.th; S.ux = x; S.uy = y;
                std::vector<Site> v; go1(S, &v); std::lock_guard<std::mutex> lk(mu); return &solos.emplace(K, std::move(v)).first->second; };
            {   std::lock_guard<std::mutex> lk(mu); if (!getenv("NODEDUP") && !states.insert(k).second) { ++dups; return; } }
            E.vx = ux + dx; E.vy = uy + dy; E.solob = table(-1 - (J.b * 8 + J.d), *Bo, (bs + J.lag) % Bo->q, E.vx, E.vy);
            const std::vector<Site>* tab = table(J.a, A, bs, ux, uy);
            E.solo = tab; E.tt = tt1; ++live; go1(E, nullptr); return;
        }
        ++live; go(E, n, DEPTH, Bo && DEPTH);
    };
    const u64 B1 = getenv("END") ? std::min<u64>(N / BL + 1, atoll(getenv("END")) / BL) : N / BL + 1;
    pfor(B1 - std::min(B0, B1), [&](size_t b) { b += B0; if (stop) return; if (now() > tend) { stop = true; return; } u64 e = std::min<u64>(N, (b + 1) * BL); for (u64 i = b * BL; i < e; ++i) one(i); vis += e > b * BL ? e - b * BL : 0; });
    if (mode == "solo") { std::set<std::string> v; for (auto& x : closedv) v.insert(x); printf("closed again: %zu of %ld placed variants\n", v.size(), live.load()); }
    printf("P=%d %s d%d: open variants %d index %llu/%llu placed %ld followed %ld live %ld catalyst sims %ld leaves %ld OSC %ld GUN %ld distinct %zu late %ld hurt %ld duplicates %ld early %ld (table %ld, both %ld, late %ld) %.1fs\n", P, mode.c_str(), DEPTH, nopen, (unsigned long long)(vis.load() + B0 * BL), (unsigned long long)N, tried.load(), quick.load(), live.load(), sims.load(), leaves.load(), oscs.load(), guns.load(), seen.size(), late.load(), hurt.load(), dups.load(), early.load(), sT.load(), sB.load(), sL.load(), now() - T0);
}
