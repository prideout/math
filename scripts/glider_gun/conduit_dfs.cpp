// First-contact-ordered CatForce DFS for pure still-life conduits.
//
// A node is (board, tick, catalysts). A new catalyst may only be added at the tick when the
// active region first comes within Chebyshev distance 2 of it, so the past never changes and
// no placement set is visited twice. Every catalyst must be perturbed and must recover within
// RMAX ticks. Outputs are (a) a known signal + k gliders, (b) gliders only, (c) ANY active
// shape that repeats an earlier shape of the same run up to D4 (self-loop). Ash is never
// tolerated unless ASH=1 (then ash components are listed).
//
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/conduit_dfs.cpp -o /tmp/gg/dfs
//   /tmp/gg/dfs CATFILE SEED DEPTH THIT TEND RMAX OUT [ASH] [PRE "x y name orient;..."]
#include "gg.hpp"
using B = Board<1>;

struct Cat { std::string name; Cells c; B b0; int w, h; };
struct Sig { std::string name; Cells c; };
static std::vector<Sig> sigs = {
    {"B", from_rle("ob2o$3o$bo!")}, {"H", from_rle("o$3o$obo$2bo!")}, {"R", from_rle("b2o$2o$bo!")},
    {"P", from_rle("3o$obo$obo!")}, {"C", from_rle("2b2o$3o$bo!")},
    {"W", from_rle("2o$obo$2bo$2b2o!")}, {"I", from_rle("2o$b2o$2b2o!")}, {"T", from_rle("3o$bo!")},
    {"Q", from_rle("2o$2bo$3bo$3bo$3bo$2bo$2o!")},
    {"E", from_rle("3o$bo$b3o!")}, {"Y", from_rle("o$2o$b2o$bo!")}};
struct Hit { int id, d, ph, ox, oy; };
static std::map<Cells, Hit> tab;  // normalised cells -> signal
static std::set<int> sigpops;

static std::vector<Cat> cats;
static int THIT = 40, TEND = 64, RMAX = 30, DEPTH = 2, ASH = 0;
static std::mutex mu;
static FILE* fo;
static std::map<std::string, int> best;
static std::atomic<long> nodes{0}, sims{0};
static std::string seedname;

struct Placed { int cat, x, y; };
struct Node { B g, hist, C, Ch; int t; std::vector<Placed> pl; std::vector<Gl> gl; };

static B conv(const B& h, const Cat& c) {  // offsets (x,y) such that cat placed there meets h
    B z;
    for (auto [x, y] : c.c) for (int r = 0; r + y < 64; ++r) z.r[0][r] |= h.r[0][r + y] >> x;
    return z;
}

static void emit(const Node& n, const std::string& kind, int t, const std::vector<Gl>& gl,
                 const std::string& dst, int d, int dx, int dy, int rec, int ash) {
    Cells all = n.C.cells();
    std::ostringstream k; k << kind << ' ' << seedname << "->" << dst << " t=" << t << " d=" << d << " off=" << dx << ',' << dy << " gl=" << gl.size() << " ash=" << ash;
    std::ostringstream o; o << k.str() << " rec=" << rec << " |";
    std::set<std::tuple<int,int,int,int>> gk;
    for (auto& g : gl) { Gl h = g; h.x -= 32; h.y -= 32; gk.insert(gl_key(h)); }
    for (auto [a, b, c, e] : gk) o << ' ' << a << ',' << b << ',' << c << ',' << e;
    o << " |"; for (auto [x, y] : all) o << ' ' << x - 32 << ',' << y - 32;
    o << " |"; for (auto& p : n.pl) o << ' ' << cats[p.cat].name;
    std::string key = k.str() + (getenv("VARIANTS") && kind == "S" ? std::to_string(n.C.hash()) : "");
    std::lock_guard<std::mutex> lk(mu);
    auto it = best.find(key);
    if (it == best.end() || it->second > rec) { best[key] = rec; fprintf(fo, "%s\n", o.str().c_str()); fflush(fo); }
}

// Evolve to TEND without new catalysts and classify outputs.
static void leaf(const Node& n) {
    B g = n.g; auto gl = n.gl; int rec = 0;
    std::map<Cells, std::tuple<int,int,int,int>> seen;  // canonical active -> (t,d,ox,oy)
    std::set<int> done;
    for (int t = n.t + 1; t <= TEND; ++t) {
        g = step(g);
        if (g.near_edge(3)) { strip(g, t, gl, 8); if (g.near_edge(3)) return; }
        if (!g.same_on(n.C, n.Ch)) { rec = t; continue; }
        if (rec == 0 && !n.pl.empty()) continue;  // newest catalyst still idle
        B a = g.minus(n.C);
        int p = a.pop();
        if (p == 0) { if (!gl.empty()) emit(n, "G", t, gl, "-", 0, 0, 0, rec, 0); return; }
        if (p > 40) continue;
        B a2 = a; auto gl2 = gl; strip(a2, t, gl2);
        int p2 = a2.pop();
        if (p2 == 0) { emit(n, "G", t, gl2, "-", 0, 0, 0, rec, 0); return; }
        int ash = 0;
        if (ASH) {
            for (auto& c : comps(a2)) if (step(c) == c && !dil(dil(c)).hits(a2 ^ c)) { a2 = a2 ^ c; ++ash; }
            if (ash > ASH) continue;
            p2 = a2.pop(); if (!p2) continue;
        }
        if (a2.hits(n.Ch)) continue;
        int mx, my; Cells nc = norm(a2.cells(), &mx, &my);
        if (p2 <= 12 && sigpops.count(p2)) {
            auto it = tab.find(nc);
            if (it != tab.end() && done.insert(it->second.id * 8 + it->second.d).second) {
                auto& h = it->second;
                emit(n, "S", t - h.ph, gl2, sigs[h.id].name, h.d, mx - h.ox - 32, my - h.oy - 32, rec, ash);
            }
        }
        if (p2 >= 5 && !(step(a2) == a2) && !(step(step(a2)) == a2)) {  // self-loop detection on arbitrary shapes
            Cells bc; int bd = 0, bx = 0, by = 0; Cells raw = a2.cells();
            for (int d = 0; d < 8; ++d) {
                int ux, uy; Cells q = norm(d4(raw, d), &ux, &uy);
                if (bc.empty() || q < bc) { bc = q; bd = d; bx = ux; by = uy; }
            }
            auto it = seen.find(bc);
            if (it != seen.end()) {
                auto [t0, d0, x0, y0] = it->second;
                if (rec > t0 && t - t0 >= 10) {
                    std::ostringstream o; o << "X" << p2 << "@" << t0 << ":" << d0 << ":" << x0 << ":" << y0;
                    emit(n, "L", t - t0, gl2, o.str(), bd, bx, by, rec, ash);
                    return;
                }
            } else seen[bc] = {t, bd, bx, by};
        }
    }
}

// Does catalyst b (halo h, both on the board already) get hit by tick THIT and recover within RMAX?
static bool recovers(B g, const B& c, const B& h, int t) {
    int th = -1, ok = 0;
    for (++t; t <= TEND; ++t) {
        g = step(g);
        if (g.near_edge(2)) return th >= 0 && ok >= 2;
        bool in = g.same_on(c, h);
        if (th < 0) { if (!in) th = t; else if (t > THIT) return false; }
        else if (in) { if (++ok >= 4) return true; }
        else { ok = 0; if (t - th > RMAX) return false; }
    }
    return th >= 0 && ok >= 2;
}

// children of n with exactly one more catalyst
static void expand(const Node& n, std::vector<Node>* out, const std::function<void(const Node&)>& f) {
    B g = n.g, hist = n.hist; auto gl = n.gl;
    const bool gl1 = seedname == "G" && n.pl.empty();  // lane translation symmetry: 4 start ticks suffice
    for (int t = n.t; t <= (gl1 ? 7 : THIT); ++t) {
        if (t > n.t) {
            g = step(g);
            if (g.near_edge(3)) { strip(g, t, gl, 8); if (g.near_edge(3)) return; }
        }
        B act = g ^ (g & n.C);               // live cells beyond the resting catalysts
        B nowd = dil(dil(act)), nhist = hist | nowd;
        bool fresh = !(nhist == hist);
        // at the parent's own tick, catalysts of larger index than the last may still be added
        if ((fresh || t == n.t) && !(gl1 && t < 4)) {
            for (int ci = 0; ci < (int)cats.size(); ++ci) {
                const Cat& k = cats[ci];
                B o = conv(nhist, k).minus(conv(hist, k));
                for (int y = 4; y + k.h < 60; ++y) for (u64 v = o.r[0][y] >> 4 << 4; v; v &= v - 1) {
                    int x = __builtin_ctzll(v); if (x + k.w > 60) break;
                    if (t == n.t && !n.pl.empty()) { auto& L = n.pl.back(); if (std::tie(ci, y, x) <= std::tie(L.cat, L.y, L.x)) continue; }
                    B c = k.b0.shifted(x, y), h = dil(c);
                    if (h.hits(g) || h.hits(n.C)) continue;
                    if (n.Ch.hits(h)) { B u = n.C | c; if (!(step(u) == u)) continue; }
                    ++sims;
                    Node m; m.g = g | c; 
                    if (!recovers(m.g, c, h, t)) continue;
                    m.hist = hist; m.C = n.C | c; m.Ch = dil(m.C); m.t = t; m.pl = n.pl; m.pl.push_back({ci, x, y}); m.gl = gl;
                    ++nodes;
                    if (out) out->push_back(m); else f(m);
                }
            }
        }
        hist = nhist;
    }
}

int main(int ac, char** av) {
    if (ac < 8) { puts("usage: dfs CATFILE SEED DEPTH THIT TEND RMAX OUT [ASH] [PREFIX cells x,y;..]"); return 1; }
    std::ifstream in(av[1]); std::string nm, rl;
    while (in >> nm >> rl) for (auto& o : orients(from_rle(rl))) {
        Cat k{nm, o, B::of(o), 0, 0}; for (auto [x, y] : o) { k.w = std::max(k.w, x + 1); k.h = std::max(k.h, y + 1); }
        cats.push_back(k);
    }
    DEPTH = atoi(av[3]); THIT = atoi(av[4]); TEND = atoi(av[5]); RMAX = atoi(av[6]); fo = fopen(av[7], "w");
    if (ac > 8) ASH = atoi(av[8]);
    for (int i = 0; i < (int)sigs.size(); ++i) {
        Cells c = sigs[i].c;
        for (int p = 0; p < 4; ++p) {
            for (int d = 0; d < 8; ++d) { int ox, oy; Cells q = norm(d4(c, d), &ox, &oy); tab.emplace(q, Hit{i, d, p, ox, oy}); }
            sigpops.insert(c.size()); c = cells_step(c);
        }
    }
    seedname = av[2];
    Cells sc;
    if (seedname == "G") { sc = glider0(); for (auto& [x, y] : sc) { x -= 1; y -= 1; } for (auto& [x, y] : sc) { x -= 8; y -= 8; } }
    else for (auto& s : sigs) if (s.name == seedname) sc = s.c;
    Node root; root.g = B::of(sc, 32, 32); root.t = 0;
    if (ac > 9) {  // fixed starting catalysts
        std::string s = av[9]; for (auto& ch : s) if (ch == ';' || ch == ',') ch = ' ';
        std::istringstream i(s); int x, y; while (i >> x >> y) root.C.set(x + 32, y + 32);
        root.g |= root.C; root.Ch = dil(root.C);
    }
    double t0 = now();
    std::vector<Node> lv; 
    if (ac > 9) leaf(root);
    expand(root, &lv, nullptr);
    std::map<std::string, int> use; for (auto& n : lv) ++use[cats[n.pl[0].cat].name];
    printf("%s: %zu oriented cats, depth-1 survivors %zu, %.1fs\n", av[2], cats.size(), lv.size(), now() - t0);
    std::vector<std::pair<int, std::string>> u; for (auto& [a, b] : use) u.push_back({b, a}); std::sort(u.rbegin(), u.rend());
    for (size_t i = 0; i < u.size() && i < 24; ++i) printf(" %s:%d", u[i].second.c_str(), u[i].first); puts("");
    if (DEPTH == 1) for (auto& n : lv) {  // behaviour class = first clean board after recovery
        B g = n.g; int ok = 0, th = 0;
        for (int t = n.t + 1; t <= TEND; ++t) {
            g = step(g); bool in = g.same_on(n.C, n.Ch);
            if (!in) { th = t; ok = 0; } else if (th && ++ok >= 4) { B a = g.minus(n.C); fprintf(fo, "K %s %d %016llx\n", cats[n.pl[0].cat].name.c_str(), t, (unsigned long long)a.hash()); break; }
            if (g.near_edge(2)) break;
        }
    }
    pfor(lv.size(), [&](size_t i) { leaf(lv[i]); });
    if (DEPTH >= 2) {
        std::vector<Node> l2; std::mutex m2;
        pfor(lv.size(), [&](size_t i) {
            std::vector<Node> o; expand(lv[i], &o, nullptr);
            for (auto& n : o) leaf(n);
            if (DEPTH >= 3) { std::lock_guard<std::mutex> lk(m2); for (auto& n : o) l2.push_back(std::move(n)); }
        });
        printf("  depth 2 done: nodes %ld sims %ld outputs %zu %.1fs\n", nodes.load(), sims.load(), best.size(), now() - t0); fflush(stdout);
        if (DEPTH >= 3) {
            std::atomic<size_t> dn{0};
            pfor(l2.size(), [&](size_t i) {
                std::function<void(const Node&, int)> go = [&](const Node& n, int d) {
                    expand(n, nullptr, [&](const Node& m) { leaf(m); if (d > 1) go(m, d - 1); });
                };
                go(l2[i], DEPTH - 2);
                size_t k = ++dn; if (k % (l2.size() / 10 + 1) == 0) { printf("   %zu/%zu %.0fs\n", k, l2.size(), now() - t0); fflush(stdout); }
            });
            printf("  depth %d done: nodes %ld sims %ld outputs %zu %.1fs\n", DEPTH, nodes.load(), sims.load(), best.size(), now() - t0);
        }
    }
    fclose(fo);
}
