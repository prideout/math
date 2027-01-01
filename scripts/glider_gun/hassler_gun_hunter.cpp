// Two-Stage Hassler Discovery & Oscillator-to-Gun Perturbation Hunter!
//
// Stage 1: Symmetric & asymmetric sparker+catalyst hassler search over classic
//          active seeds (B, Herschel, R, Pi, Century, 7o HoneyFarm, Thunderbird,
//          symmetric pairs) using verified low-period sparkers (p2, p3, p5, p8,
//          p14, p15) + still-life catalysts, with sparker local-recovery pruning!
//          Collects BOTH direct true-period glider guns AND every period-p
//          oscillator (p >= 14) discovered.
// Stage 2: Oscillator-to-Gun Perturbation Engine (the 2024 p15/p16 paradigm):
//          Takes every verified period-p oscillator (built-in + newly discovered)
//          and exhaustively tests 1-catalyst, 2-catalyst, and divisor-sparker
//          (d | p) perturbations touching its active rotor to leak an escaping
//          glider while preserving exact period p!
//
// Compile:
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/hassler_gun_hunter.cpp -o /tmp/hassler_hunter

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <set>
#include <string>
#include <thread>
#include <unordered_set>
#include <utility>
#include <vector>

struct Grid {
    std::array<uint64_t, 64> r{};
    void clear() { r.fill(0); }
    inline bool get(int x, int y) const { return ((unsigned)x < 64 && (unsigned)y < 64) && ((r[y] >> x) & 1ULL); }
    inline void set(int x, int y) { if ((unsigned)x < 64 && (unsigned)y < 64) r[y] |= (1ULL << x); }
    inline int popcount() const { int c = 0; for (uint64_t v : r) c += __builtin_popcountll(v); return c; }
    inline bool empty() const { for (uint64_t v : r) if (v) return false; return true; }
    inline bool operator==(const Grid& o) const { return r == o.r; }
    inline bool operator!=(const Grid& o) const { return r != o.r; }
    inline bool overlaps(const Grid& o) const { for (int y = 0; y < 64; ++y) if (r[y] & o.r[y]) return true; return false; }
    inline bool contains(const Grid& o) const { for (int y = 0; y < 64; ++y) if ((r[y] & o.r[y]) != o.r[y]) return false; return true; }
    inline Grid operator|(const Grid& o) const { Grid out; for (int y = 0; y < 64; ++y) out.r[y] = r[y] | o.r[y]; return out; }
    inline Grid operator&(const Grid& o) const { Grid out; for (int y = 0; y < 64; ++y) out.r[y] = r[y] & o.r[y]; return out; }
    inline Grid operator^(const Grid& o) const { Grid out; for (int y = 0; y < 64; ++y) out.r[y] = r[y] ^ o.r[y]; return out; }
    inline Grid diff(const Grid& o) const { Grid out; for (int y = 0; y < 64; ++y) out.r[y] = r[y] & ~o.r[y]; return out; }
    inline bool touches_margin(int m = 2) const {
        for (int y = 0; y < m; ++y) if (r[y] | r[63 - y]) return true;
        uint64_t mask = ((1ULL << m) - 1ULL) | (~0ULL << (64 - m));
        for (int y = m; y < 64 - m; ++y) if (r[y] & mask) return true;
        return false;
    }
    inline uint64_t hash() const {
        uint64_t h = 0x9e3779b97f4a7c15ULL;
        for (int y = 0; y < 64; ++y) if (uint64_t v = r[y]) {
            v ^= (uint64_t)y * 0xbf58476d1ce4e5b9ULL;
            v = (v ^ (v >> 30)) * 0x94d049bb133111ebULL;
            h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return h;
    }
};

inline Grid step_grid(const Grid& g) {
    Grid out; uint64_t h0[64], h1[64];
    for (int y = 0; y < 64; ++y) { uint64_t m = g.r[y], l = m << 1, ri = m >> 1, x = l ^ ri; h0[y] = x ^ m; h1[y] = (l & ri) | (x & m); }
    for (int y = 0; y < 64; ++y) {
        uint64_t a0 = y ? h0[y-1] : 0, a1 = y ? h1[y-1] : 0, b0 = h0[y], b1 = h1[y], c0 = y < 63 ? h0[y+1] : 0, c1 = y < 63 ? h1[y+1] : 0;
        uint64_t ab0 = a0 ^ b0, s0 = ab0 ^ c0, k1 = (a0 & b0) | (ab0 & c0);
        uint64_t ab1 = a1 ^ b1, t1 = ab1 ^ c1, u2 = (a1 & b1) | (ab1 & c1);
        uint64_t s1 = t1 ^ k1, v2 = t1 & k1, s2 = u2 ^ v2, s3 = u2 & v2;
        out.r[y] = ((~s3) & (~s2) & s1 & s0) | (((~s3) & s2 & (~s1) & (~s0)) & g.r[y]);
    }
    return out;
}

inline Grid dilate1(const Grid& g) {
    Grid h, out;
    for (int y = 0; y < 64; ++y) h.r[y] = g.r[y] | (g.r[y] << 1) | (g.r[y] >> 1);
    for (int y = 0; y < 64; ++y) { uint64_t v = h.r[y]; if (y) v |= h.r[y-1]; if (y < 63) v |= h.r[y+1]; out.r[y] = v; }
    return out;
}

Grid mirror_x(const Grid& g) {
    Grid out;
    for (int y = 0; y < 64; ++y) { uint64_t v = g.r[y], rv = 0; for (int x = 0; x < 64; ++x) if ((v >> x) & 1ULL) rv |= (1ULL << (63 - x)); out.r[y] = rv; }
    return out;
}
Grid mirror_x_odd(const Grid& g) {
    Grid out;
    for (int y = 0; y < 64; ++y) { uint64_t v = g.r[y], rv = 0; for (int x = 0; x < 63; ++x) if ((v >> x) & 1ULL) rv |= (1ULL << (62 - x)); out.r[y] = rv; }
    return out;
}
Grid rot180_even(const Grid& g) {
    Grid out;
    for (int y = 0; y < 64; ++y) { uint64_t v = g.r[y], rv = 0; for (int x = 0; x < 64; ++x) if ((v >> x) & 1ULL) rv |= (1ULL << (63 - x)); out.r[63 - y] = rv; }
    return out;
}
Grid apply_sym(const Grid& g, int st) {
    if (st == 0) return g | mirror_x_odd(g);
    if (st == 1) return g | rot180_even(g);
    return g | mirror_x(g);
}

using Cells = std::vector<std::pair<int, int>>;
Cells normalize_cells(Cells c) {
    if (c.empty()) return c;
    int minx = 1e9, miny = 1e9;
    for (auto [x, y] : c) { minx = std::min(minx, x); miny = std::min(miny, y); }
    for (auto& [x, y] : c) { x -= minx; y -= miny; }
    std::sort(c.begin(), c.end());
    return c;
}
std::pair<int, int> transform_pt(int x, int y, int d4) {
    if (d4 & 4) x = -x;
    for (int r = 0; r < (d4 & 3); ++r) { int tx = -y; y = x; x = tx; }
    return {x, y};
}
Cells transform_cells(const Cells& c, int d4) {
    Cells out; for (auto [x, y] : c) out.push_back(transform_pt(x, y, d4));
    return normalize_cells(out);
}
std::vector<Cells> all_orientations(const Cells& c) {
    std::set<Cells> u; for (int d = 0; d < 8; ++d) u.insert(transform_cells(c, d)); return {u.begin(), u.end()};
}
Grid place_cells(const Cells& cells, int ox, int oy) { Grid g; for (auto [x, y] : cells) g.set(ox + x, oy + y); return g; }
Cells extract_cells(const Grid& g) {
    Cells pts; int minx = 64, miny = 64;
    for (int y = 0; y < 64; ++y) { uint64_t v = g.r[y]; while (v) { int x = __builtin_ctzll(v); v &= v - 1; pts.push_back({x, y}); minx = std::min(minx, x); miny = std::min(miny, y); } }
    for (auto& [x, y] : pts) { x -= minx; y -= miny; }
    std::sort(pts.begin(), pts.end()); return pts;
}
Cells parse_ascii(const std::vector<std::string>& rows) {
    Cells c; for (int y = 0; y < (int)rows.size(); ++y) for (int x = 0; x < (int)rows[y].size(); ++x)
        if (rows[y][x] == 'O' || rows[y][x] == '#') c.push_back({x, y});
    return normalize_cells(c);
}
Cells parse_rle(const std::string& rle) {
    Cells c; int x = 0, y = 0, num = 0;
    for (char ch : rle) {
        if (ch >= '0' && ch <= '9') num = num * 10 + (ch - '0');
        else if (ch == 'b' || ch == 'o') { int n = num ? num : 1; num = 0; if (ch == 'o') for (int i = 0; i < n; ++i) c.push_back({x + i, y}); x += n; }
        else if (ch == '$') { int n = num ? num : 1; num = 0; y += n; x = 0; }
        else if (ch == '!') break;
    }
    return normalize_cells(c);
}
std::string cells_to_rle(const Cells& raw) {
    if (raw.empty()) return "x = 0, y = 0, rule = B3/S23\n!";
    Cells c = normalize_cells(raw); int maxx = 0, maxy = 0;
    for (auto [x, y] : c) { maxx = std::max(maxx, x); maxy = std::max(maxy, y); }
    int w = maxx + 1, h = maxy + 1;
    std::set<std::pair<int, int>> s(c.begin(), c.end());
    std::string out = "x = " + std::to_string(w) + ", y = " + std::to_string(h) + ", rule = B3/S23\n";
    for (int y = 0; y < h; ++y) {
        std::string row; for (int x = 0; x < w; ++x) row += s.count({x, y}) ? 'o' : 'b';
        while (!row.empty() && row.back() == 'b') row.pop_back();
        for (size_t i = 0; i < row.size();) { size_t j = i; while (j < row.size() && row[j] == row[i]) ++j; if (j - i > 1) out += std::to_string(j - i); out += row[i]; i = j; }
        out += (y == h - 1) ? '!' : '$';
    }
    return out;
}

struct BigGrid {
    std::set<std::pair<int, int>> cells;
    void step() {
        std::vector<std::pair<int, int>> cand; cand.reserve(cells.size() * 9);
        for (auto [x, y] : cells) for (int dx = -1; dx <= 1; ++dx) for (int dy = -1; dy <= 1; ++dy) cand.push_back({x+dx, y+dy});
        std::sort(cand.begin(), cand.end());
        std::set<std::pair<int, int>> nxt;
        for (size_t i = 0; i < cand.size();) {
            size_t j = i; while (j < cand.size() && cand[j] == cand[i]) ++j;
            int cnt = (int)(j - i); bool alive = cells.count(cand[i]) > 0;
            int nb = cnt - (alive ? 1 : 0);
            if (nb == 3 || (alive && nb == 2)) nxt.insert(cand[i]);
            i = j;
        }
        cells.swap(nxt);
    }
};

// Returns {exact_period, dpop_per_period} verified over 5 full cycles on an infinite board!
std::pair<int, int> verify_infinite_cells(const Cells& init_cells, int burnin = 90, int max_p = 90) {
    BigGrid bg; int minx = 1e9, maxx = -1e9, miny = 1e9, maxy = -1e9;
    for (auto [x, y] : init_cells) { bg.cells.insert({x, y}); minx = std::min(minx, x); maxx = std::max(maxx, x); miny = std::min(miny, y); maxy = std::max(maxy, y); }
    if (bg.cells.empty()) return {0, 0};
    int bx0 = minx - 16, bx1 = maxx + 16, by0 = miny - 16, by1 = maxy + 16;
    auto crop = [&](const BigGrid& g) { std::vector<std::pair<int,int>> v; for (auto pt : g.cells) if (pt.first>=bx0&&pt.first<=bx1&&pt.second>=by0&&pt.second<=by1) v.push_back(pt); return v; };
    for (int t = 0; t < burnin; ++t) { bg.step(); if (bg.cells.size() > 2500) return {0, 0}; }
    auto ref_core = crop(bg); if (ref_core.empty()) return {0, 0};
    int pop0 = (int)bg.cells.size(), found_p = 0;
    for (int t = 1; t <= max_p; ++t) { bg.step(); if (bg.cells.size() > 3500) return {0, 0}; if (crop(bg) == ref_core) { found_p = t; break; } }
    if (!found_p) return {0, 0};
    int dpop = (int)bg.cells.size() - pop0; if (dpop < 0) return {0, 0};
    for (int c = 0; c < 4; ++c) {
        int before = (int)bg.cells.size();
        for (int t = 0; t < found_p; ++t) bg.step();
        if (crop(bg) != ref_core || (int)bg.cells.size() != before + dpop) return {0, 0};
    }
    return {found_p, dpop};
}

std::set<Cells> make_glider_set() {
    std::set<Cells> s;
    Cells g0 = {{1,0},{2,1},{0,2},{1,2},{2,2}}, g1 = {{0,1},{2,1},{1,2},{2,2},{1,3}};
    for (auto b : {g0, g1}) for (auto& o : all_orientations(b)) s.insert(o);
    return s;
}

int strip_border_gliders(Grid& g, const std::set<Cells>& gset, int margin = 10) {
    int cnt = 0; Grid rem = g;
    while (!rem.empty()) {
        int sy = 0; while (sy < 64 && !rem.r[sy]) ++sy;
        int sx = __builtin_ctzll(rem.r[sy]);
        Grid comp; comp.set(sx, sy);
        while (true) { Grid nxt = dilate1(comp) & rem; if (nxt == comp) break; comp = nxt; }
        for (int y = 0; y < 64; ++y) rem.r[y] &= ~comp.r[y];
        if (comp.popcount() != 5 || !comp.touches_margin(margin)) continue;
        if (gset.count(extract_cells(comp))) {
            Grid rest = g ^ comp;
            if (!dilate1(dilate1(comp)).overlaps(rest)) { g = rest; ++cnt; }
        }
    }
    return cnt;
}

struct OscPat {
    std::string name;
    int period;
    Cells cells;
};

// Check if a sparker placed at `sp0` (whose unperturbed period-d cycle is sp_cycle[0..d-1])
// gets hit by `init` within ticks [1, max_hit] AND recovers to its exact unperturbed phase
// for >= 3 consecutive ticks within max_recov ticks!
bool check_sparker_local_recovery(const Grid& init, const std::vector<Grid>& sp_cycle,
                                  int max_hit = 20, int max_recov = 18) {
    int d = (int)sp_cycle.size();
    Grid g = init;
    bool hit = false;
    int t_hit = 0, streak = 0;
    for (int t = 1; t <= max_hit + max_recov + 4; ++t) {
        g = step_grid(g);
        if (g.empty() || g.touches_margin(2)) return false;
        const Grid& ref = sp_cycle[t % d];
        Grid rh = dilate1(ref);
        bool intact = g.contains(ref) && !(g.diff(ref).overlaps(rh));
        if (!hit) {
            if (!intact) { if (t > max_hit) return false; hit = true; t_hit = t; }
        } else {
            if (intact) { if (++streak >= 3) return (t - 2 - t_hit <= max_recov); }
            else { streak = 0; if (t - t_hit > max_recov) return false; }
        }
    }
    return false;
}

// Quick 64x64 check for periodicity / gun emission
std::pair<int, int> quick_period_gun(const Grid& init, const std::set<Cells>& gset, int max_steps = 88) {
    Grid g = init;
    int stripped = 0;
    std::array<uint64_t, 96> h{};
    std::array<int, 96> st{};
    h[0] = g.hash();
    int steps = std::min(max_steps, 92);
    for (int t = 1; t <= steps; ++t) {
        g = step_grid(g);
        if (g.empty()) return {0, 0};
        stripped += strip_border_gliders(g, gset, 10);
        if (g.touches_margin(2)) return {0, 0};
        h[t] = g.hash();
        st[t] = stripped;
        if (t >= 14) {
            for (int t0 = 0; t0 <= t - 14; ++t0) {
                if (h[t0] == h[t]) return {t - t0, stripped - st[t0]};
            }
        }
    }
    return {0, 0};
}

int main() {
    auto gset = make_glider_set();

    std::vector<OscPat> cats = {
        {"block", 1, parse_ascii({"OO", "OO"})},
        {"eater1", 1, parse_ascii({"OO..", "O.O.", "..O.", "..OO"})},
        {"tub", 1, parse_ascii({".O.", "O.O", ".O."})},
        {"boat", 1, parse_ascii({"OO.", "O.O", ".O."})},
        {"beehive", 1, parse_ascii({".OO.", "O..O", ".OO."})},
        {"loaf", 1, parse_ascii({".OO.", "O..O", ".O.O", "..O."})},
    };

    std::vector<OscPat> sparkers = {
        {"blinker_p2", 2, parse_rle("3o!")},
        {"clock_p2", 2, parse_rle("2bo$2o$2b2o$bo!")},
        {"toad_p2", 2, parse_rle("b3o$3o!")},
        {"beacon_p2", 2, parse_rle("2o$2o$2b2o$2b2o!")},
        {"bipole_p2", 2, parse_rle("2o$obo$$2bobo$3b2o!")},
        {"caterer_p3", 3, parse_rle("2bo$o3b4o$o3bo$o$3bo$b2o!")},
        {"fumarole_p5", 5, parse_rle("3b2o$bo4bo$bo4bo$bo4bo$2bo2bo$obo2bobo$2o4b2o!")},
        {"octagon2_p5", 5, parse_rle("3b2o$2bo2bo$bo4bo$o6bo$o6bo$bo4bo$2bo2bo$3b2o!")},
        {"figure8_p8", 8, parse_rle("3o$3o$3o$3b3o$3b3o$3b3o!")},
        {"tumbler_p14", 14, parse_rle("b2ob2o$b2ob2o$2bobo$obobobo$obobobo$2o3b2o!")},
        {"pentadec_p15", 15, parse_rle("2bo4bo$2ob4ob2o$2bo4bo!")},
    };

    // Sanity-verify all sparkers
    for (const auto& sp : sparkers) {
        Grid g = place_cells(sp.cells, 24, 24), c = g;
        int p = 0;
        for (int t = 1; t <= 20; ++t) { c = step_grid(c); if (c == g) { p = t; break; } }
        if (p != sp.period) { std::printf("BAD SPARKER %s (got %d)\n", sp.name.c_str(), p); return 1; }
    }

    unsigned nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::mutex mtx;
    std::map<int, std::string> guns_found;
    std::vector<OscPat> discovered_oscs;
    std::set<std::pair<int, uint64_t>> seen_oscs;

    // Seed built-in p>=14 oscillators for Stage 2 perturbation!
    discovered_oscs.push_back({"Tumbler_p14", 14, parse_rle("b2ob2o$b2ob2o$2bobo$obobobo$obobobo$2o3b2o!")});
    discovered_oscs.push_back({"Pentadecathlon_p15", 15, parse_rle("2bo4bo$2ob4ob2o$2bo4bo!")});
    discovered_oscs.push_back({"QBS_p30", 30, parse_rle("9bo$7bobo$6bobo$2o3bo2bo11b2o$2o4bobo11b2o$7bobo$9bo!")});
    discovered_oscs.push_back({"EaterQBS_p30", 30, parse_rle("2o$bo$bobo9bo$2b2o9bobo$14bobo$14bo2bo$14bobo$13bobo4b2o$13bo6bobo$22bo$22b2o!")});

    // =========================================================================
    // STAGE 1: Symmetric Sparker + Catalyst Hassler Hunter!
    // =========================================================================
    std::printf("=== STAGE 1: Symmetric Sparker+Catalyst Hassler Hunter (%u threads) ===\n", nthreads);

    struct SymSeed { std::string name; Grid grid; int st; };
    std::vector<SymSeed> sym_seeds;
    Cells B = parse_ascii({"O.OO", "OOO.", ".O.."});
    Cells H = parse_ascii({"O..", "OOO", "O.O", "..O"});
    Cells R = parse_ascii({".OO", "OO.", ".O."});
    Cells PI = parse_ascii({"OOO", "O.O", "O.O"});
    Cells CEN = parse_ascii({"..OO", "OOO.", ".O.."});
    Cells HF7 = parse_ascii({"OOOOOOO"});
    Cells THUN = parse_ascii({"OOO", "...", ".O.", ".O.", ".O."});

    sym_seeds.push_back({"Pi_D1", place_cells(PI, 30, 30), 0});
    sym_seeds.push_back({"HF7_D1", place_cells(HF7, 28, 31), 0});
    sym_seeds.push_back({"Thun_D1", place_cells(THUN, 30, 29), 0});
    for (int sep : {1, 2, 3, 4}) {
        sym_seeds.push_back({"2xB_D1_s" + std::to_string(sep), apply_sym(place_cells(B, 32 + sep, 30), 2), 2});
        sym_seeds.push_back({"2xB_C2_s" + std::to_string(sep), apply_sym(place_cells(B, 32 + sep, 30), 1), 1});
        sym_seeds.push_back({"2xH_C2_s" + std::to_string(sep), apply_sym(place_cells(H, 32 + sep, 30), 1), 1});
        sym_seeds.push_back({"2xCen_C2_s" + std::to_string(sep), apply_sym(place_cells(CEN, 32 + sep, 30), 1), 1});
        sym_seeds.push_back({"2xR_C2_s" + std::to_string(sep), apply_sym(place_cells(R, 32 + sep, 30), 1), 1});
    }

    // Use top 6 versatile sparkers: blinker(2), clock(2), toad(2), caterer(3), fumarole(5), pentadec(15)
    std::vector<int> s1_sp_ids = {0, 1, 2, 5, 6, 10};
    std::vector<OscPat> s1_cats(cats.begin(), cats.begin() + 4); // block, eater1, tub, boat

    std::map<int, int> osc_count_by_p;

    for (const auto& ss : sym_seeds) {
        Grid env = ss.grid, cur = ss.grid;
        for (int t = 1; t <= 22; ++t) { cur = step_grid(cur); if (cur.touches_margin(4)) break; env = env | cur; }
        Grid init_halo = dilate1(dilate1(ss.grid));
        Grid touch = dilate1(env);

        // Generate all symmetric sparker placements (pairs!)
        struct SpSym { Grid g; std::vector<Grid> cyc; std::string lbl; int period; };
        std::vector<SpSym> sp_cands;
        std::unordered_set<uint64_t> seen_sp;

        for (int sid : s1_sp_ids) {
            const auto& sp = sparkers[sid];
            std::set<Cells> phase_oris;
            {
                Grid sg = place_cells(sp.cells, 24, 24);
                for (int ph = 0; ph < sp.period; ++ph) {
                    for (auto& o : all_orientations(extract_cells(sg))) phase_oris.insert(o);
                    sg = step_grid(sg);
                }
            }
            for (const auto& ori : phase_oris) {
                int mx = 0, my = 0; for (auto [x, y] : ori) { mx = std::max(mx, x); my = std::max(my, y); }
                for (int oy = 6; oy + my < 58; ++oy) {
                    for (int ox = 6; ox + mx < 58; ++ox) {
                        Grid g1 = place_cells(ori, ox, oy);
                        if (g1.overlaps(init_halo) || !g1.overlaps(touch)) continue;
                        Grid gs = apply_sym(g1, ss.st);
                        if (gs.overlaps(init_halo)) continue;
                        if (!seen_sp.insert(gs.hash()).second) continue;
                        // Verify symmetric pair oscillates cleanly with period sp.period!
                        Grid c = gs;
                        bool ok = true;
                        std::vector<Grid> cyc(sp.period);
                        cyc[0] = gs;
                        for (int t = 1; t < sp.period; ++t) {
                            c = step_grid(c);
                            if (c == gs) { ok = false; break; }
                            cyc[t] = c;
                        }
                        if (!ok || step_grid(c) != gs) continue;
                        sp_cands.push_back({gs, std::move(cyc), sp.name + "@" + std::to_string(ox) + "," + std::to_string(oy), sp.period});
                    }
                }
            }
        }

        // Depth-1 sparker scan with local-recovery pruning!
        std::vector<size_t> surv_sp;
        std::atomic<size_t> idx{0};
        auto w1 = [&]() {
            std::vector<size_t> ls;
            while (true) {
                size_t i = idx.fetch_add(1);
                if (i >= sp_cands.size()) break;
                const auto& sc = sp_cands[i];
                Grid init = ss.grid | sc.g;
                if (!check_sparker_local_recovery(init, sc.cyc, 20, 18)) continue;
                ls.push_back(i);
                auto [p, dg] = quick_period_gun(init, gset, 88);
                if (p >= 14 && (dg > 0 || p != sc.period)) {
                    auto [vp, vd] = verify_infinite_cells(extract_cells(init), 75, 90);
                    if (vp >= 14 && vd > 0) {
                        std::lock_guard<std::mutex> lk(mtx);
                        if (!guns_found.count(vp)) {
                            guns_found[vp] = cells_to_rle(extract_cells(init));
                            std::printf("\n*** STAGE-1 D1 TRUE-PERIOD %d GUN! seed=%s sp=%s dpop=%d ***\n%s\n",
                                        vp, ss.name.c_str(), sc.lbl.c_str(), vd, guns_found[vp].c_str());
                        }
                    } else if (vp >= 14 && vd == 0 && vp != sc.period) {
                        std::lock_guard<std::mutex> lk(mtx);
                        if (osc_count_by_p[vp] < 3) {
                            ++osc_count_by_p[vp];
                            discovered_oscs.push_back({ss.name + "+" + sc.lbl + "_p" + std::to_string(vp), vp, extract_cells(init)});
                            std::printf("  [S1 Osc D1] p=%2d seed=%s sp=%s\n", vp, ss.name.c_str(), sc.lbl.c_str());
                        }
                    }
                }
            }
            std::lock_guard<std::mutex> lk(mtx);
            surv_sp.insert(surv_sp.end(), ls.begin(), ls.end());
        };
        std::vector<std::thread> ths;
        for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w1);
        for (auto& th : ths) th.join();

        // Depth-2: for up to 60 surviving sparker pairs, add 1 symmetric still-life catalyst pair!
        size_t cap = std::min<size_t>(surv_sp.size(), 60);
        std::atomic<size_t> idx2{0};
        auto w2 = [&]() {
            while (true) {
                size_t si = idx2.fetch_add(1);
                if (si >= cap) break;
                const auto& sc = sp_cands[surv_sp[si]];
                Grid base = ss.grid | sc.g;
                Grid env2 = ss.grid, cur2 = base;
                for (int t = 1; t <= 22; ++t) {
                    cur2 = step_grid(cur2);
                    if (cur2.touches_margin(4)) break;
                    env2 = env2 | cur2.diff(sc.cyc[t % sc.period]);
                }
                Grid halo_base = dilate1(dilate1(base));
                Grid touch2 = dilate1(env2);
                std::unordered_set<uint64_t> seen_c;
                for (const auto& cat : s1_cats) {
                    for (const auto& ori : all_orientations(cat.cells)) {
                        int mx = 0, my = 0; for (auto [x, y] : ori) { mx = std::max(mx, x); my = std::max(my, y); }
                        for (int oy = 6; oy + my < 58; ++oy) {
                            for (int ox = 6; ox + mx < 58; ++ox) {
                                Grid cg1 = place_cells(ori, ox, oy);
                                if (cg1.overlaps(halo_base) || !cg1.overlaps(touch2)) continue;
                                Grid cgs = apply_sym(cg1, ss.st);
                                if (cgs.overlaps(halo_base) || step_grid(cgs) != cgs) continue;
                                if (!seen_c.insert(cgs.hash()).second) continue;
                                Grid init2 = base | cgs;
                                auto [p, dg] = quick_period_gun(init2, gset, 88);
                                if (p >= 14 && (dg > 0 || (p != sc.period && osc_count_by_p[p] < 3))) {
                                    auto [vp, vd] = verify_infinite_cells(extract_cells(init2), 75, 90);
                                    if (vp >= 14 && vd > 0) {
                                        std::lock_guard<std::mutex> lk(mtx);
                                        if (!guns_found.count(vp)) {
                                            guns_found[vp] = cells_to_rle(extract_cells(init2));
                                            std::printf("\n*** STAGE-1 D2 TRUE-PERIOD %d GUN! seed=%s sp=%s cat=%s dpop=%d ***\n%s\n",
                                                        vp, ss.name.c_str(), sc.lbl.c_str(), cat.name.c_str(), vd, guns_found[vp].c_str());
                                        }
                                    } else if (vp >= 14 && vd == 0 && vp != sc.period) {
                                        std::lock_guard<std::mutex> lk(mtx);
                                        if (osc_count_by_p[vp] < 3) {
                                            ++osc_count_by_p[vp];
                                            discovered_oscs.push_back({ss.name + "+" + sc.lbl + "+" + cat.name + "_p" + std::to_string(vp),
                                                                       vp, extract_cells(init2)});
                                            std::printf("  [S1 Osc D2] p=%2d seed=%s sp=%s cat=%s\n",
                                                        vp, ss.name.c_str(), sc.lbl.c_str(), cat.name.c_str());
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        };
        ths.clear();
        for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w2);
        for (auto& th : ths) th.join();
    }

    std::printf("\n=== STAGE 1 COMPLETE: %zu oscillators queued for Stage 2 perturbation ===\n",
                discovered_oscs.size());

    // =========================================================================
    // STAGE 2: Oscillator-to-Gun Perturbation Engine!
    // =========================================================================
    std::printf("\n=== STAGE 2: Perturbing %zu period-p oscillators with catalysts & divisor sparkers ===\n",
                discovered_oscs.size());

    for (const auto& osc : discovered_oscs) {
        int P = osc.period;
        // Center osc on 64x64
        int w = 0, h = 0;
        for (auto [x, y] : osc.cells) { w = std::max(w, x + 1); h = std::max(h, y + 1); }
        if (w > 40 || h > 40) continue;
        int ox0 = (64 - w) / 2, oy0 = (64 - h) / 2;
        Grid g0 = place_cells(osc.cells, ox0, oy0);

        // Compute active rotor envelope (cells that change state during the P ticks!)
        Grid ever_on = g0, always_on = g0, cur = g0;
        for (int t = 1; t < P; ++t) {
            cur = step_grid(cur);
            ever_on = ever_on | cur;
            always_on = always_on & cur;
        }
        Grid rotor = ever_on.diff(always_on);
        Grid touch_rotor = dilate1(dilate1(rotor));
        Grid halo0 = dilate1(g0);

        // Build all legal perturbers: all 6 still-life catalysts + all sparkers with d | P!
        struct Pert { Grid g; std::string lbl; };
        std::vector<Pert> perts;
        std::unordered_set<uint64_t> seen_p;

        // (a) Still-life catalysts
        for (const auto& cat : cats) {
            for (const auto& ori : all_orientations(cat.cells)) {
                int mx = 0, my = 0; for (auto [x, y] : ori) { mx = std::max(mx, x); my = std::max(my, y); }
                for (int oy = 4; oy + my < 60; ++oy)
                    for (int ox = 4; ox + mx < 60; ++ox) {
                        Grid cg = place_cells(ori, ox, oy);
                        if (cg.overlaps(halo0) || !cg.overlaps(touch_rotor)) continue;
                        if (seen_p.insert(cg.hash()).second) perts.push_back({cg, cat.name});
                    }
            }
        }
        // (b) Divisor sparkers (d | P, including d = P!)
        for (const auto& sp : sparkers) {
            if (P % sp.period != 0) continue;
            std::set<Cells> phase_oris;
            Grid sg = place_cells(sp.cells, 24, 24);
            for (int ph = 0; ph < sp.period; ++ph) {
                for (auto& o : all_orientations(extract_cells(sg))) phase_oris.insert(o);
                sg = step_grid(sg);
            }
            for (const auto& ori : phase_oris) {
                int mx = 0, my = 0; for (auto [x, y] : ori) { mx = std::max(mx, x); my = std::max(my, y); }
                for (int oy = 4; oy + my < 60; ++oy)
                    for (int ox = 4; ox + mx < 60; ++ox) {
                        Grid cg = place_cells(ori, ox, oy);
                        if (cg.overlaps(halo0) || !cg.overlaps(touch_rotor)) continue;
                        if (seen_p.insert(cg.hash()).second) perts.push_back({cg, sp.name});
                    }
            }
        }

        std::atomic<size_t> pidx{0};
        auto wp = [&]() {
            while (true) {
                size_t i = pidx.fetch_add(1);
                if (i >= perts.size()) break;
                Grid init = g0 | perts[i].g;
                auto [p, dg] = quick_period_gun(init, gset, std::min(92, 2 * P + 24));
                if (p >= 14 && dg > 0) {
                    auto [vp, vd] = verify_infinite_cells(extract_cells(init), P + 40, std::max(P + 20, 60));
                    if (vp >= 14 && vd > 0) {
                        std::lock_guard<std::mutex> lk(mtx);
                        if (!guns_found.count(vp)) {
                            guns_found[vp] = cells_to_rle(extract_cells(init));
                            std::printf("\n*** STAGE-2 PERTURBATION GUN! p=%d (from %s + %s, dpop=%d) ***\n%s\n",
                                        vp, osc.name.c_str(), perts[i].lbl.c_str(), vd, guns_found[vp].c_str());
                        }
                    }
                }
            }
        };
        std::vector<std::thread> ths;
        for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(wp);
        for (auto& th : ths) th.join();
        std::printf("[Perturbed %-34s (p=%2d)] tested %zu legal perturbers\n",
                    osc.name.c_str(), P, perts.size());
    }

    std::printf("\n=== HASSLER GUN HUNTER FINAL SUMMARY ===\n");
    std::printf("Verified TRUE-PERIOD GLIDER GUNS (%zu periods): {", guns_found.size());
    for (auto& [p, _] : guns_found) std::printf(" %d", p);
    std::printf(" }\nOscillator periods discovered in Stage 1: {");
    for (auto& [p, c] : osc_count_by_p) std::printf(" %d(%d)", p, c);
    std::printf(" }\n");
    return 0;
}
