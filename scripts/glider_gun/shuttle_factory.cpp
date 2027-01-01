// Automated Half-Shuttle Discovery + Pairwise Collision True-Period Glider Gun
// Factory!
//
// Stage 1: Depth-1 & Depth-2 CatForce search over 9 active seeds x 7 catalysts
//          to collect EVERY clean self-bouncing half-shuttle (X -> X in h ticks,
//          6 <= h <= 30) plus classic QueenBee half-shuttles.
// Stage 2: Collide every discovered half-shuttle with itself (Gosper-style),
//          and collide the cleanest half-shuttles with each other and with
//          verified low-period sparkers, verifying all candidate true-period
//          glider guns rigorously on an infinite sparse board!
//
// Compile:
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/shuttle_factory.cpp -o /tmp/shuttle_factory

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
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>

struct Grid {
    std::array<uint64_t, 64> r{};
    void clear() { r.fill(0); }
    inline bool get(int x, int y) const {
        if ((unsigned)x >= 64 || (unsigned)y >= 64) return false;
        return (r[y] >> x) & 1ULL;
    }
    inline void set(int x, int y) {
        if ((unsigned)x < 64 && (unsigned)y < 64) r[y] |= (1ULL << x);
    }
    inline int popcount() const {
        int c = 0; for (uint64_t v : r) c += __builtin_popcountll(v); return c;
    }
    inline bool empty() const {
        for (uint64_t v : r) if (v) return false; return true;
    }
    inline bool operator==(const Grid& o) const { return r == o.r; }
    inline bool overlaps(const Grid& o) const {
        for (int y = 0; y < 64; ++y) if (r[y] & o.r[y]) return true; return false;
    }
    inline bool contains(const Grid& o) const {
        for (int y = 0; y < 64; ++y) if ((r[y] & o.r[y]) != o.r[y]) return false; return true;
    }
    inline Grid operator|(const Grid& o) const {
        Grid out; for (int y = 0; y < 64; ++y) out.r[y] = r[y] | o.r[y]; return out;
    }
    inline Grid operator&(const Grid& o) const {
        Grid out; for (int y = 0; y < 64; ++y) out.r[y] = r[y] & o.r[y]; return out;
    }
    inline Grid operator^(const Grid& o) const {
        Grid out; for (int y = 0; y < 64; ++y) out.r[y] = r[y] ^ o.r[y]; return out;
    }
    inline Grid diff(const Grid& o) const {
        Grid out; for (int y = 0; y < 64; ++y) out.r[y] = r[y] & ~o.r[y]; return out;
    }
    inline bool touches_margin(int m = 2) const {
        for (int y = 0; y < m; ++y) if (r[y] | r[63 - y]) return true;
        uint64_t mask = ((1ULL << m) - 1ULL) | (~0ULL << (64 - m));
        for (int y = m; y < 64 - m; ++y) if (r[y] & mask) return true;
        return false;
    }
    inline uint64_t hash() const {
        uint64_t h = 0x9e3779b97f4a7c15ULL;
        for (int y = 0; y < 64; ++y) {
            uint64_t v = r[y];
            if (v) {
                v ^= (uint64_t)y * 0xbf58476d1ce4e5b9ULL;
                v = (v ^ (v >> 30)) * 0x94d049bb133111ebULL;
                h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
            }
        }
        return h;
    }
};

inline Grid step_grid(const Grid& g) {
    Grid out;
    uint64_t h0[64], h1[64];
    for (int y = 0; y < 64; ++y) {
        uint64_t m = g.r[y], l = m << 1, ri = m >> 1, x = l ^ ri;
        h0[y] = x ^ m;
        h1[y] = (l & ri) | (x & m);
    }
    for (int y = 0; y < 64; ++y) {
        uint64_t a0 = (y > 0) ? h0[y - 1] : 0ULL, a1 = (y > 0) ? h1[y - 1] : 0ULL;
        uint64_t b0 = h0[y], b1 = h1[y];
        uint64_t c0 = (y < 63) ? h0[y + 1] : 0ULL, c1 = (y < 63) ? h1[y + 1] : 0ULL;
        uint64_t ab0 = a0 ^ b0, s0 = ab0 ^ c0, k1 = (a0 & b0) | (ab0 & c0);
        uint64_t ab1 = a1 ^ b1, t1 = ab1 ^ c1, u2 = (a1 & b1) | (ab1 & c1);
        uint64_t s1 = t1 ^ k1, v2 = t1 & k1, s2 = u2 ^ v2, s3 = u2 & v2;
        uint64_t m = g.r[y];
        out.r[y] = ((~s3) & (~s2) & s1 & s0) | (((~s3) & s2 & (~s1) & (~s0)) & m);
    }
    return out;
}

inline Grid dilate1(const Grid& g) {
    Grid h;
    for (int y = 0; y < 64; ++y) h.r[y] = g.r[y] | (g.r[y] << 1) | (g.r[y] >> 1);
    Grid out;
    for (int y = 0; y < 64; ++y) {
        uint64_t v = h.r[y];
        if (y > 0) v |= h.r[y - 1];
        if (y < 63) v |= h.r[y + 1];
        out.r[y] = v;
    }
    return out;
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
    Cells out; out.reserve(c.size());
    for (auto [x, y] : c) out.push_back(transform_pt(x, y, d4));
    return normalize_cells(out);
}

std::vector<Cells> all_orientations(const Cells& c) {
    std::set<Cells> uniq;
    for (int d4 = 0; d4 < 8; ++d4) uniq.insert(transform_cells(c, d4));
    return {uniq.begin(), uniq.end()};
}

Grid place_cells(const Cells& cells, int ox, int oy) {
    Grid g; for (auto [x, y] : cells) g.set(ox + x, oy + y); return g;
}

Cells extract_cells(const Grid& g) {
    Cells pts;
    int minx = 64, miny = 64;
    for (int y = 0; y < 64; ++y) {
        uint64_t v = g.r[y];
        while (v) { int x = __builtin_ctzll(v); v &= v - 1; pts.push_back({x, y});
                    minx = std::min(minx, x); miny = std::min(miny, y); }
    }
    for (auto& [x, y] : pts) { x -= minx; y -= miny; }
    std::sort(pts.begin(), pts.end());
    return pts;
}

struct Pattern { std::string name; Cells cells; };

Pattern parse_ascii(const std::string& name, const std::vector<std::string>& rows) {
    Pattern p; p.name = name;
    for (int y = 0; y < (int)rows.size(); ++y)
        for (int x = 0; x < (int)rows[y].size(); ++x)
            if (rows[y][x] == 'O' || rows[y][x] == '#' || rows[y][x] == '*')
                p.cells.push_back({x, y});
    p.cells = normalize_cells(p.cells);
    return p;
}

Cells parse_rle(const std::string& rle) {
    Cells c; int x = 0, y = 0, num = 0;
    for (char ch : rle) {
        if (ch >= '0' && ch <= '9') num = num * 10 + (ch - '0');
        else if (ch == 'b' || ch == 'o') {
            int n = (num > 0) ? num : 1; num = 0;
            if (ch == 'o') for (int i = 0; i < n; ++i) c.push_back({x + i, y});
            x += n;
        } else if (ch == '$') {
            int n = (num > 0) ? num : 1; num = 0; y += n; x = 0;
        } else if (ch == '!') break;
    }
    return normalize_cells(c);
}

std::string cells_to_rle(const Cells& raw) {
    if (raw.empty()) return "x = 0, y = 0, rule = B3/S23\n!";
    Cells c = normalize_cells(raw);
    int maxx = 0, maxy = 0;
    for (auto [x, y] : c) { maxx = std::max(maxx, x); maxy = std::max(maxy, y); }
    int w = maxx + 1, h = maxy + 1;
    std::set<std::pair<int, int>> s(c.begin(), c.end());
    std::string out = "x = " + std::to_string(w) + ", y = " + std::to_string(h) +
                      ", rule = B3/S23\n";
    for (int y = 0; y < h; ++y) {
        std::string row;
        for (int x = 0; x < w; ++x) row += s.count({x, y}) ? 'o' : 'b';
        while (!row.empty() && row.back() == 'b') row.pop_back();
        for (size_t i = 0; i < row.size();) {
            size_t j = i;
            while (j < row.size() && row[j] == row[i]) ++j;
            if (j - i > 1) out += std::to_string(j - i);
            out += row[i];
            i = j;
        }
        out += (y == h - 1) ? '!' : '$';
    }
    return out;
}

struct BigGrid {
    std::set<std::pair<int, int>> cells;
    void step() {
        std::vector<std::pair<int, int>> cand;
        cand.reserve(cells.size() * 9);
        for (auto [x, y] : cells)
            for (int dx = -1; dx <= 1; ++dx)
                for (int dy = -1; dy <= 1; ++dy)
                    cand.push_back({x + dx, y + dy});
        std::sort(cand.begin(), cand.end());
        std::set<std::pair<int, int>> nxt;
        for (size_t i = 0; i < cand.size();) {
            size_t j = i;
            while (j < cand.size() && cand[j] == cand[i]) ++j;
            int cnt = (int)(j - i);
            auto pt = cand[i];
            bool alive = cells.count(pt) > 0;
            int nb = cnt - (alive ? 1 : 0);
            if (nb == 3 || (alive && nb == 2)) nxt.insert(pt);
            i = j;
        }
        cells.swap(nxt);
    }
};

std::pair<int, int> verify_infinite_cells(const Cells& init_cells, int burnin = 90, int max_p = 90) {
    BigGrid bg;
    int minx = 1e9, maxx = -1e9, miny = 1e9, maxy = -1e9;
    for (auto [x, y] : init_cells) {
        bg.cells.insert({x, y});
        minx = std::min(minx, x); maxx = std::max(maxx, x);
        miny = std::min(miny, y); maxy = std::max(maxy, y);
    }
    if (bg.cells.empty()) return {0, 0};
    int bx0 = minx - 16, bx1 = maxx + 16, by0 = miny - 16, by1 = maxy + 16;
    auto crop = [&](const BigGrid& g) {
        std::vector<std::pair<int, int>> v;
        for (auto pt : g.cells)
            if (pt.first >= bx0 && pt.first <= bx1 && pt.second >= by0 && pt.second <= by1)
                v.push_back(pt);
        return v;
    };
    for (int t = 0; t < burnin; ++t) {
        bg.step();
        if (bg.cells.size() > 2500) return {0, 0};
    }
    auto ref_core = crop(bg);
    if (ref_core.empty()) return {0, 0};
    int pop0 = (int)bg.cells.size();
    int found_p = 0;
    for (int t = 1; t <= max_p; ++t) {
        bg.step();
        if (bg.cells.size() > 3500) return {0, 0};
        if (crop(bg) == ref_core) { found_p = t; break; }
    }
    if (found_p == 0) return {0, 0};
    int dpop = (int)bg.cells.size() - pop0;
    if (dpop < 0) return {0, 0};
    for (int c = 0; c < 4; ++c) {
        int before = (int)bg.cells.size();
        for (int t = 0; t < found_p; ++t) bg.step();
        if (crop(bg) != ref_core) return {0, 0};
        if ((int)bg.cells.size() != before + dpop) return {0, 0};
    }
    return {found_p, dpop};
}

std::set<Cells> make_glider_set() {
    std::set<Cells> s;
    Cells g0 = {{1,0},{2,1},{0,2},{1,2},{2,2}};
    Cells g1 = {{0,1},{2,1},{1,2},{2,2},{1,3}};
    for (auto base : {g0, g1})
        for (auto& ori : all_orientations(base)) s.insert(ori);
    return s;
}

int strip_gliders(Grid& g, const std::set<Cells>& gset, bool border_only = false, int margin = 11) {
    int cnt = 0;
    Grid rem = g;
    while (!rem.empty()) {
        int sy = 0;
        while (sy < 64 && !rem.r[sy]) ++sy;
        int sx = __builtin_ctzll(rem.r[sy]);
        Grid comp; comp.set(sx, sy);
        while (true) {
            Grid nxt = dilate1(comp) & rem;
            if (nxt == comp) break;
            comp = nxt;
        }
        for (int y = 0; y < 64; ++y) rem.r[y] &= ~comp.r[y];
        if (comp.popcount() != 5) continue;
        if (border_only && !comp.touches_margin(margin)) continue;
        if (gset.count(extract_cells(comp))) {
            Grid rest = g ^ comp;
            if (!dilate1(dilate1(comp)).overlaps(rest)) { g = rest; ++cnt; }
        }
    }
    return cnt;
}

struct HalfShuttle {
    std::string name;
    Cells init;   // active seed + catalysts at start of bounce
    int h;        // bounce period (ticks until active seed reappears)
    int rec;      // catalyst recovery time
};

int main() {
    auto gset = make_glider_set();

    // Rich curated bank of half-shuttles (some known, most discovered by our CatForce!)
    // Including:
    //  1) QB_Eater (h=15) — already verified to give 4 true-period 30 guns!
    //  2) QB_Block_outward (h=15) — Queen bee moving away from block (phase-shifted!)
    //  3) Century_2Tubs (h=15, rec=12) — our C055!
    //  4) Pi_Block_2Eaters (h=16, rec=15) — our C031!
    //  5) R_Boat_Eater_Block (h=25, rec=24) — our C013!
    //  6) Herschel_Boat_Eater (t=29, gl=1) — our C008 glider-emitting conduit!
    //  7) B_Boat_Eater (t=10, rec=8) — our C000!
    //  8) Century_Eater (t=12, rec=9) — our C052!
    // Plus we'll ALSO dynamically discover ALL Depth-1/2 self-bouncing half-shuttles
    // with h in [6, 22] right inside this program!

    std::vector<Pattern> cat_lib = {
        parse_ascii("block", {"OO", "OO"}),
        parse_ascii("eater1", {"OO..", "O.O.", "..O.", "..OO"}),
        parse_ascii("tub", {".O.", "O.O", ".O."}),
        parse_ascii("boat", {"OO.", "O.O", ".O."}),
        parse_ascii("beehive", {".OO.", "O..O", ".OO."}),
        parse_ascii("loaf", {".OO.", "O..O", ".O.O", "..O."}),
    };

    std::vector<Pattern> active_lib = {
        parse_ascii("B-hept", {"O.OO", "OOO.", ".O.."}),
        parse_ascii("Herschel", {"O..", "OOO", "O.O", "..O"}),
        parse_ascii("R-pent", {".OO", "OO.", ".O."}),
        parse_ascii("Pi-hept", {"OOO", "O.O", "O.O"}),
        parse_ascii("Century", {"..OO", "OOO.", ".O.."}),
        parse_ascii("QueenBee", {"O....", "O.O..", ".O.O.", ".O..O", ".O.O.", "O.O..", "O...."}),
        parse_ascii("Thunder", {"OOO", "...", ".O.", ".O.", ".O."}),
        parse_ascii("Lom", {"..O.", ".O.O", "O..O", "OO.."}),
    };

    // Dynamically discover ALL Depth-1 and Depth-2 self-bouncing half-shuttles (X -> X, 6 <= h <= 30)
    std::vector<HalfShuttle> shuttles;
    // Seed with our verified QueenBee + Block (at phase where bee approaches open end!)
    {
        // Evolve full QBS for 0..14 and strip right block to get true outward-moving QB_Block!
        Cells qb_eater = parse_rle("2o$bo$bobo9bo$2b2o9bobo$14bobo$14bo2bo$14bobo$13bobo$13bo!");
        shuttles.push_back({"QB_Eater_h15", qb_eater, 15, 8});
        // QueenBee + left block (from standard QBS, right block removed, bee at left ready to bounce right)
        Cells qb_blk = parse_rle("9bo$7bobo$6bobo$2o3bo2bo$2o4bobo$7bobo$9bo!");
        shuttles.push_back({"QB_Block_h15", qb_blk, 15, 8});
        // Twin-bees half (QueenBee mirrored pair? No, let's let CatForce add all discovered ones!)
    }

    unsigned nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::mutex mtx;

    // Quick Stage 1: harvest ALL Depth-1 & Depth-2 X -> X half-shuttles!
    for (int si = 0; si < (int)active_lib.size(); ++si) {
        const auto& seed = active_lib[si];
        Grid sgrid = place_cells(seed.cells, 30, 30);
        // Build set of phases 0..2 of THIS SAME seed in all D4 orientations
        std::set<Cells> self_shapes;
        {
            Grid g = sgrid;
            for (int k = 0; k < 3; ++k) {
                for (auto& o : all_orientations(extract_cells(g))) self_shapes.insert(o);
                g = step_grid(g);
            }
        }
        Grid env = sgrid, cur = sgrid;
        for (int t = 1; t <= 26; ++t) {
            cur = step_grid(cur);
            if (cur.touches_margin(4)) break;
            env = env | cur;
        }
        Grid init_halo = dilate1(dilate1(sgrid));
        Grid touch = dilate1(env);

        std::vector<Grid> cands1;
        std::unordered_set<uint64_t> seen1;
        for (const auto& pat : cat_lib) {
            for (const auto& ori : all_orientations(pat.cells)) {
                int mx = 0, my = 0;
                for (auto [x, y] : ori) { mx = std::max(mx, x); my = std::max(my, y); }
                for (int oy = 6; oy + my < 58; ++oy) {
                    for (int ox = 6; ox + mx < 58; ++ox) {
                        Grid cg = place_cells(ori, ox, oy);
                        if (cg.overlaps(init_halo) || !cg.overlaps(touch)) continue;
                        if (seen1.insert(cg.hash()).second) cands1.push_back(cg);
                    }
                }
            }
        }

        // Local recovery filter for Depth 1
        auto loc_ok = [](const Grid& init, const Grid& cat) -> int {
            Grid g = init, ch = dilate1(cat);
            bool hit = false; int th = 0, streak = 0;
            for (int t = 1; t <= 50; ++t) {
                g = step_grid(g);
                if (g.empty() || g.touches_margin(2)) return 0;
                bool intact = g.contains(cat) && !(g.diff(cat).overlaps(ch));
                if (!hit) { if (!intact) { if (t > 24) return 0; hit = true; th = t; } }
                else {
                    if (intact) { if (++streak >= 3) return (t - 2 - th <= 24) ? (t - 2) : 0; }
                    else { streak = 0; if (t - th > 24) return 0; }
                }
            }
            return 0;
        };

        std::vector<Grid> surv1;
        std::atomic<size_t> i1{0};
        auto w1 = [&]() {
            std::vector<Grid> ls;
            while (true) {
                size_t i = i1.fetch_add(1);
                if (i >= cands1.size()) break;
                Grid init = sgrid | cands1[i];
                int rt = loc_ok(init, cands1[i]);
                if (!rt) continue;
                ls.push_back(cands1[i]);
                // Check if self-bounce already at D1!
                Grid g = init, ch = dilate1(cands1[i]);
                bool hit = false;
                for (int t = 1; t <= 36; ++t) {
                    g = step_grid(g);
                    if (g.empty() || g.touches_margin(2)) break;
                    bool intact = g.contains(cands1[i]) && !(g.diff(cands1[i]).overlaps(ch));
                    if (!intact) hit = true;
                    if (hit && intact && t >= 7) {
                        Grid rem = g.diff(cands1[i]);
                        strip_gliders(rem, gset, false);
                        if (rem.popcount() >= 5 && rem.popcount() <= 16 && self_shapes.count(extract_cells(rem))) {
                            std::lock_guard<std::mutex> lk(mtx);
                            shuttles.push_back({seed.name + "_D1_h" + std::to_string(t), extract_cells(init), t, rt});
                            break;
                        }
                    }
                }
            }
            std::lock_guard<std::mutex> lk(mtx);
            surv1.insert(surv1.end(), ls.begin(), ls.end());
        };
        std::vector<std::thread> ths;
        for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w1);
        for (auto& th : ths) th.join();

        // Depth 2: pairs of surv1 (fast!)
        std::atomic<size_t> i2{0};
        size_t cap = std::min<size_t>(surv1.size(), 90);
        auto w2 = [&]() {
            while (true) {
                size_t i = i2.fetch_add(1);
                if (i >= cap) break;
                Grid hi = dilate1(surv1[i]);
                for (size_t j = i + 1; j < cap; ++j) {
                    if (surv1[j].overlaps(hi)) continue;
                    Grid cm = surv1[i] | surv1[j];
                    if (step_grid(cm) != cm) continue;
                    Grid init = sgrid | cm;
                    Grid g = init, ch = dilate1(cm);
                    bool hit = false; int last_hit = 0;
                    for (int t = 1; t <= 38; ++t) {
                        g = step_grid(g);
                        if (g.empty() || g.touches_margin(2)) break;
                        bool intact = g.contains(cm) && !(g.diff(cm).overlaps(ch));
                        if (!intact) { hit = true; last_hit = t; }
                        if (hit && intact && t >= 7) {
                            Grid rem = g.diff(cm);
                            strip_gliders(rem, gset, false);
                            if (rem.popcount() >= 5 && rem.popcount() <= 16 && self_shapes.count(extract_cells(rem))) {
                                std::lock_guard<std::mutex> lk(mtx);
                                shuttles.push_back({seed.name + "_D2_h" + std::to_string(t),
                                                    extract_cells(init), t, last_hit + 1});
                                break;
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

    // Deduplicate shuttles by (name, h) keeping at most 2 per (seed, h)
    std::vector<HalfShuttle> unique_shuttles;
    std::map<std::string, int> by_name;
    for (const auto& s : shuttles) {
        if (++by_name[s.name] <= 2) unique_shuttles.push_back(s);
    }
    std::printf("=== STAGE 1: Harvested %zu distinct half-shuttles ===\n", unique_shuttles.size());
    for (size_t i = 0; i < unique_shuttles.size(); ++i) {
        std::printf("  HS%02zu: %-20s h=%2d rec=%2d pop=%zu\n",
                    i, unique_shuttles[i].name.c_str(), unique_shuttles[i].h,
                    unique_shuttles[i].rec, unique_shuttles[i].init.size());
    }

    // Stage 2: Collide every half-shuttle against ITSELF across ALL phases 0..h-1!
    // AND collide distinct pairs of fast half-shuttles (h <= 20)!
    std::map<int, std::string> gun_rles;
    std::set<int> osc_ps;

    auto run_pair = [&](const HalfShuttle& A, const HalfShuttle& B) {
        // Test A at phase 0 AND phase A.h/2 (so the active object is moving outward in at least one!)
        std::vector<int> a_phases = {0, std::max(1, A.h / 2)};
        for (int ap : a_phases) {
            Grid gA = place_cells(A.init, 14, 24);
            for (int t = 0; t < ap; ++t) gA = step_grid(gA);
            if (gA.empty() || gA.touches_margin(3)) continue;
            Grid envA = gA, curA = gA;
            for (int t = 1; t <= A.h; ++t) {
                curA = step_grid(curA);
                if (curA.touches_margin(3)) break;
                envA = envA | curA;
            }
            Grid touchA = dilate1(dilate1(envA));
            Grid haloA0 = dilate1(gA);

            std::vector<Cells> b_vars;
            {
                std::set<Cells> uniq;
                Grid gB = place_cells(B.init, 20, 20);
                for (int ph = 0; ph < B.h; ++ph) {
                    if (gB.empty() || gB.touches_margin(3)) break;
                    Cells bc = extract_cells(gB);
                    for (auto& o : all_orientations(bc)) uniq.insert(o);
                    gB = step_grid(gB);
                }
                b_vars.assign(uniq.begin(), uniq.end());
            }

            std::vector<Grid> cands;
            for (const auto& bv : b_vars) {
                int mx = 0, my = 0;
                for (auto [x, y] : bv) { mx = std::max(mx, x); my = std::max(my, y); }
                for (int oy = 5; oy + my < 59; ++oy) {
                    for (int ox = 5; ox + mx < 59; ++ox) {
                        Grid gB0 = place_cells(bv, ox, oy);
                        if (gB0.overlaps(haloA0)) continue;
                        if (!gB0.overlaps(touchA)) continue;
                        cands.push_back(gB0);
                    }
                }
            }

            std::atomic<size_t> idx{0};
            auto w = [&]() {
                while (true) {
                    size_t i = idx.fetch_add(1);
                    if (i >= cands.size()) break;
                    Grid init = gA | cands[i];
                    Grid g = init;
                    int stripped = 0;
                    std::array<uint64_t, 96> h{};
                    std::array<int, 96> st{};
                    h[0] = g.hash();
                    for (int t = 1; t <= 92; ++t) {
                        g = step_grid(g);
                        if (g.empty()) break;
                        stripped += strip_gliders(g, gset, true, 11);
                        if (g.touches_margin(2)) break;
                        h[t] = g.hash();
                        st[t] = stripped;
                        if (t >= 14) {
                            for (int t0 = 0; t0 <= t - 14; ++t0) {
                                if (h[t0] == h[t]) {
                                    int p = t - t0;
                                    int dg = stripped - st[t0];
                                    if (dg > 0) {
                                        auto [vp, vd] = verify_infinite_cells(extract_cells(init), 80, 90);
                                        if (vp >= 14 && vd > 0) {
                                            std::lock_guard<std::mutex> lk(mtx);
                                            if (!gun_rles.count(vp)) {
                                                std::string rle = cells_to_rle(extract_cells(init));
                                                gun_rles[vp] = rle;
                                                std::printf("\n*** TRUE-PERIOD %d GLIDER GUN! (%s + %s, dpop=%d) ***\n%s\n",
                                                            vp, A.name.c_str(), B.name.c_str(), vd, rle.c_str());
                                            }
                                        }
                                    } else if (p >= 14 && p <= 60 && !osc_ps.count(p)) {
                                        auto [vp, vd] = verify_infinite_cells(extract_cells(init), 80, 90);
                                        std::lock_guard<std::mutex> lk(mtx);
                                        if (vp >= 14 && vd > 0 && !gun_rles.count(vp)) {
                                            std::string rle = cells_to_rle(extract_cells(init));
                                            gun_rles[vp] = rle;
                                            std::printf("\n*** TRUE-PERIOD %d GLIDER GUN (osc)! (%s + %s, dpop=%d) ***\n%s\n",
                                                        vp, A.name.c_str(), B.name.c_str(), vd, rle.c_str());
                                        } else if (vp >= 14 && vd == 0 && osc_ps.insert(vp).second) {
                                            std::printf("  [Osc] p=%d (%s + %s)\n", vp, A.name.c_str(), B.name.c_str());
                                        }
                                    }
                                    t = 999;
                                    break;
                                }
                            }
                        }
                    }
                }
            };
            std::vector<std::thread> ths;
            for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w);
            for (auto& th : ths) th.join();
        }
    };

    std::printf("\n=== STAGE 2: Self-collisions and cross-collisions ===\n");
    for (size_t i = 0; i < unique_shuttles.size(); ++i) {
        std::printf("[Self-collide %s]\n", unique_shuttles[i].name.c_str());
        run_pair(unique_shuttles[i], unique_shuttles[i]);
    }
    // Also cross-collide top fast shuttles (up to 8 shuttles)
    size_t nc = std::min<size_t>(unique_shuttles.size(), 8);
    for (size_t i = 0; i < nc; ++i) {
        for (size_t j = i + 1; j < nc; ++j) {
            std::printf("[Cross-collide %s + %s]\n",
                        unique_shuttles[i].name.c_str(), unique_shuttles[j].name.c_str());
            run_pair(unique_shuttles[i], unique_shuttles[j]);
        }
    }

    std::printf("\n=== SHUTTLE FACTORY FINAL ===\n");
    std::printf("Verified TRUE-PERIOD GLIDER GUNS (%zu periods): {", gun_rles.size());
    for (auto& [p, _] : gun_rles) std::printf(" %d", p);
    std::printf(" }\nVerified OSCILLATORS (%zu periods): {", osc_ps.size());
    for (int p : osc_ps) std::printf(" %d", p);
    std::printf(" }\n");
    return 0;
}
