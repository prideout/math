// CatForce Depth-1/2/3 Conduit Hunter + Exact C2 / C4 / D1 Multi-Signal
// Closed-Loop True-Period Glider Gun Assembler.
//
// Key mathematical insight:
//   Any conduit chain M : X -> X whose D4 linear part is a 180-deg rotation
//   (d4 = 2) satisfies M^2 = id in SE(2) for EVERY translation vector (dx, dy)!
//   Any chain whose linear part is a 90-deg rotation (d4 = 1 or 3) satisfies
//   M^4 = id in SE(2) for EVERY translation vector (dx, dy)!
//   Therefore:
//     - Placing 2 simultaneous signals (at 0 and M(0)) in a C2 loop of leg
//       time P gives a TRUE-PERIOD P glider gun (or 1 signal -> period 2P).
//     - Placing 4 simultaneous signals in a C4 loop of leg time P gives a
//       TRUE-PERIOD P glider gun (2 signals -> 2P, 1 signal -> 4P).
//
// Compile:
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/c2_c4_gun_assembler.cpp -o /tmp/c2_c4_guns

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <mutex>
#include <set>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_map>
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
        int c = 0;
        for (uint64_t v : r) c += __builtin_popcountll(v);
        return c;
    }
    inline bool empty() const {
        for (uint64_t v : r) if (v) return false;
        return true;
    }
    inline bool operator==(const Grid& o) const { return r == o.r; }
    inline bool operator!=(const Grid& o) const { return r != o.r; }
    inline bool overlaps(const Grid& o) const {
        for (int y = 0; y < 64; ++y) if (r[y] & o.r[y]) return true;
        return false;
    }
    inline bool contains(const Grid& o) const {
        for (int y = 0; y < 64; ++y) if ((r[y] & o.r[y]) != o.r[y]) return false;
        return true;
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
    int rot = d4 & 3;
    for (int r = 0; r < rot; ++r) { int tx = -y; y = x; x = tx; }
    return {x, y};
}

Cells transform_cells_raw(const Cells& c, int d4) {
    Cells out; out.reserve(c.size());
    for (auto [x, y] : c) out.push_back(transform_pt(x, y, d4));
    return out;
}
Cells transform_cells(const Cells& c, int d4) { return normalize_cells(transform_cells_raw(c, d4)); }

std::pair<int, int> transform_norm_offset(const Cells& c, int d4) {
    auto raw = transform_cells_raw(c, d4);
    int minx = 1e9, miny = 1e9;
    for (auto [x, y] : raw) { minx = std::min(minx, x); miny = std::min(miny, y); }
    return {-minx, -miny};
}

int compose_d4(int a, int b) {
    auto e1 = transform_pt(1, 0, a); e1 = transform_pt(e1.first, e1.second, b);
    auto e2 = transform_pt(0, 1, a); e2 = transform_pt(e2.first, e2.second, b);
    for (int c = 0; c < 8; ++c)
        if (transform_pt(1, 0, c) == e1 && transform_pt(0, 1, c) == e2) return c;
    return 0;
}

std::vector<Cells> all_orientations(const Cells& c) {
    std::set<Cells> uniq;
    for (int d4 = 0; d4 < 8; ++d4) uniq.insert(transform_cells(c, d4));
    return {uniq.begin(), uniq.end()};
}

Grid place_cells(const Cells& cells, int ox, int oy) {
    Grid g; for (auto [x, y] : cells) g.set(ox + x, oy + y); return g;
}

Cells extract_cells(const Grid& g, int* out_minx = nullptr, int* out_miny = nullptr) {
    Cells pts;
    int minx = 64, miny = 64;
    for (int y = 0; y < 64; ++y) {
        uint64_t v = g.r[y];
        while (v) {
            int x = __builtin_ctzll(v); v &= v - 1;
            pts.push_back({x, y});
            minx = std::min(minx, x); miny = std::min(miny, y);
        }
    }
    if (out_minx) *out_minx = minx;
    if (out_miny) *out_miny = miny;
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

// Rigorous infinite-plane gun verifier:
// Burns in `burnin` steps, checks exact core recurrence with period p in [1, max_p],
// and verifies 5 consecutive full periods with exact constant core and exact +dpop growth!
std::pair<int, int> verify_infinite_cells(const Cells& init_cells, int burnin = 120, int max_p = 150) {
    BigGrid bg;
    int minx = 1e9, maxx = -1e9, miny = 1e9, maxy = -1e9;
    for (auto [x, y] : init_cells) {
        bg.cells.insert({x, y});
        minx = std::min(minx, x); maxx = std::max(maxx, x);
        miny = std::min(miny, y); maxy = std::max(maxy, y);
    }
    if (bg.cells.empty()) return {0, 0};

    int bx0 = minx - 18, bx1 = maxx + 18, by0 = miny - 18, by1 = maxy + 18;
    auto crop = [&](const BigGrid& g) {
        std::vector<std::pair<int, int>> v;
        for (auto pt : g.cells)
            if (pt.first >= bx0 && pt.first <= bx1 && pt.second >= by0 && pt.second <= by1)
                v.push_back(pt);
        return v;
    };

    for (int t = 0; t < burnin; ++t) {
        bg.step();
        if (bg.cells.size() > 4000) return {0, 0};
    }
    auto ref_core = crop(bg);
    if (ref_core.empty()) return {0, 0};
    int pop0 = (int)bg.cells.size();

    int found_p = 0;
    for (int t = 1; t <= max_p; ++t) {
        bg.step();
        if (bg.cells.size() > 6000) return {0, 0};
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

int strip_gliders(Grid& g, const std::set<Cells>& gset, bool border_only = false, int margin = 12) {
    int cnt = 0;
    Grid rem = g;
    while (!rem.empty()) {
        int sy = 0;
        while (sy < 64 && !rem.r[sy]) ++sy;
        int sx = __builtin_ctzll(rem.r[sy]);
        Grid comp;
        comp.set(sx, sy);
        while (true) {
            Grid nxt = dilate1(comp) & rem;
            if (nxt == comp) break;
            comp = nxt;
        }
        for (int y = 0; y < 64; ++y) rem.r[y] &= ~comp.r[y];
        if (comp.popcount() != 5) continue;
        if (border_only && !comp.touches_margin(margin)) continue;
        Cells pts = extract_cells(comp);
        if (gset.count(pts)) {
            Grid rest = g ^ comp;
            if (!dilate1(dilate1(comp)).overlaps(rest)) {
                g = rest;
                ++cnt;
            }
        }
    }
    return cnt;
}

struct PhaseMatch { int obj_id; int phase_k; int d4; };
struct PlacedCat { Grid cells; Grid halo; std::string label; };

std::vector<PlacedCat> gen_catalyst_placements(
    const Grid& init_cells, const Grid& active_envelope, const std::vector<Pattern>& cat_lib) {
    Grid init_halo = dilate1(dilate1(init_cells));
    Grid touch_zone = dilate1(active_envelope);
    std::vector<PlacedCat> out;
    std::unordered_set<uint64_t> seen;
    for (const auto& pat : cat_lib) {
        for (const auto& ori : all_orientations(pat.cells)) {
            int maxx = 0, maxy = 0;
            for (auto [x, y] : ori) { maxx = std::max(maxx, x); maxy = std::max(maxy, y); }
            for (int oy = 5; oy + maxy < 59; ++oy) {
                for (int ox = 5; ox + maxx < 59; ++ox) {
                    Grid cg = place_cells(ori, ox, oy);
                    if (cg.overlaps(init_halo)) continue;
                    if (!cg.overlaps(touch_zone)) continue;
                    uint64_t h = cg.hash();
                    if (!seen.insert(h).second) continue;
                    out.push_back({cg, dilate1(cg), pat.name + "@" + std::to_string(ox) + "," + std::to_string(oy)});
                }
            }
        }
    }
    return out;
}

struct LocalRecov { bool ok = false; int first_hit = 0; int recovered_at = 0; };

LocalRecov check_local_recovery(const Grid& init, const Grid& cat, int max_hit = 32, int max_recov = 30) {
    Grid g = init;
    Grid chalo = dilate1(cat);
    bool hit = false;
    int t_hit = 0, clean_streak = 0;
    int max_t = max_hit + max_recov + 4;
    for (int t = 1; t <= max_t; ++t) {
        g = step_grid(g);
        if (g.empty() || g.touches_margin(2)) break;
        bool intact = g.contains(cat) && !(g.diff(cat).overlaps(chalo));
        if (!hit) {
            if (!intact) {
                if (t > max_hit) return {};
                hit = true; t_hit = t; clean_streak = 0;
            }
        } else {
            if (intact) {
                if (++clean_streak >= 3) {
                    int rec_t = t - 2;
                    if (rec_t - t_hit <= max_recov) return {true, t_hit, rec_t};
                    return {};
                }
            } else {
                clean_streak = 0;
                if (t - t_hit > max_recov) return {};
            }
        }
    }
    return {};
}

struct CleanConduit {
    int src_id;
    int dst_id;
    int transit_t;     // exact ticks from src phase 0 at (0,0) -> dst phase 0 at (dx,dy) with d4
    int recovery_t;
    int gliders;
    int dx, dy, d4;
    Cells cat_cells;   // relative to src at (0,0)
    std::string desc;
};

void scan_all_conduits(
    int src_id,
    const Grid& init,
    const Grid& cat_mask,
    const std::set<Cells>& gset,
    const std::map<Cells, PhaseMatch>& phase_table,
    const std::vector<Pattern>& active_lib,
    const std::string& desc,
    std::vector<CleanConduit>& out_conduits) {

    Grid g = init;
    Grid cat_halo = dilate1(cat_mask);
    bool ever_hit = false;
    int last_hit = 0, total_stripped = 0;
    std::set<std::tuple<int, int, int, int>> seen_dst;

    for (int t = 1; t <= 72; ++t) {
        g = step_grid(g);
        if (g.empty()) break;
        total_stripped += strip_gliders(g, gset, true, 10);
        if (g.touches_margin(2)) break;

        bool intact = g.contains(cat_mask) && !(g.diff(cat_mask).overlaps(cat_halo));
        if (!intact) { ever_hit = true; last_hit = t; }

        if (ever_hit && intact && t >= 6 && t <= 68) {
            Grid rem = g.diff(cat_mask);
            int gl = total_stripped + strip_gliders(rem, gset, false);
            int rp = rem.popcount();
            if (rp >= 5 && rp <= 18) {
                int mx = 0, my = 0;
                Cells pts = extract_cells(rem, &mx, &my);
                auto it = phase_table.find(pts);
                if (it != phase_table.end() && !rem.overlaps(cat_halo)) {
                    const PhaseMatch& pm = it->second;
                    int eff_t = t - pm.phase_k;
                    if (eff_t >= 6) {
                        Grid bg0 = place_cells(active_lib[pm.obj_id].cells, 30, 30);
                        Grid bgk = bg0;
                        for (int k = 0; k < pm.phase_k; ++k) bgk = step_grid(bgk);
                        Cells pk_raw;
                        for (int y = 0; y < 64; ++y) {
                            uint64_t v = bgk.r[y];
                            while (v) { int x = __builtin_ctzll(v); v &= v - 1; pk_raw.push_back({x - 30, y - 30}); }
                        }
                        auto [off0x, off0y] = transform_norm_offset(active_lib[pm.obj_id].cells, pm.d4);
                        auto [offkx, offky] = transform_norm_offset(pk_raw, pm.d4);
                        int dx = (mx - offkx + off0x) - 30;
                        int dy = (my - offky + off0y) - 30;
                        if (seen_dst.insert({pm.obj_id, dx, dy, pm.d4}).second) {
                            Cells rel_cats;
                            for (int y = 0; y < 64; ++y) {
                                uint64_t v = cat_mask.r[y];
                                while (v) { int x = __builtin_ctzll(v); v &= v - 1; rel_cats.push_back({x - 30, y - 30}); }
                            }
                            out_conduits.push_back({src_id, pm.obj_id, eff_t, last_hit + 1, gl,
                                                    dx, dy, pm.d4, rel_cats, desc});
                        }
                    }
                }
            }
        }
    }
}

int main() {
    auto gset = make_glider_set();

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
    };

    // Build phase table (phases 0..3 ONLY to keep offsets crisp!)
    std::map<Cells, PhaseMatch> phase_table;
    for (int id = 0; id < (int)active_lib.size(); ++id) {
        Grid g = place_cells(active_lib[id].cells, 30, 30);
        for (int k = 0; k < 4; ++k) {
            Cells base_k = extract_cells(g);
            for (int d4 = 0; d4 < 8; ++d4) {
                Cells tc = transform_cells(base_k, d4);
                if (!phase_table.count(tc)) phase_table[tc] = {id, k, d4};
            }
            g = step_grid(g);
        }
    }

    unsigned nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::vector<CleanConduit> all_conduits;
    std::mutex mtx;

    // Step 1: Discover conduits (Depth 1, 2, 3) with boat/tub included at Depth-2/3!
    for (int si = 0; si < (int)active_lib.size(); ++si) {
        const auto& seed = active_lib[si];
        Grid sgrid = place_cells(seed.cells, 30, 30);
        Grid env = sgrid, cur = sgrid;
        for (int t = 1; t <= 30; ++t) {
            cur = step_grid(cur);
            if (cur.touches_margin(4)) break;
            env = env | cur;
        }
        auto cands1 = gen_catalyst_placements(sgrid, env, cat_lib);
        struct Surv1 { PlacedCat pc; int rec_t; };
        std::vector<Surv1> surv1;
        std::atomic<size_t> idx1{0};

        auto w1 = [&]() {
            std::vector<Surv1> ls;
            std::vector<CleanConduit> lc;
            while (true) {
                size_t i = idx1.fetch_add(1);
                if (i >= cands1.size()) break;
                const auto& c1 = cands1[i];
                Grid init = sgrid | c1.cells;
                auto lr = check_local_recovery(init, c1.cells, 30, 30);
                if (!lr.ok) continue;
                ls.push_back({c1, lr.recovered_at});
                scan_all_conduits(si, init, c1.cells, gset, phase_table, active_lib, c1.label, lc);
            }
            std::lock_guard<std::mutex> lk(mtx);
            surv1.insert(surv1.end(), ls.begin(), ls.end());
            all_conduits.insert(all_conduits.end(), lc.begin(), lc.end());
        };
        std::vector<std::thread> ths;
        for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w1);
        for (auto& th : ths) th.join();
        std::sort(surv1.begin(), surv1.end(), [](auto& a, auto& b) { return a.rec_t < b.rec_t; });

        struct Surv2 { Grid cats; Grid halo; int max_rec; std::string lbl; };
        std::vector<Surv2> surv2;
        std::unordered_set<uint64_t> seen2;
        std::vector<Pattern> d2_cats(cat_lib.begin(), cat_lib.begin() + 4);
        size_t cap1 = std::min<size_t>(surv1.size(), 120);
        std::atomic<size_t> idx2{0};

        auto w2 = [&]() {
            std::vector<Surv2> ls2;
            std::vector<CleanConduit> lc2;
            while (true) {
                size_t i = idx2.fetch_add(1);
                if (i >= cap1) break;
                const auto& c1 = surv1[i].pc;
                Grid base = sgrid | c1.cells;
                Grid env2 = sgrid, cur2 = base;
                for (int t = 1; t <= 32; ++t) {
                    cur2 = step_grid(cur2);
                    if (cur2.touches_margin(4)) break;
                    env2 = env2 | cur2.diff(c1.cells);
                }
                auto cands2 = gen_catalyst_placements(base, env2, d2_cats);
                for (const auto& c2 : cands2) {
                    if (c2.cells.overlaps(c1.halo)) continue;
                    Grid init2 = base | c2.cells;
                    auto lr2 = check_local_recovery(init2, c2.cells, 32, 30);
                    if (!lr2.ok) continue;
                    Grid cmask = c1.cells | c2.cells;
                    uint64_t ch = cmask.hash();
                    { std::lock_guard<std::mutex> lk(mtx); if (!seen2.insert(ch).second) continue; }
                    scan_all_conduits(si, init2, cmask, gset, phase_table, active_lib,
                                      c1.label + " + " + c2.label, lc2);
                    auto lr1 = check_local_recovery(init2, c1.cells, 32, 30);
                    if (lr1.ok) {
                        ls2.push_back({cmask, dilate1(cmask), std::max(lr1.recovered_at, lr2.recovered_at),
                                       c1.label + " + " + c2.label});
                    }
                }
            }
            std::lock_guard<std::mutex> lk(mtx);
            surv2.insert(surv2.end(), ls2.begin(), ls2.end());
            all_conduits.insert(all_conduits.end(), lc2.begin(), lc2.end());
        };
        ths.clear();
        for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w2);
        for (auto& th : ths) th.join();
        std::sort(surv2.begin(), surv2.end(), [](auto& a, auto& b) { return a.max_rec < b.max_rec; });

        // Depth 3 on top 180 surv2 with block, eater1, boat (crucial for glider-emitting conduits!)
        size_t cap2 = std::min<size_t>(surv2.size(), 180);
        std::vector<Pattern> d3_cats = {cat_lib[0], cat_lib[1], cat_lib[3]}; // block, eater1, boat
        std::atomic<size_t> idx3{0};
        auto w3 = [&]() {
            std::vector<CleanConduit> lc3;
            while (true) {
                size_t i = idx3.fetch_add(1);
                if (i >= cap2) break;
                const auto& s2 = surv2[i];
                Grid base = sgrid | s2.cats;
                Grid env3 = sgrid, cur3 = base;
                for (int t = 1; t <= 34; ++t) {
                    cur3 = step_grid(cur3);
                    if (cur3.touches_margin(4)) break;
                    env3 = env3 | cur3.diff(s2.cats);
                }
                auto cands3 = gen_catalyst_placements(base, env3, d3_cats);
                for (const auto& c3 : cands3) {
                    if (c3.cells.overlaps(s2.halo)) continue;
                    Grid init3 = base | c3.cells;
                    auto lr3 = check_local_recovery(init3, c3.cells, 34, 30);
                    if (!lr3.ok) continue;
                    Grid cmask = s2.cats | c3.cells;
                    scan_all_conduits(si, init3, cmask, gset, phase_table, active_lib,
                                      s2.lbl + " + " + c3.label, lc3);
                }
            }
            std::lock_guard<std::mutex> lk(mtx);
            all_conduits.insert(all_conduits.end(), lc3.begin(), lc3.end());
        };
        ths.clear();
        for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w3);
        for (auto& th : ths) th.join();
        std::printf("[Seed %-9s] surv1=%zu surv2=%zu\n", seed.name.c_str(), surv1.size(), surv2.size());
    }

    // Deduplicate conduits: keep fastest recovery for each (src, dst, t, dx, dy, d4, gl)
    std::map<std::tuple<int,int,int,int,int,int,int>, CleanConduit> uniq;
    for (const auto& c : all_conduits) {
        auto key = std::make_tuple(c.src_id, c.dst_id, c.transit_t, c.dx, c.dy, c.d4, c.gliders);
        if (!uniq.count(key) || c.recovery_t < uniq[key].recovery_t) uniq[key] = c;
    }
    std::vector<CleanConduit> conduits;
    for (auto& [k, v] : uniq) conduits.push_back(v);

    int gl_cnt = 0;
    for (const auto& c : conduits) if (c.gliders > 0) ++gl_cnt;
    std::printf("\n=== UNIQUE CONDUITS: %zu (glider-emitting: %d) ===\n", conduits.size(), gl_cnt);
    for (size_t i = 0; i < conduits.size(); ++i) {
        const auto& c = conduits[i];
        if (c.gliders > 0) {
            std::printf("  *GLIDER* C%03zu: %-9s -> %-9s | t=%2d rec=%2d gl=%d d=(%3d,%3d) d4=%d | %s\n",
                        i, active_lib[c.src_id].name.c_str(), active_lib[c.dst_id].name.c_str(),
                        c.transit_t, c.recovery_t, c.gliders, c.dx, c.dy, c.d4, c.desc.c_str());
        }
    }

    // Exact leg placement helper
    auto place_leg = [&](const CleanConduit& c, int ax, int ay, int G,
                         int& next_ax, int& next_ay, int& next_G, Cells& out_cats) {
        auto [ox, oy] = transform_norm_offset(active_lib[c.src_id].cells, G);
        int sx = ax + ox, sy = ay + oy;
        out_cats.clear();
        for (auto [cx, cy] : c.cat_cells) {
            auto [rx, ry] = transform_pt(cx, cy, G);
            out_cats.push_back({rx + sx, ry + sy});
        }
        Cells dst_local = transform_cells(active_lib[c.dst_id].cells, c.d4);
        int dminx = 1e9, dminy = 1e9;
        for (auto [x, y] : dst_local) {
            auto [rx, ry] = transform_pt(x + c.dx, y + c.dy, G);
            dminx = std::min(dminx, rx + sx);
            dminy = std::min(dminy, ry + sy);
        }
        next_ax = dminx; next_ay = dminy; next_G = compose_d4(c.d4, G);
    };

    // Given a chain M : src -> src of legs with transit time P, max recovery R,
    // total gliders GL, and final transform (ax, ay, G):
    //   - If G == 0 && ax == 0 && ay == 0: 1-fold loop (period P)
    //   - If G == 2: 2-fold C2 loop! Test BOTH 2-signal (true period P!) AND 1-signal (period 2P)!
    //   - If G == 1 || G == 3: 4-fold C4 loop! Test 4-signal (true period P!), 2-signal (2P), 1-signal (4P)!
    //   - If G >= 4: check if M^2 closes to (0,0,0); if so, test 2-signal (P) and 1-signal (2P)!
    std::map<int, std::string> gun_rles;
    std::map<int, std::string> osc_rles;
    std::mutex res_mtx;

    auto try_close_chain = [&](const std::vector<int>& legs, int P, int maxR, int GL) {
        if (P < 14 || P > 140) return;
        int src = conduits[legs[0]].src_id;
        // Simulate placing 1 copy of the chain
        int ax = 0, ay = 0, G = 0;
        for (int li : legs) {
            int nax, nay, nG; Cells tmp;
            place_leg(conduits[li], ax, ay, G, nax, nay, nG, tmp);
            ax = nax; ay = nay; G = nG;
        }
        int mult = 0;
        if (G == 0 && ax == 0 && ay == 0) mult = 1;
        else if (G == 2) mult = 2;
        else if (G == 1 || G == 3) mult = 4;
        else if (G >= 4) {
            // Check M^2
            int ax2 = ax, ay2 = ay, G2 = G;
            for (int li : legs) {
                int nax, nay, nG; Cells tmp;
                place_leg(conduits[li], ax2, ay2, G2, nax, nay, nG, tmp);
                ax2 = nax; ay2 = nay; G2 = nG;
            }
            if (ax2 == 0 && ay2 == 0 && G2 == 0) mult = 2;
        }
        if (mult == 0) return;

        // Build all catalysts and signal start positions for the `mult` copies
        std::set<std::pair<int, int>> all_cats;
        std::vector<std::tuple<int, int, int>> sig_starts;
        int cx = 0, cy = 0, cG = 0;
        bool overlap_fail = false;
        std::vector<std::set<std::pair<int, int>>> copy_cats(mult);
        for (int m = 0; m < mult; ++m) {
            sig_starts.push_back({cx, cy, cG});
            for (int li : legs) {
                int nax, nay, nG; Cells lc;
                place_leg(conduits[li], cx, cy, cG, nax, nay, nG, lc);
                for (auto pt : lc) copy_cats[m].insert(pt);
                cx = nax; cy = nay; cG = nG;
            }
        }
        if (cx != 0 || cy != 0 || cG != 0) return; // safety check

        // Union all catalysts and check they form a valid still life (no colliding copies!)
        for (int m = 0; m < mult; ++m)
            for (auto pt : copy_cats[m]) all_cats.insert(pt);
        {
            BigGrid test_cat;
            test_cat.cells = all_cats;
            test_cat.step();
            if (test_cat.cells != all_cats) return; // catalysts interfered with each other
        }

        // Test multi-signal placements:
        //   - all `mult` signals -> target period P (requires P >= maxR)
        //   - 2 signals (if mult==4) -> target period 2P (requires 2P >= maxR)
        //   - 1 signal -> target period mult*P (requires mult*P >= maxR)
        std::vector<std::vector<int>> sig_subsets;
        if (P >= maxR) {
            std::vector<int> all_s;
            for (int m = 0; m < mult; ++m) all_s.push_back(m);
            sig_subsets.push_back(all_s);
        }
        if (mult == 4 && 2 * P >= maxR && 2 * P <= 140) sig_subsets.push_back({0, 2});
        if (mult > 1 && mult * P >= maxR && mult * P <= 140) sig_subsets.push_back({0});

        for (const auto& sub : sig_subsets) {
            int expected_p = (mult * P) / (int)sub.size();
            if (GL > 0 && gun_rles.count(expected_p)) continue;
            if (GL == 0 && (osc_rles.count(expected_p) || expected_p > 80)) continue;

            Cells init(all_cats.begin(), all_cats.end());
            std::set<std::pair<int, int>> occupied = all_cats;
            bool bad = false;
            for (int m : sub) {
                auto [sx, sy, sG] = sig_starts[m];
                Cells sc = transform_cells(active_lib[src].cells, sG);
                for (auto [x, y] : sc) {
                    std::pair<int, int> pt{sx + x, sy + y};
                    if (occupied.count(pt)) { bad = true; break; }
                    init.push_back(pt);
                    occupied.insert(pt);
                }
                if (bad) break;
            }
            if (bad) continue;

            auto [vp, vd] = verify_infinite_cells(init, expected_p + 40, expected_p + 20);
            if (vp >= 14 && vd > 0) {
                std::lock_guard<std::mutex> lk(res_mtx);
                if (!gun_rles.count(vp)) {
                    std::string rle = cells_to_rle(init);
                    gun_rles[vp] = rle;
                    std::printf("\n************************************************************\n");
                    std::printf("*** VERIFIED TRUE-PERIOD %d GLIDER GUN! (dpop=%d, mult=%d, sigs=%zu) ***\n",
                                vp, vd, mult, sub.size());
                    std::printf("Legs:");
                    for (int li : legs) {
                        std::printf(" [%s->%s t=%d gl=%d]",
                                    active_lib[conduits[li].src_id].name.c_str(),
                                    active_lib[conduits[li].dst_id].name.c_str(),
                                    conduits[li].transit_t, conduits[li].gliders);
                    }
                    std::printf("\n%s\n************************************************************\n", rle.c_str());
                }
            } else if (vp >= 14 && vd == 0 && GL == 0) {
                std::lock_guard<std::mutex> lk(res_mtx);
                if (!osc_rles.count(vp)) {
                    osc_rles[vp] = cells_to_rle(init);
                    std::printf("[Verified Pure-Catalyst Osc] p=%d (mult=%d, sigs=%zu)\n",
                                vp, mult, sub.size());
                }
            }
        }
    };

    // Enumerate ALL 1-leg, 2-leg, and 3-leg chains M : src -> src (prioritizing GL > 0 first!)
    std::printf("\n=== TESTING C2/C4/D1 MULTI-SIGNAL LOOPS (1, 2, 3 LEGS) ===\n");
    // Priority pass 1: chains containing at least one glider-emitting conduit!
    for (size_t i = 0; i < conduits.size(); ++i) {
        if (conduits[i].gliders > 0 && conduits[i].src_id == conduits[i].dst_id) {
            try_close_chain({(int)i}, conduits[i].transit_t, conduits[i].recovery_t, conduits[i].gliders);
        }
        for (size_t j = 0; j < conduits.size(); ++j) {
            if (conduits[i].dst_id != conduits[j].src_id) continue;
            int gl2 = conduits[i].gliders + conduits[j].gliders;
            int t2 = conduits[i].transit_t + conduits[j].transit_t;
            int r2 = std::max(conduits[i].recovery_t, conduits[j].recovery_t);
            if (gl2 > 0 && conduits[j].dst_id == conduits[i].src_id) {
                try_close_chain({(int)i, (int)j}, t2, r2, gl2);
            }
            if (t2 > 90) continue;
            for (size_t k = 0; k < conduits.size(); ++k) {
                if (conduits[j].dst_id != conduits[k].src_id) continue;
                if (conduits[k].dst_id != conduits[i].src_id) continue;
                int gl3 = gl2 + conduits[k].gliders;
                if (gl3 == 0) continue;
                int t3 = t2 + conduits[k].transit_t;
                int r3 = std::max(r2, conduits[k].recovery_t);
                try_close_chain({(int)i, (int)j, (int)k}, t3, r3, gl3);
            }
        }
    }

    // Priority pass 2: 4-leg chains containing a glider-emitting conduit (placed as leg 0)!
    std::vector<int> gl_indices;
    for (size_t i = 0; i < conduits.size(); ++i) if (conduits[i].gliders > 0) gl_indices.push_back((int)i);
    for (int i : gl_indices) {
        for (size_t j = 0; j < conduits.size(); ++j) {
            if (conduits[i].dst_id != conduits[j].src_id) continue;
            int t2 = conduits[i].transit_t + conduits[j].transit_t;
            if (t2 > 80) continue;
            for (size_t k = 0; k < conduits.size(); ++k) {
                if (conduits[j].dst_id != conduits[k].src_id) continue;
                int t3 = t2 + conduits[k].transit_t;
                if (t3 > 105) continue;
                for (size_t l = 0; l < conduits.size(); ++l) {
                    if (conduits[k].dst_id != conduits[l].src_id) continue;
                    if (conduits[l].dst_id != conduits[i].src_id) continue;
                    int t4 = t3 + conduits[l].transit_t;
                    if (t4 > 125) continue;
                    int r4 = std::max({conduits[i].recovery_t, conduits[j].recovery_t,
                                       conduits[k].recovery_t, conduits[l].recovery_t});
                    int gl4 = conduits[i].gliders + conduits[j].gliders +
                              conduits[k].gliders + conduits[l].gliders;
                    try_close_chain({i, (int)j, (int)k, (int)l}, t4, r4, gl4);
                }
            }
        }
    }

    // Pass 3: Also catalog pure-catalyst oscillators (1 and 2 legs) for low periods!
    for (size_t i = 0; i < conduits.size(); ++i) {
        if (conduits[i].src_id == conduits[i].dst_id) {
            try_close_chain({(int)i}, conduits[i].transit_t, conduits[i].recovery_t, 0);
        }
        for (size_t j = 0; j < conduits.size(); ++j) {
            if (conduits[i].dst_id != conduits[j].src_id) continue;
            if (conduits[j].dst_id != conduits[i].src_id) continue;
            try_close_chain({(int)i, (int)j}, conduits[i].transit_t + conduits[j].transit_t,
                            std::max(conduits[i].recovery_t, conduits[j].recovery_t), 0);
        }
    }

    std::printf("\n=== FINAL SUMMARY ===\n");
    std::printf("Verified TRUE-PERIOD GLIDER GUNS found (%zu periods): {", gun_rles.size());
    for (auto& [p, _] : gun_rles) std::printf(" %d", p);
    std::printf(" }\n");
    std::printf("Verified PURE-CATALYST OSCILLATORS found (%zu periods): {", osc_rles.size());
    for (auto& [p, _] : osc_rles) std::printf(" %d", p);
    std::printf(" }\n");
    return 0;
}
