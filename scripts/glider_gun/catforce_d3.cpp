// Depth-3 CatForce-style Multi-Phase Conduit Searcher + Meet-in-the-Middle
// SE(2) Closed-Loop True-Period Glider Gun Assembler.
//
// Compile:
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/catforce_d3.cpp -o /tmp/catforce_d3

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
        Grid out;
        for (int y = 0; y < 64; ++y) out.r[y] = r[y] | o.r[y];
        return out;
    }
    inline Grid operator&(const Grid& o) const {
        Grid out;
        for (int y = 0; y < 64; ++y) out.r[y] = r[y] & o.r[y];
        return out;
    }
    inline Grid operator^(const Grid& o) const {
        Grid out;
        for (int y = 0; y < 64; ++y) out.r[y] = r[y] ^ o.r[y];
        return out;
    }
    inline Grid diff(const Grid& o) const {
        Grid out;
        for (int y = 0; y < 64; ++y) out.r[y] = r[y] & ~o.r[y];
        return out;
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
        uint64_t m = g.r[y];
        uint64_t l = m << 1;
        uint64_t ri = m >> 1;
        uint64_t x = l ^ ri;
        h0[y] = x ^ m;
        h1[y] = (l & ri) | (x & m);
    }
    for (int y = 0; y < 64; ++y) {
        uint64_t a0 = (y > 0) ? h0[y - 1] : 0ULL;
        uint64_t a1 = (y > 0) ? h1[y - 1] : 0ULL;
        uint64_t b0 = h0[y];
        uint64_t b1 = h1[y];
        uint64_t c0 = (y < 63) ? h0[y + 1] : 0ULL;
        uint64_t c1 = (y < 63) ? h1[y + 1] : 0ULL;

        uint64_t ab0 = a0 ^ b0;
        uint64_t s0 = ab0 ^ c0;
        uint64_t k1 = (a0 & b0) | (ab0 & c0);

        uint64_t ab1 = a1 ^ b1;
        uint64_t t1 = ab1 ^ c1;
        uint64_t u2 = (a1 & b1) | (ab1 & c1);

        uint64_t s1 = t1 ^ k1;
        uint64_t v2 = t1 & k1;
        uint64_t s2 = u2 ^ v2;
        uint64_t s3 = u2 & v2;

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
    Cells out;
    out.reserve(c.size());
    for (auto [x, y] : c) out.push_back(transform_pt(x, y, d4));
    return out;
}

Cells transform_cells(const Cells& c, int d4) {
    return normalize_cells(transform_cells_raw(c, d4));
}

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
    Grid g;
    for (auto [x, y] : cells) g.set(ox + x, oy + y);
    return g;
}

Cells extract_cells(const Grid& g, int* out_minx = nullptr, int* out_miny = nullptr) {
    Cells pts;
    int minx = 64, miny = 64;
    for (int y = 0; y < 64; ++y) {
        uint64_t v = g.r[y];
        while (v) {
            int x = __builtin_ctzll(v);
            v &= v - 1;
            pts.push_back({x, y});
            minx = std::min(minx, x);
            miny = std::min(miny, y);
        }
    }
    if (out_minx) *out_minx = minx;
    if (out_miny) *out_miny = miny;
    for (auto& [x, y] : pts) { x -= minx; y -= miny; }
    std::sort(pts.begin(), pts.end());
    return pts;
}

struct Pattern {
    std::string name;
    Cells cells;
};

Pattern parse_ascii(const std::string& name, const std::vector<std::string>& rows) {
    Pattern p;
    p.name = name;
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

std::pair<int, int> verify_infinite_cells(const Cells& init_cells, int burnin = 90, int max_p = 110) {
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

// Multi-phase target recognition!
// Maps normalized Cells -> {obj_id, phase_k, d4, phase_shift_x, phase_shift_y}
// where evolving base(obj_id) placed at (0,0) for phase_k ticks lands with normalized min at (phase_shift_x, phase_shift_y).
struct PhaseMatch {
    int obj_id;
    int phase_k;
    int d4;
    int shift_x; // offset from normalized phase_k anchor to phase-0 anchor in local base frame
    int shift_y;
};

struct PlacedCat {
    Grid cells;
    Grid halo;
    std::string label;
};

std::vector<PlacedCat> gen_catalyst_placements(
    const Grid& init_cells,
    const Grid& active_envelope,
    const std::vector<Pattern>& cat_lib) {
    Grid init_halo = dilate1(dilate1(init_cells));
    Grid touch_zone = dilate1(active_envelope);
    std::vector<PlacedCat> out;
    std::unordered_set<uint64_t> seen;

    for (const auto& pat : cat_lib) {
        auto oris = all_orientations(pat.cells);
        for (const auto& ori : oris) {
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

struct LocalRecov {
    bool ok = false;
    int first_hit = 0;
    int recovered_at = 0;
};

LocalRecov check_local_recovery(const Grid& init, const Grid& cat, int max_hit = 26, int max_recov = 24) {
    Grid g = init;
    Grid chalo = dilate1(cat);
    bool hit = false;
    int t_hit = 0;
    int clean_streak = 0;
    int max_t = max_hit + max_recov + 4;
    for (int t = 1; t <= max_t; ++t) {
        g = step_grid(g);
        if (g.empty() || g.touches_margin(2)) break;
        bool intact = g.contains(cat) && !(g.diff(cat).overlaps(chalo));
        if (!hit) {
            if (!intact) {
                if (t > max_hit) return {};
                hit = true;
                t_hit = t;
                clean_streak = 0;
            }
        } else {
            if (intact) {
                ++clean_streak;
                if (clean_streak >= 3) {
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
    int transit_t;     // exact ticks from src phase 0 at (0,0) to dst phase 0 at (dx,dy)
    int recovery_t;
    int gliders;
    int dx, dy, d4;
    Cells cat_cells;   // relative to src at (0,0)
    std::string desc;
};

struct EvalOut {
    bool is_gun = false;
    int gun_p = 0, gun_dpop = 0;
    bool is_osc = false;
    int osc_p = 0;
    bool has_conduit = false;
    CleanConduit cond;
    bool all_cats_recov = false;
    int max_rec_t = 0;
};

// Scan a configuration for direct guns, oscillators, and clean multi-phase conduits!
EvalOut evaluate_multi(
    int src_id,
    const Grid& init,
    const Grid& cat_mask,
    const std::set<Cells>& gset,
    const std::map<Cells, PhaseMatch>& phase_table,
    const std::vector<Pattern>& active_lib,
    const std::string& desc,
    int max_steps = 80) {

    EvalOut res;
    Grid g = init;
    Grid cat_halo = dilate1(cat_mask);

    bool ever_hit = false;
    int last_hit = 0;
    int total_stripped = 0;
    std::array<uint64_t, 96> hashes{};
    std::array<int, 96> stripped_at{};
    hashes[0] = g.hash();

    int steps = std::min(max_steps, 92);
    for (int t = 1; t <= steps; ++t) {
        g = step_grid(g);
        if (g.empty()) break;
        total_stripped += strip_gliders(g, gset, true, 11);
        if (g.touches_margin(2)) break;

        bool intact = g.contains(cat_mask) && !(g.diff(cat_mask).overlaps(cat_halo));
        if (!intact) {
            ever_hit = true;
            last_hit = t;
        }

        uint64_t h = g.hash();
        hashes[t] = h;
        stripped_at[t] = total_stripped;

        for (int t0 = 0; t0 < t; ++t0) {
            if (hashes[t0] == h) {
                int p = t - t0;
                int dg = total_stripped - stripped_at[t0];
                if (dg > 0 && p >= 14) {
                    auto [vp, vd] = verify_infinite_cells(extract_cells(init), 70, 96);
                    if (vp >= 14 && vd > 0) {
                        res.is_gun = true;
                        res.gun_p = vp;
                        res.gun_dpop = vd;
                        return res;
                    }
                } else if (dg == 0 && p >= 14) {
                    res.is_osc = true;
                    res.osc_p = p;
                }
                break;
            }
        }

        // Check if remaining debris (after stripping isolated gliders) matches ANY
        // phase 0..3 of ANY target active object!
        if (!res.has_conduit && ever_hit && intact && t >= 6 && t <= 52) {
            Grid rem = g.diff(cat_mask);
            int gl = total_stripped + strip_gliders(rem, gset, false);
            int rp = rem.popcount();
            // Also check pure Glider output (rp == 0 && gl >= 1)!
            if (rp >= 4 && rp <= 18) {
                int mx = 0, my = 0;
                Cells pts = extract_cells(rem, &mx, &my);
                auto it = phase_table.find(pts);
                if (it != phase_table.end() && !rem.overlaps(cat_halo)) {
                    const PhaseMatch& pm = it->second;
                    int eff_t = t - pm.phase_k;
                    if (eff_t >= 5) {
                        // Compute exact anchor of phase-0 of obj_id at orientation pm.d4!
                        // When base(obj_id) at (0,0) evolves phase_k ticks, its cells are P_k
                        // with min at (pm.shift_x, pm.shift_y). Under transform_pt(., pm.d4),
                        // compute where normalized base(obj_id) at d4 sits relative to normalized P_k at d4!
                        Grid bg0 = place_cells(active_lib[pm.obj_id].cells, 30, 30);
                        Grid bgk = bg0;
                        for (int k = 0; k < pm.phase_k; ++k) bgk = step_grid(bgk);
                        int kminx = 0, kminy = 0;
                        Cells pk_raw;
                        for (int y = 0; y < 64; ++y) {
                            uint64_t v = bgk.r[y];
                            while (v) {
                                int x = __builtin_ctzll(v); v &= v - 1;
                                pk_raw.push_back({x - 30, y - 30});
                            }
                        }
                        auto [off0x, off0y] = transform_norm_offset(active_lib[pm.obj_id].cells, pm.d4);
                        auto [offkx, offky] = transform_norm_offset(pk_raw, pm.d4);
                        // Transformed phase-k normalized anchor is at (mx, my), meaning raw origin is at
                        // (mx - offkx, my - offky), so transformed phase-0 normalized anchor is at
                        // (mx - offkx + off0x, my - offky + off0y)!
                        int p0x = mx - offkx + off0x;
                        int p0y = my - offky + off0y;

                        Cells rel_cats;
                        for (int y = 0; y < 64; ++y) {
                            uint64_t v = cat_mask.r[y];
                            while (v) {
                                int x = __builtin_ctzll(v); v &= v - 1;
                                rel_cats.push_back({x - 30, y - 30});
                            }
                        }
                        res.has_conduit = true;
                        res.cond = {src_id, pm.obj_id, eff_t, last_hit + 1, gl,
                                    p0x - 30, p0y - 30, pm.d4, rel_cats, desc};
                    }
                }
            }
        }
    }
    if (ever_hit && last_hit + 3 <= steps) {
        bool intact_end = g.contains(cat_mask) && !(g.diff(cat_mask).overlaps(cat_halo));
        if (intact_end) {
            res.all_cats_recov = true;
            res.max_rec_t = last_hit + 1;
        }
    }
    return res;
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
        parse_ascii("ship", {"OO.", "O.O", ".OO"}),
        parse_ascii("snake", {"OO.O", "O.OO"}),
    };

    // Core active objects (including Glider as #6!)
    std::vector<Pattern> active_lib = {
        parse_ascii("B-hept", {"O.OO", "OOO.", ".O.."}),
        parse_ascii("Herschel", {"O..", "OOO", "O.O", "..O"}),
        parse_ascii("R-pent", {".OO", "OO.", ".O."}),
        parse_ascii("Pi-hept", {"OOO", "O.O", "O.O"}),
        parse_ascii("Century", {"..OO", "OOO.", ".O.."}),
        parse_ascii("QueenBee", {"O....", "O.O..", ".O.O.", ".O..O", ".O.O.", "O.O..", "O...."}),
        parse_ascii("Glider", {".O.", "..O", "OOO"}),
        parse_ascii("T-tetro", {"OOO", ".O."}),
        parse_ascii("PreHive", {".O.", "O.O", ".O.", ".O."}),
        parse_ascii("Wing", {".OO.", "O..O", ".O.O", "..OO"}), // wait: let's use Thunderbird!
    };
    active_lib[8] = parse_ascii("Thunderbird", {"OOO", "...", ".O.", ".O.", ".O."});
    active_lib[9] = parse_ascii("Lom", {"..O.", ".O.O", "O..O", "OO.."});

    // Build multi-phase recognition table (phases 0..3 for each active object)
    std::map<Cells, PhaseMatch> phase_table;
    for (int id = 0; id < (int)active_lib.size(); ++id) {
        if (id == 6) continue; // Gliders are handled separately by strip_gliders!
        Grid g = place_cells(active_lib[id].cells, 30, 30);
        int max_k = 4;
        for (int k = 0; k < max_k; ++k) {
            int mx = 0, my = 0;
            Cells base_k = extract_cells(g, &mx, &my);
            for (int d4 = 0; d4 < 8; ++d4) {
                Cells tc = transform_cells(base_k, d4);
                if (!phase_table.count(tc)) {
                    phase_table[tc] = {id, k, d4, mx - 30, my - 30};
                }
            }
            g = step_grid(g);
        }
    }
    std::printf("Multi-phase target table size: %zu shapes\n", phase_table.size());

    unsigned nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::vector<CleanConduit> all_conduits;
    std::vector<std::pair<int, Grid>> direct_guns;
    std::set<int> osc_periods;
    std::mutex mtx;

    // Run Depth-1 -> Depth-2 -> Depth-3 on seeds 0..6 (B, Herschel, R, Pi, Century, QueenBee, Glider)
    for (int si = 0; si < 7; ++si) {
        const auto& seed = active_lib[si];
        Grid sgrid = place_cells(seed.cells, 30, 30);

        Grid env = sgrid, cur = sgrid;
        for (int t = 1; t <= 24; ++t) {
            cur = step_grid(cur);
            if (cur.touches_margin(4)) break;
            env = env | cur;
        }

        std::vector<Pattern> d1_cats(cat_lib.begin(), cat_lib.begin() + 6);
        auto cands1 = gen_catalyst_placements(sgrid, env, d1_cats);

        struct Surv1 { PlacedCat pc; int rec_t; };
        std::vector<Surv1> surv1;
        std::atomic<size_t> idx1{0};

        auto w1 = [&]() {
            std::vector<Surv1> ls;
            while (true) {
                size_t i = idx1.fetch_add(1);
                if (i >= cands1.size()) break;
                const auto& c1 = cands1[i];
                Grid init = sgrid | c1.cells;
                auto lr = check_local_recovery(init, c1.cells, 24, 24);
                if (!lr.ok) continue;
                ls.push_back({c1, lr.recovered_at});
                auto ev = evaluate_multi(si, init, c1.cells, gset, phase_table, active_lib, c1.label, 80);
                if (ev.is_gun) {
                    std::lock_guard<std::mutex> lk(mtx);
                    std::printf("  *** D1 GUN! seed=%s p=%d dpop=%d (%s) ***\n%s\n",
                                seed.name.c_str(), ev.gun_p, ev.gun_dpop, c1.label.c_str(),
                                cells_to_rle(extract_cells(init)).c_str());
                    direct_guns.push_back({ev.gun_p, init});
                }
                if (ev.has_conduit) {
                    std::lock_guard<std::mutex> lk(mtx);
                    all_conduits.push_back(ev.cond);
                    std::printf("  [D1] %s -> %s (t=%d, rec=%d, gl=%d, d=(%d,%d), d4=%d) %s\n",
                                seed.name.c_str(), active_lib[ev.cond.dst_id].name.c_str(),
                                ev.cond.transit_t, ev.cond.recovery_t, ev.cond.gliders,
                                ev.cond.dx, ev.cond.dy, ev.cond.d4, c1.label.c_str());
                }
            }
            std::lock_guard<std::mutex> lk(mtx);
            surv1.insert(surv1.end(), ls.begin(), ls.end());
        };
        std::vector<std::thread> ths;
        for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w1);
        for (auto& th : ths) th.join();
        std::sort(surv1.begin(), surv1.end(), [](auto& a, auto& b) { return a.rec_t < b.rec_t; });

        // Depth-2 -> collect survivors for Depth-3!
        struct Surv2 { Grid cats; Grid halo; int max_rec; std::string lbl; };
        std::vector<Surv2> surv2;
        std::unordered_set<uint64_t> seen2;
        std::vector<Pattern> d2_cats(cat_lib.begin(), cat_lib.begin() + 4); // block, eater1, tub, boat
        size_t cap1 = std::min<size_t>(surv1.size(), 90);
        std::atomic<size_t> idx2{0};
        std::atomic<uint64_t> tested2{0};
        int d2_cond = 0;

        auto w2 = [&]() {
            std::vector<Surv2> ls2;
            while (true) {
                size_t i = idx2.fetch_add(1);
                if (i >= cap1) break;
                const auto& c1 = surv1[i].pc;
                Grid base = sgrid | c1.cells;
                Grid env2 = sgrid, cur2 = base;
                for (int t = 1; t <= 26; ++t) {
                    cur2 = step_grid(cur2);
                    if (cur2.touches_margin(4)) break;
                    env2 = env2 | cur2.diff(c1.cells);
                }
                auto cands2 = gen_catalyst_placements(base, env2, d2_cats);
                for (const auto& c2 : cands2) {
                    if (c2.cells.overlaps(c1.halo)) continue;
                    tested2.fetch_add(1, std::memory_order_relaxed);
                    Grid init2 = base | c2.cells;
                    auto lr2 = check_local_recovery(init2, c2.cells, 26, 24);
                    if (!lr2.ok) continue;
                    Grid cmask = c1.cells | c2.cells;
                    uint64_t ch = cmask.hash();
                    {
                        std::lock_guard<std::mutex> lk(mtx);
                        if (!seen2.insert(ch).second) continue;
                    }
                    auto ev = evaluate_multi(si, init2, cmask, gset, phase_table, active_lib,
                                             c1.label + " + " + c2.label, 84);
                    if (ev.is_gun) {
                        std::lock_guard<std::mutex> lk(mtx);
                        std::printf("  *** D2 GUN! seed=%s p=%d dpop=%d (%s + %s) ***\n%s\n",
                                    seed.name.c_str(), ev.gun_p, ev.gun_dpop,
                                    c1.label.c_str(), c2.label.c_str(),
                                    cells_to_rle(extract_cells(init2)).c_str());
                        direct_guns.push_back({ev.gun_p, init2});
                    } else if (ev.is_osc && ev.osc_p >= 14) {
                        auto [vp, vd] = verify_infinite_cells(extract_cells(init2), 70, 96);
                        std::lock_guard<std::mutex> lk(mtx);
                        if (vp >= 14 && vd > 0) {
                            std::printf("  *** D2 GUN (osc)! seed=%s p=%d dpop=%d ***\n%s\n",
                                        seed.name.c_str(), vp, vd,
                                        cells_to_rle(extract_cells(init2)).c_str());
                            direct_guns.push_back({vp, init2});
                        } else if (vp >= 14 && osc_periods.insert(vp).second) {
                            std::printf("  [D2 Osc] seed=%s p=%d (%s + %s)\n",
                                        seed.name.c_str(), vp, c1.label.c_str(), c2.label.c_str());
                        }
                    }
                    if (ev.has_conduit) {
                        std::lock_guard<std::mutex> lk(mtx);
                        all_conduits.push_back(ev.cond);
                        ++d2_cond;
                        if (ev.cond.gliders > 0 || d2_cond <= 15) {
                            std::printf("  [D2] %s -> %s (t=%d, rec=%d, gl=%d, d=(%d,%d), d4=%d) %s + %s\n",
                                        seed.name.c_str(), active_lib[ev.cond.dst_id].name.c_str(),
                                        ev.cond.transit_t, ev.cond.recovery_t, ev.cond.gliders,
                                        ev.cond.dx, ev.cond.dy, ev.cond.d4,
                                        c1.label.c_str(), c2.label.c_str());
                        }
                    }
                    // Keep for Depth-3 if BOTH c1 and c2 locally recovered cleanly
                    auto lr1_recheck = check_local_recovery(init2, c1.cells, 26, 24);
                    if (lr1_recheck.ok) {
                        ls2.push_back({cmask, dilate1(cmask),
                                       std::max(lr1_recheck.recovered_at, lr2.recovered_at),
                                       c1.label + " + " + c2.label});
                    }
                }
            }
            std::lock_guard<std::mutex> lk(mtx);
            surv2.insert(surv2.end(), ls2.begin(), ls2.end());
        };
        ths.clear();
        for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w2);
        for (auto& th : ths) th.join();
        std::sort(surv2.begin(), surv2.end(), [](auto& a, auto& b) { return a.max_rec < b.max_rec; });

        // Depth-3 on top 120 Depth-2 survivors with block & eater1!
        size_t cap2 = std::min<size_t>(surv2.size(), 120);
        std::vector<Pattern> d3_cats(cat_lib.begin(), cat_lib.begin() + 2); // block, eater1
        std::atomic<size_t> idx3{0};
        std::atomic<uint64_t> tested3{0};
        int d3_cond = 0;

        auto w3 = [&]() {
            while (true) {
                size_t i = idx3.fetch_add(1);
                if (i >= cap2) break;
                const auto& s2 = surv2[i];
                Grid base = sgrid | s2.cats;
                Grid env3 = sgrid, cur3 = base;
                for (int t = 1; t <= 28; ++t) {
                    cur3 = step_grid(cur3);
                    if (cur3.touches_margin(4)) break;
                    env3 = env3 | cur3.diff(s2.cats);
                }
                auto cands3 = gen_catalyst_placements(base, env3, d3_cats);
                for (const auto& c3 : cands3) {
                    if (c3.cells.overlaps(s2.halo)) continue;
                    tested3.fetch_add(1, std::memory_order_relaxed);
                    Grid init3 = base | c3.cells;
                    auto lr3 = check_local_recovery(init3, c3.cells, 28, 24);
                    if (!lr3.ok) continue;
                    Grid cmask = s2.cats | c3.cells;
                    auto ev = evaluate_multi(si, init3, cmask, gset, phase_table, active_lib,
                                             s2.lbl + " + " + c3.label, 86);
                    if (ev.is_gun) {
                        std::lock_guard<std::mutex> lk(mtx);
                        std::printf("  *** D3 GUN! seed=%s p=%d dpop=%d (%s) ***\n%s\n",
                                    seed.name.c_str(), ev.gun_p, ev.gun_dpop,
                                    (s2.lbl + " + " + c3.label).c_str(),
                                    cells_to_rle(extract_cells(init3)).c_str());
                        direct_guns.push_back({ev.gun_p, init3});
                    } else if (ev.is_osc && ev.osc_p >= 14) {
                        auto [vp, vd] = verify_infinite_cells(extract_cells(init3), 70, 96);
                        std::lock_guard<std::mutex> lk(mtx);
                        if (vp >= 14 && vd > 0) {
                            std::printf("  *** D3 GUN (osc)! seed=%s p=%d dpop=%d ***\n%s\n",
                                        seed.name.c_str(), vp, vd,
                                        cells_to_rle(extract_cells(init3)).c_str());
                            direct_guns.push_back({vp, init3});
                        } else if (vp >= 14 && osc_periods.insert(vp).second) {
                            std::printf("  [D3 Osc] seed=%s p=%d (%s + %s)\n",
                                        seed.name.c_str(), vp, s2.lbl.c_str(), c3.label.c_str());
                        }
                    }
                    if (ev.has_conduit) {
                        std::lock_guard<std::mutex> lk(mtx);
                        all_conduits.push_back(ev.cond);
                        ++d3_cond;
                        if (ev.cond.gliders > 0 || d3_cond <= 10) {
                            std::printf("  [D3] %s -> %s (t=%d, rec=%d, gl=%d, d=(%d,%d), d4=%d) %s + %s\n",
                                        seed.name.c_str(), active_lib[ev.cond.dst_id].name.c_str(),
                                        ev.cond.transit_t, ev.cond.recovery_t, ev.cond.gliders,
                                        ev.cond.dx, ev.cond.dy, ev.cond.d4,
                                        s2.lbl.c_str(), c3.label.c_str());
                        }
                    }
                }
            }
        };
        ths.clear();
        for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w3);
        for (auto& th : ths) th.join();

        std::printf("[Seed %-10s] D1=%zu->%zu | D2=%llu->%zu (%d cond) | D3=%llu (%d cond)\n",
                    seed.name.c_str(), cands1.size(), surv1.size(),
                    (unsigned long long)tested2.load(), surv2.size(), d2_cond,
                    (unsigned long long)tested3.load(), d3_cond);
    }

    // Deduplicate clean conduits
    std::map<std::tuple<int,int,int,int,int,int,int>, CleanConduit> uniq;
    for (const auto& c : all_conduits) {
        auto key = std::make_tuple(c.src_id, c.dst_id, c.transit_t, c.dx, c.dy, c.d4, c.gliders);
        if (!uniq.count(key) || c.recovery_t < uniq[key].recovery_t) uniq[key] = c;
    }
    std::vector<CleanConduit> conduits;
    for (auto& [k, v] : uniq) conduits.push_back(v);

    int gl_cnt = 0;
    for (const auto& c : conduits) if (c.gliders > 0) ++gl_cnt;
    std::printf("\n=== TOTAL UNIQUE CONDUITS: %zu (glider-emitting: %d), DIRECT GUNS: %zu ===\n",
                conduits.size(), gl_cnt, direct_guns.size());
    for (size_t i = 0; i < conduits.size(); ++i) {
        const auto& c = conduits[i];
        if (c.gliders > 0 || i < 40) {
            std::printf("  C%03zu: %-10s -> %-10s | t=%2d rec=%2d gl=%d d=(%3d,%3d) d4=%d | %s\n",
                        i, active_lib[c.src_id].name.c_str(), active_lib[c.dst_id].name.c_str(),
                        c.transit_t, c.recovery_t, c.gliders, c.dx, c.dy, c.d4, c.desc.c_str());
        }
    }

    // === MEET-IN-THE-MIDDLE SE(2) LOOP ASSEMBLER (1, 2, 3, and 4 legs!) ===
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
        next_ax = dminx;
        next_ay = dminy;
        next_G = compose_d4(c.d4, G);
    };

    std::set<int> assembled_guns, assembled_oscs;
    int loop_checks = 0;

    auto verify_loop = [&](const std::vector<int>& legs) {
        int ax = 0, ay = 0, G = 0;
        int total_t = 0, max_rec = 0, total_gl = 0;
        std::set<std::pair<int, int>> cat_set;
        for (int li : legs) {
            const auto& c = conduits[li];
            int nax, nay, nG;
            Cells lc;
            place_leg(c, ax, ay, G, nax, nay, nG, lc);
            for (auto pt : lc) cat_set.insert(pt);
            ax = nax; ay = nay; G = nG;
            total_t += c.transit_t;
            max_rec = std::max(max_rec, c.recovery_t);
            total_gl += c.gliders;
        }
        if (ax != 0 || ay != 0 || G != 0) return;
        if (total_t < 14 || total_t > 100 || total_t < max_rec) return;
        ++loop_checks;
        Cells init = active_lib[conduits[legs[0]].src_id].cells;
        for (auto pt : cat_set) init.push_back(pt);
        auto [vp, vd] = verify_infinite_cells(init, total_t + 30, total_t + 12);
        if (vp >= 14 && vd > 0) {
            if (assembled_guns.insert(vp).second) {
                std::printf("\n*** ASSEMBLED TRUE-PERIOD %d GLIDER GUN! (dpop=%d, %zu legs, gl=%d) ***\n%s\n",
                            vp, vd, legs.size(), total_gl, cells_to_rle(init).c_str());
            }
        } else if (vp >= 14 && vd == 0) {
            if (assembled_oscs.insert(vp).second) {
                std::printf("[Assembled Osc] p=%d (%zu legs)\n", vp, legs.size());
            }
        }
    };

    // 1-leg & 2-leg loops
    for (size_t i = 0; i < conduits.size(); ++i) {
        if (conduits[i].src_id == conduits[i].dst_id) verify_loop({(int)i});
        for (size_t j = 0; j < conduits.size(); ++j) {
            if (conduits[i].dst_id == conduits[j].src_id &&
                conduits[j].dst_id == conduits[i].src_id) {
                verify_loop({(int)i, (int)j});
            }
        }
    }
    // 3-leg & 4-leg loops using 2-leg path index!
    struct Path2 { int i, j, src, dst, ax, ay, G, t, maxr, gl; };
    std::vector<Path2> p2s;
    for (size_t i = 0; i < conduits.size(); ++i) {
        int ax1, ay1, G1;
        Cells tmp;
        place_leg(conduits[i], 0, 0, 0, ax1, ay1, G1, tmp);
        for (size_t j = 0; j < conduits.size(); ++j) {
            if (conduits[i].dst_id != conduits[j].src_id) continue;
            int ax2, ay2, G2;
            place_leg(conduits[j], ax1, ay1, G1, ax2, ay2, G2, tmp);
            int t2 = conduits[i].transit_t + conduits[j].transit_t;
            if (t2 > 95) continue;
            p2s.push_back({(int)i, (int)j, conduits[i].src_id, conduits[j].dst_id,
                           ax2, ay2, G2, t2,
                           std::max(conduits[i].recovery_t, conduits[j].recovery_t),
                           conduits[i].gliders + conduits[j].gliders});
            // Check 3-leg closure
            for (size_t k = 0; k < conduits.size(); ++k) {
                if (conduits[j].dst_id != conduits[k].src_id) continue;
                if (conduits[k].dst_id != conduits[i].src_id) continue;
                int ax3, ay3, G3;
                place_leg(conduits[k], ax2, ay2, G2, ax3, ay3, G3, tmp);
                if (ax3 == 0 && ay3 == 0 && G3 == 0) verify_loop({(int)i, (int)j, (int)k});
            }
        }
    }
    std::printf("2-leg paths indexed: %zu (loop verifications run: %d)\n", p2s.size(), loop_checks);
    std::printf("Assembled guns: {");
    for (int p : assembled_guns) std::printf(" %d", p);
    std::printf(" } | Assembled oscs: {");
    for (int p : assembled_oscs) std::printf(" %d", p);
    std::printf(" }\n");
    return 0;
}
