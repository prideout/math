// Multi-threaded 64x64 bitboard Game of Life CatForce-style Catalyst, Conduit,
// and True-Period Glider Gun Searcher.
//
// Compile:
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/cat_gun_search.cpp -o /tmp/cat_gun_search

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

// D4 transformation index 0..7: rot = idx & 3, flip = idx >> 2
std::pair<int, int> transform_pt(int x, int y, int d4) {
    if (d4 & 4) x = -x;
    int rot = d4 & 3;
    for (int r = 0; r < rot; ++r) { int tx = -y; y = x; x = tx; }
    return {x, y};
}

Cells transform_cells(const Cells& c, int d4) {
    Cells out;
    out.reserve(c.size());
    for (auto [x, y] : c) out.push_back(transform_pt(x, y, d4));
    return normalize_cells(out);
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
    int period = 1;
    Cells cells;
};

Pattern parse_ascii(const std::string& name, int period,
                    const std::vector<std::string>& rows) {
    Pattern p;
    p.name = name;
    p.period = period;
    for (int y = 0; y < (int)rows.size(); ++y)
        for (int x = 0; x < (int)rows[y].size(); ++x)
            if (rows[y][x] == 'O' || rows[y][x] == '#' || rows[y][x] == '*')
                p.cells.push_back({x, y});
    p.cells = normalize_cells(p.cells);
    return p;
}

std::string to_rle(const Grid& g) {
    int minx = 64, maxx = -1, miny = 64, maxy = -1;
    for (int y = 0; y < 64; ++y) {
        if (!g.r[y]) continue;
        miny = std::min(miny, y);
        maxy = std::max(maxy, y);
        for (int x = 0; x < 64; ++x)
            if ((g.r[y] >> x) & 1ULL) { minx = std::min(minx, x); maxx = std::max(maxx, x); }
    }
    if (maxx < minx) return "x = 0, y = 0, rule = B3/S23\n!";
    int w = maxx - minx + 1, h = maxy - miny + 1;
    std::string out = "x = " + std::to_string(w) + ", y = " + std::to_string(h) +
                      ", rule = B3/S23\n";
    for (int y = miny; y <= maxy; ++y) {
        std::string row;
        for (int x = minx; x <= maxx; ++x) row += g.get(x, y) ? 'o' : 'b';
        while (!row.empty() && row.back() == 'b') row.pop_back();
        for (size_t i = 0; i < row.size();) {
            size_t j = i;
            while (j < row.size() && row[j] == row[i]) ++j;
            if (j - i > 1) out += std::to_string(j - i);
            out += row[i];
            i = j;
        }
        out += (y == maxy) ? '!' : '$';
    }
    return out;
}

// Sparse infinite-board verification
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

// Verify whether init is a true-period glider gun (or oscillator) on an infinite grid!
// Returns {period, dpop_per_period}. If dpop > 0 and period >= 14, it's a GUN!
// If dpop == 0 and period >= 2, it's an oscillator.
std::pair<int, int> verify_infinite(const Grid& init, int burnin = 80, int max_p = 90) {
    BigGrid bg;
    int minx = 64, maxx = -1, miny = 64, maxy = -1;
    for (int y = 0; y < 64; ++y)
        for (int x = 0; x < 64; ++x)
            if (init.get(x, y)) {
                bg.cells.insert({x, y});
                minx = std::min(minx, x); maxx = std::max(maxx, x);
                miny = std::min(miny, y); maxy = std::max(maxy, y);
            }
    if (bg.cells.empty()) return {0, 0};

    int bx0 = minx - 14, bx1 = maxx + 14, by0 = miny - 14, by1 = maxy + 14;
    auto crop = [&](const BigGrid& g) {
        std::vector<std::pair<int, int>> v;
        for (auto pt : g.cells)
            if (pt.first >= bx0 && pt.first <= bx1 && pt.second >= by0 && pt.second <= by1)
                v.push_back(pt);
        return v;
    };

    for (int t = 0; t < burnin; ++t) {
        bg.step();
        if (bg.cells.size() > 1500) return {0, 0};
    }
    auto ref_core = crop(bg);
    if (ref_core.empty()) return {0, 0};
    size_t pop0 = bg.cells.size();

    int found_p = 0;
    for (int t = 1; t <= max_p; ++t) {
        bg.step();
        if (bg.cells.size() > 2500) return {0, 0};
        if (crop(bg) == ref_core) { found_p = t; break; }
    }
    if (found_p == 0) return {0, 0};
    int dpop = (int)bg.cells.size() - (int)pop0;
    if (dpop < 0) return {0, 0};

    // Verify 4 more full cycles!
    for (int c = 0; c < 4; ++c) {
        int before = (int)bg.cells.size();
        for (int t = 0; t < found_p; ++t) bg.step();
        if (crop(bg) != ref_core) return {0, 0};
        if ((int)bg.cells.size() != before + dpop) return {0, 0};
    }
    return {found_p, dpop};
}

// Glider lookup set (all 16 normalized 5-cell glider shapes)
std::set<Cells> make_glider_set() {
    std::set<Cells> s;
    Cells g0 = {{1,0},{2,1},{0,2},{1,2},{2,2}};
    Cells g1 = {{0,1},{2,1},{1,2},{2,2},{1,3}};
    for (auto base : {g0, g1})
        for (auto& ori : all_orientations(base)) s.insert(ori);
    return s;
}

// Strip isolated gliders from grid (components of size 5 matching glider set
// whose dilated-by-2 region doesn't hit any other live cell)
int strip_gliders(Grid& g, const std::set<Cells>& gset) {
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

// Strip edge-escaping gliders (any isolated glider near the 64x64 boundary)
// so a gun can keep running inside 64x64 without crashing into the border!
int strip_border_gliders(Grid& g, const std::set<Cells>& gset, int margin = 10) {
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
        // Only strip if it lies near border
        if (!comp.touches_margin(margin)) continue;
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

// Known active object bank for conduit recognition!
struct TargetObj {
    std::string name;
    Cells base;
    // Map from normalized Cells -> D4 orientation index
    std::map<Cells, int> oris;
};

struct ConduitHit {
    std::string src_name;
    std::string dst_name;
    int transit_t;
    int recovery_t;
    int gliders;
    int dx, dy, d4;
    Grid init_grid;
    Grid cat_mask;
    std::string desc;
};

// Mirror a grid across vertical axis x -> 63 - x
Grid mirror_x(const Grid& g) {
    Grid out;
    for (int y = 0; y < 64; ++y) {
        uint64_t v = g.r[y], rv = 0;
        for (int x = 0; x < 64; ++x) if ((v >> x) & 1ULL) rv |= (1ULL << (63 - x));
        out.r[y] = rv;
    }
    return out;
}

// Mirror across x -> 62 - x (odd axis x = 31)
Grid mirror_x_odd(const Grid& g) {
    Grid out;
    for (int y = 0; y < 64; ++y) {
        uint64_t v = g.r[y], rv = 0;
        for (int x = 0; x < 63; ++x) if ((v >> x) & 1ULL) rv |= (1ULL << (62 - x));
        out.r[y] = rv;
    }
    return out;
}

// Rotate 180 degrees around center (31.5, 31.5)
Grid rot180_even(const Grid& g) {
    Grid out;
    for (int y = 0; y < 64; ++y) {
        uint64_t v = g.r[y], rv = 0;
        for (int x = 0; x < 64; ++x) if ((v >> x) & 1ULL) rv |= (1ULL << (63 - x));
        out.r[63 - y] = rv;
    }
    return out;
}

// Rotate 180 degrees around (31, 31)
Grid rot180_odd(const Grid& g) {
    Grid out;
    for (int y = 0; y < 63; ++y) {
        uint64_t v = g.r[y], rv = 0;
        for (int x = 0; x < 63; ++x) if ((v >> x) & 1ULL) rv |= (1ULL << (62 - x));
        out.r[62 - y] = rv;
    }
    return out;
}

// Mirror across main diagonal (x,y) -> (y,x)
Grid mirror_diag(const Grid& g) {
    Grid out;
    for (int y = 0; y < 64; ++y) {
        uint64_t v = g.r[y];
        while (v) {
            int x = __builtin_ctzll(v);
            v &= v - 1;
            out.set(y, x);
        }
    }
    return out;
}

struct PlacedCat {
    Grid cells;
    Grid halo;
    std::string label;
};

// Generate all candidate single-catalyst placements that touch the active
// envelope during ticks 1..max_touch without overlapping init_halo at t=0.
std::vector<PlacedCat> gen_catalyst_placements(
    const Grid& init_cells,
    const Grid& active_envelope,
    const std::vector<Pattern>& cat_lib) {
    Grid init_halo = dilate1(dilate1(init_cells)); // Chebyshev dist <= 2 forbidden at t=0
    Grid touch_zone = dilate1(active_envelope);
    std::vector<PlacedCat> out;
    std::unordered_set<uint64_t> seen;

    for (const auto& pat : cat_lib) {
        auto oris = all_orientations(pat.cells);
        for (size_t oi = 0; oi < oris.size(); ++oi) {
            const auto& ori = oris[oi];
            int maxx = 0, maxy = 0;
            for (auto [x, y] : ori) { maxx = std::max(maxx, x); maxy = std::max(maxy, y); }
            for (int oy = 6; oy + maxy < 58; ++oy) {
                for (int ox = 6; ox + maxx < 58; ++ox) {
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

// Fast test of a candidate configuration for gun / high-period oscillator / fast conduit!
struct EvalResult {
    bool is_gun = false;
    int gun_period = 0;
    int gun_dpop = 0;
    bool is_osc = false;
    int osc_period = 0;
    bool cat_recovered = false;
    int recovery_t = 0;
    int gliders_emitted = 0;
    bool matched_target = false;
    std::string target_name;
    int target_t = 0;
    int target_dx = 0, target_dy = 0, target_d4 = 0;
};

EvalResult evaluate_reaction(
    const Grid& init,
    const Grid& cat_mask,        // union of all still-life catalysts
    const std::set<Cells>& gset,
    const std::vector<TargetObj>& targets,
    int max_steps = 80,
    bool check_targets = true) {

    EvalResult res;
    Grid g = init;
    Grid cat_halo = dilate1(cat_mask);

    // Track whether every catalyst was actually perturbed and then recovered
    bool cat_ever_perturbed = false;
    int cat_last_perturbed = 0;
    int total_stripped = 0;

    // Hash table of states (with border gliders stripped) for quick period detection!
    std::array<uint64_t, 96> hashes{};
    std::array<int, 96> stripped_at{};

    int steps = std::min(max_steps, 95);
    hashes[0] = g.hash();
    stripped_at[0] = 0;

    for (int t = 1; t <= steps; ++t) {
        g = step_grid(g);
        if (g.empty()) break;

        // Strip gliders near boundary so guns don't crash into edge of 64x64
        int s = strip_border_gliders(g, gset, 11);
        total_stripped += s;

        if (g.touches_margin(2)) break; // runaway explosion

        // Check catalyst state: cat_mask intact AND no foreign live cells in cat_halo \ cat_mask
        bool cat_intact = g.contains(cat_mask) && !((g.diff(cat_mask)).overlaps(cat_halo));
        if (!cat_intact) {
            cat_ever_perturbed = true;
            cat_last_perturbed = t;
        }

        uint64_t h = g.hash();
        hashes[t] = h;
        stripped_at[t] = total_stripped;

        // Check if state repeated after burn-in or from earlier tick!
        // Note: if total_stripped increased between t0 and t, we might have a GUN!
        for (int t0 = 0; t0 < t; ++t0) {
            if (hashes[t0] == h) {
                int p = t - t0;
                int dg = total_stripped - stripped_at[t0];
                if (dg > 0 && p >= 14) {
                    // Candidate GUN! Verify rigorously on infinite board!
                    auto [vp, vdpop] = verify_infinite(init, 60, 80);
                    if (vp >= 14 && vdpop > 0) {
                        res.is_gun = true;
                        res.gun_period = vp;
                        res.gun_dpop = vdpop;
                        return res;
                    }
                } else if (dg == 0 && p >= 5 && t0 >= 2) {
                    // Candidate oscillator! (ignore tiny p<=4 trivial blinkers/toads)
                    res.is_osc = true;
                    res.osc_period = p;
                }
                break;
            }
        }

        // Check if catalysts have recovered cleanly AND remaining debris (minus isolated gliders)
        // matches a known target active object!
        if (check_targets && cat_ever_perturbed && cat_intact && !res.matched_target && t <= 48) {
            Grid rem = g.diff(cat_mask);
            int gl = total_stripped + strip_gliders(rem, gset);
            int rp = rem.popcount();
            if (rp >= 5 && rp <= 12) {
                int mx = 0, my = 0;
                Cells pts = extract_cells(rem, &mx, &my);
                for (const auto& tobj : targets) {
                    auto it = tobj.oris.find(pts);
                    if (it != tobj.oris.end()) {
                        res.matched_target = true;
                        res.target_name = tobj.name;
                        res.target_t = t;
                        res.target_dx = mx;
                        res.target_dy = my;
                        res.target_d4 = it->second;
                        res.gliders_emitted = gl;
                        res.cat_recovered = true;
                        res.recovery_t = cat_last_perturbed + 1;
                        break;
                    }
                }
            }
        }
    }

    if (cat_ever_perturbed && cat_last_perturbed + 1 <= steps - 4) {
        // Check catalyst stayed intact at end
        bool intact_end = g.contains(cat_mask) && !((g.diff(cat_mask)).overlaps(cat_halo));
        if (intact_end) {
            res.cat_recovered = true;
            res.recovery_t = cat_last_perturbed + 1;
            Grid rem = g.diff(cat_mask);
            res.gliders_emitted = total_stripped + strip_gliders(rem, gset);
        }
    }
    return res;
}

int main(int argc, char** argv) {
    std::string mode = (argc > 1) ? argv[1] : "symgun";
    auto gset = make_glider_set();

    // Still-life catalysts
    std::vector<Pattern> cat_lib = {
        parse_ascii("block", 1, {"OO", "OO"}),
        parse_ascii("eater1", 1, {"OO..", "O.O.", "..O.", "..OO"}),
        parse_ascii("tub", 1, {".O.", "O.O", ".O."}),
        parse_ascii("boat", 1, {"OO.", "O.O", ".O."}),
        parse_ascii("beehive", 1, {".OO.", "O..O", ".OO."}),
        parse_ascii("loaf", 1, {".OO.", "O..O", ".O.O", "..O."}),
        parse_ascii("ship", 1, {"OO.", "O.O", ".OO"}),
        parse_ascii("snake", 1, {"OO.O", "O.OO"}),
        parse_ascii("pond", 1, {".OO.", "O..O", "O..O", ".OO."}),
    };
    for (auto& c : cat_lib) {
        Grid g = place_cells(c.cells, 28, 28);
        if (step_grid(g) != g) { std::cerr << "Bad catalyst: " << c.name << "\n"; return 1; }
    }

    // Active object library (for seeding & conduit recognition)
    std::vector<Pattern> active_lib = {
        parse_ascii("B-heptomino", 0, {"O.OO", "OOO.", ".O.."}),
        parse_ascii("Herschel", 0, {"O..", "OOO", "..O", "..O"}),
        parse_ascii("R-pentomino", 0, {".OO", "OO.", ".O."}),
        parse_ascii("Pi-heptomino", 0, {"OOO", "O.O", "O.O"}),
        parse_ascii("Century", 0, {"..OO", "OOO.", ".O.."}),
        parse_ascii("QueenBee", 0, {"O...", "O.O.", ".O.O", ".O..", ".O.O", "O.O.", "O..."}),
        parse_ascii("Thunderbird", 0, {"OOO", "...", ".O.", ".O.", ".O."}),
        parse_ascii("Glider", 0, {".O.", "..O", "OOO"}),
    };

    std::vector<TargetObj> targets;
    for (const auto& a : active_lib) {
        TargetObj t;
        t.name = a.name;
        t.base = a.cells;
        for (int d4 = 0; d4 < 8; ++d4) {
            Cells tc = transform_cells(a.cells, d4);
            if (!t.oris.count(tc)) t.oris[tc] = d4;
        }
        targets.push_back(t);
    }

    unsigned nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::printf("Running mode='%s' with %u threads...\n", mode.c_str(), nthreads);

    if (mode == "conduit") {
        // Mode 1: Depth-1 & Depth-2 pure-catalyst conduit + gun search on B-heptomino,
        // Herschel, R-pentomino, Pi-heptomino, Century, QueenBee!
        std::vector<int> seed_indices = {0, 1, 2, 3, 4, 5};
        std::mutex io_mtx;
        std::vector<ConduitHit> all_hits;
        std::vector<std::pair<int, Grid>> guns_found;

        for (int si : seed_indices) {
            const auto& seed = active_lib[si];
            Grid sgrid = place_cells(seed.cells, 30, 30);

            // Compute active envelope over first 22 ticks
            Grid env = sgrid;
            Grid cur = sgrid;
            for (int t = 1; t <= 22; ++t) {
                cur = step_grid(cur);
                if (cur.touches_margin(4)) break;
                env = env | cur;
            }

            // Use top 6 catalysts for depth-1 -> depth-2
            std::vector<Pattern> fast_cats(cat_lib.begin(), cat_lib.begin() + 6);
            auto cands1 = gen_catalyst_placements(sgrid, env, fast_cats);
            std::printf("\n[Seed: %s] Depth-1 placements = %zu\n", seed.name.c_str(), cands1.size());

            std::vector<PlacedCat> depth1_survivors;
            std::atomic<size_t> idx{0};

            auto worker1 = [&]() {
                std::vector<PlacedCat> local_surv;
                while (true) {
                    size_t i = idx.fetch_add(1);
                    if (i >= cands1.size()) break;
                    const auto& c1 = cands1[i];
                    Grid init = sgrid | c1.cells;
                    auto ev = evaluate_reaction(init, c1.cells, gset, targets, 64, true);
                    if (ev.is_gun) {
                        std::lock_guard<std::mutex> lk(io_mtx);
                        std::printf("  *** DEPTH-1 GUN FOUND! seed=%s p=%d dpop=%d (%s) ***\n%s\n",
                                    seed.name.c_str(), ev.gun_period, ev.gun_dpop,
                                    c1.label.c_str(), to_rle(init).c_str());
                        guns_found.push_back({ev.gun_period, init});
                    }
                    if (ev.matched_target && ev.recovery_t <= 42) {
                        std::lock_guard<std::mutex> lk(io_mtx);
                        ConduitHit ch{seed.name, ev.target_name, ev.target_t, ev.recovery_t,
                                      ev.gliders_emitted, ev.target_dx - 30, ev.target_dy - 30,
                                      ev.target_d4, init, c1.cells, c1.label};
                        all_hits.push_back(ch);
                        if (ev.gliders_emitted > 0 || ev.target_t <= 32) {
                            std::printf("  [Conduit D1] %s -> %s (t=%d, rec=%d, gl=%d, d=(%d,%d), d4=%d) %s\n",
                                        seed.name.c_str(), ev.target_name.c_str(), ev.target_t,
                                        ev.recovery_t, ev.gliders_emitted, ch.dx, ch.dy, ch.d4,
                                        c1.label.c_str());
                        }
                    }
                    if (ev.cat_recovered && ev.recovery_t <= 36) {
                        local_surv.push_back(c1);
                    }
                }
                std::lock_guard<std::mutex> lk(io_mtx);
                depth1_survivors.insert(depth1_survivors.end(), local_surv.begin(), local_surv.end());
            };

            std::vector<std::thread> ths;
            for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(worker1);
            for (auto& th : ths) th.join();

            std::printf("[Seed: %s] Depth-1 recovering survivors = %zu\n",
                        seed.name.c_str(), depth1_survivors.size());

            // Depth-2: pair up surviving catalysts (or add a second catalyst from top-4 set
            // on the modified envelope of each survivor — limit to top 120 survivors to stay fast)
            std::vector<Pattern> tiny_cats(cat_lib.begin(), cat_lib.begin() + 4); // block, eater1, tub, boat
            size_t cap = std::min<size_t>(depth1_survivors.size(), 150);
            std::atomic<size_t> idx2{0};
            std::atomic<uint64_t> tested2{0};
            int d2_conduits = 0;

            auto worker2 = [&]() {
                while (true) {
                    size_t i = idx2.fetch_add(1);
                    if (i >= cap) break;
                    const auto& c1 = depth1_survivors[i];
                    Grid base = sgrid | c1.cells;
                    // Compute modified active envelope (excluding c1)
                    Grid env2 = sgrid;
                    Grid cur2 = base;
                    for (int t = 1; t <= 24; ++t) {
                        cur2 = step_grid(cur2);
                        if (cur2.touches_margin(4)) break;
                        env2 = env2 | cur2.diff(c1.cells);
                    }
                    auto cands2 = gen_catalyst_placements(base, env2, tiny_cats);
                    for (const auto& c2 : cands2) {
                        tested2.fetch_add(1, std::memory_order_relaxed);
                        Grid init2 = base | c2.cells;
                        Grid cmask = c1.cells | c2.cells;
                        auto ev = evaluate_reaction(init2, cmask, gset, targets, 72, true);
                        if (ev.is_gun) {
                            std::lock_guard<std::mutex> lk(io_mtx);
                            std::printf("  *** DEPTH-2 GUN FOUND! seed=%s p=%d dpop=%d (%s + %s) ***\n%s\n",
                                        seed.name.c_str(), ev.gun_period, ev.gun_dpop,
                                        c1.label.c_str(), c2.label.c_str(), to_rle(init2).c_str());
                            guns_found.push_back({ev.gun_period, init2});
                        } else if (ev.is_osc && ev.osc_period >= 14) {
                            auto [vp, vd] = verify_infinite(init2, 60, 80);
                            if (vp >= 14 && vd > 0) {
                                std::lock_guard<std::mutex> lk(io_mtx);
                                std::printf("  *** DEPTH-2 GUN (via osc) FOUND! seed=%s p=%d dpop=%d ***\n%s\n",
                                            seed.name.c_str(), vp, vd, to_rle(init2).c_str());
                                guns_found.push_back({vp, init2});
                            } else if (vp >= 14 && (vp == 17 || vp == 18 || vp == 19 || vp == 21 || vp == 23 || vp == 29 || vp == 31 || vp == 37 || vp == 41)) {
                                std::lock_guard<std::mutex> lk(io_mtx);
                                std::printf("  [Osc D2] seed=%s p=%d (%s + %s)\n",
                                            seed.name.c_str(), vp, c1.label.c_str(), c2.label.c_str());
                            }
                        }
                        if (ev.matched_target && ev.recovery_t <= 42 && ev.gliders_emitted > 0) {
                            std::lock_guard<std::mutex> lk(io_mtx);
                            ++d2_conduits;
                            if (d2_conduits <= 30) {
                                std::printf("  [Conduit+G D2] %s -> %s (t=%d, rec=%d, gl=%d, d=(%d,%d), d4=%d) %s + %s\n",
                                            seed.name.c_str(), ev.target_name.c_str(), ev.target_t,
                                            ev.recovery_t, ev.gliders_emitted,
                                            ev.target_dx - 30, ev.target_dy - 30, ev.target_d4,
                                            c1.label.c_str(), c2.label.c_str());
                            }
                            all_hits.push_back({seed.name, ev.target_name, ev.target_t, ev.recovery_t,
                                                ev.gliders_emitted, ev.target_dx - 30, ev.target_dy - 30,
                                                ev.target_d4, init2, cmask, c1.label + " + " + c2.label});
                        }
                    }
                }
            };

            ths.clear();
            for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(worker2);
            for (auto& th : ths) th.join();
            std::printf("[Seed: %s] Depth-2 tested = %llu, glider-emitting fast conduits = %d\n",
                        seed.name.c_str(), (unsigned long long)tested2.load(), d2_conduits);
        }

        std::printf("\n=== SUMMARY: Total conduits=%zu, Direct guns=%zu ===\n",
                    all_hits.size(), guns_found.size());
    } else if (mode == "symgun") {
        // Mode 2: Symmetric catalyst hassler search (D1 mirror & C2 180-deg rotation)!
        // Placing 2 symmetric pairs = 4 catalysts simultaneously!
        struct SymSeed {
            std::string name;
            Grid grid;
            int sym_type; // 0 = mirror_x_odd (x->62-x), 1 = rot180_even, 2 = mirror_x_even (x->63-x)
        };

        auto apply_sym = [](const Grid& g, int st) -> Grid {
            if (st == 0) return g | mirror_x_odd(g);
            if (st == 1) return g | rot180_even(g);
            return g | mirror_x(g);
        };

        std::vector<SymSeed> seeds;
        // 1. Pi-heptomino centered at x=31 (mirror_x_odd)
        seeds.push_back({"Pi_D1", place_cells(active_lib[3].cells, 30, 30), 0});
        // 2. Thunderbird centered at x=31 (mirror_x_odd)
        seeds.push_back({"Thunderbird_D1", place_cells(active_lib[6].cells, 30, 29), 0});
        // 3. Symmetric pair of B-heptominoes (mirror_x_even, separations 2..6)
        for (int sep : {2, 3, 4, 5}) {
            Grid b = place_cells(active_lib[0].cells, 32 + sep, 30);
            seeds.push_back({"2xB_D1_s" + std::to_string(sep), apply_sym(b, 2), 2});
            seeds.push_back({"2xB_C2_s" + std::to_string(sep), apply_sym(b, 1), 1});
        }
        // 4. Symmetric pair of Herschels (C2 and D1, separations 2..5)
        for (int sep : {2, 3, 4}) {
            Grid h = place_cells(active_lib[1].cells, 32 + sep, 30);
            seeds.push_back({"2xH_C2_s" + std::to_string(sep), apply_sym(h, 1), 1});
            seeds.push_back({"2xH_D1_s" + std::to_string(sep), apply_sym(h, 2), 2});
        }
        // 5. Symmetric pair of R-pentominoes (C2 and D1, separations 1..4)
        for (int sep : {1, 2, 3, 4}) {
            Grid rp = place_cells(active_lib[2].cells, 32 + sep, 30);
            seeds.push_back({"2xR_C2_s" + std::to_string(sep), apply_sym(rp, 1), 1});
            seeds.push_back({"2xR_D1_s" + std::to_string(sep), apply_sym(rp, 2), 2});
        }

        std::vector<Pattern> fast_cats(cat_lib.begin(), cat_lib.begin() + 6);
        std::mutex io_mtx;
        std::set<int> gun_periods_found;
        std::set<int> osc_periods_found;

        for (const auto& ss : seeds) {
            Grid env = ss.grid;
            Grid cur = ss.grid;
            for (int t = 1; t <= 24; ++t) {
                cur = step_grid(cur);
                if (cur.touches_margin(4)) break;
                env = env | cur;
            }
            // Generate half-plane catalyst placements and symmetrize!
            auto raw1 = gen_catalyst_placements(ss.grid, env, fast_cats);
            std::vector<PlacedCat> sym1;
            std::unordered_set<uint64_t> seen;
            Grid init_halo = dilate1(dilate1(ss.grid));
            for (const auto& pc : raw1) {
                Grid sc = apply_sym(pc.cells, ss.sym_type);
                // Ensure the two symmetric copies don't crash into each other
                if (step_grid(sc) != sc) continue;
                if (sc.overlaps(init_halo)) continue;
                uint64_t h = sc.hash();
                if (!seen.insert(h).second) continue;
                sym1.push_back({sc, dilate1(sc), pc.label});
            }

            std::vector<PlacedCat> surv1;
            std::atomic<size_t> idx{0};
            auto w1 = [&]() {
                std::vector<PlacedCat> local_s;
                while (true) {
                    size_t i = idx.fetch_add(1);
                    if (i >= sym1.size()) break;
                    const auto& c1 = sym1[i];
                    Grid init = ss.grid | c1.cells;
                    auto ev = evaluate_reaction(init, c1.cells, gset, targets, 76, false);
                    if (ev.is_gun) {
                        std::lock_guard<std::mutex> lk(io_mtx);
                        gun_periods_found.insert(ev.gun_period);
                        std::printf("*** SYM D1 GUN! seed=%s p=%d dpop=%d (%s) ***\n%s\n",
                                    ss.name.c_str(), ev.gun_period, ev.gun_dpop,
                                    c1.label.c_str(), to_rle(init).c_str());
                    } else if (ev.is_osc && ev.osc_period >= 14) {
                        auto [vp, vd] = verify_infinite(init, 60, 80);
                        if (vp >= 14 && vd > 0) {
                            std::lock_guard<std::mutex> lk(io_mtx);
                            gun_periods_found.insert(vp);
                            std::printf("*** SYM D1 GUN (osc)! seed=%s p=%d dpop=%d (%s) ***\n%s\n",
                                        ss.name.c_str(), vp, vd, c1.label.c_str(), to_rle(init).c_str());
                        } else if (vp >= 14 && osc_periods_found.insert(vp).second) {
                            std::lock_guard<std::mutex> lk(io_mtx);
                            std::printf("[Sym Osc D1] seed=%s p=%d (%s)\n",
                                        ss.name.c_str(), vp, c1.label.c_str());
                        }
                    }
                    if (ev.cat_recovered && ev.recovery_t <= 42) local_s.push_back(c1);
                }
                std::lock_guard<std::mutex> lk(io_mtx);
                surv1.insert(surv1.end(), local_s.begin(), local_s.end());
            };
            std::vector<std::thread> ths;
            for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w1);
            for (auto& th : ths) th.join();

            // Depth-2: pairs of surviving symmetric catalysts (= 4 catalysts total!)
            size_t cap = std::min<size_t>(surv1.size(), 120);
            std::atomic<size_t> idx2{0};
            std::atomic<uint64_t> tested2{0};
            auto w2 = [&]() {
                while (true) {
                    size_t i = idx2.fetch_add(1);
                    if (i >= cap) break;
                    for (size_t j = i + 1; j < cap; ++j) {
                        Grid cmask = surv1[i].cells | surv1[j].cells;
                        if (surv1[i].cells.overlaps(surv1[j].halo)) continue;
                        if (step_grid(cmask) != cmask) continue;
                        tested2.fetch_add(1, std::memory_order_relaxed);
                        Grid init2 = ss.grid | cmask;
                        auto ev = evaluate_reaction(init2, cmask, gset, targets, 80, false);
                        if (ev.is_gun) {
                            std::lock_guard<std::mutex> lk(io_mtx);
                            gun_periods_found.insert(ev.gun_period);
                            std::printf("*** SYM D2 GUN! seed=%s p=%d dpop=%d (%s + %s) ***\n%s\n",
                                        ss.name.c_str(), ev.gun_period, ev.gun_dpop,
                                        surv1[i].label.c_str(), surv1[j].label.c_str(),
                                        to_rle(init2).c_str());
                        } else if (ev.is_osc && ev.osc_period >= 14) {
                            auto [vp, vd] = verify_infinite(init2, 60, 80);
                            if (vp >= 14 && vd > 0) {
                                std::lock_guard<std::mutex> lk(io_mtx);
                                gun_periods_found.insert(vp);
                                std::printf("*** SYM D2 GUN (osc)! seed=%s p=%d dpop=%d ***\n%s\n",
                                            ss.name.c_str(), vp, vd, to_rle(init2).c_str());
                            } else if (vp >= 14 && osc_periods_found.insert(vp).second) {
                                std::lock_guard<std::mutex> lk(io_mtx);
                                std::printf("[Sym Osc D2] seed=%s p=%d (%s + %s)\n",
                                            ss.name.c_str(), vp, surv1[i].label.c_str(), surv1[j].label.c_str());
                            }
                        }
                    }
                }
            };
            ths.clear();
            for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w2);
            for (auto& th : ths) th.join();

            std::printf("[SymSeed %-16s] sym1=%4zu surv1=%4zu D2_pairs=%llu\n",
                        ss.name.c_str(), sym1.size(), surv1.size(),
                        (unsigned long long)tested2.load());
        }
        std::printf("\n=== SYMGUN DONE: gun periods = {");
        for (int p : gun_periods_found) std::printf(" %d", p);
        std::printf(" }, osc periods = {");
        for (int p : osc_periods_found) std::printf(" %d", p);
        std::printf(" } ===\n");
    }
    return 0;
}
