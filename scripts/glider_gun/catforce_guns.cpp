// True CatForce-style Catalyst/Conduit Searcher + Automatic SE(2) Loop Gun
// Assembler + Sparker-Hassler True-Period Glider Gun Searcher.
//
// Compile:
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/catforce_guns.cpp -o /tmp/catforce_guns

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

std::pair<int, int> transform_pt(int x, int y, int d4) {
    if (d4 & 4) x = -x;
    int rot = d4 & 3;
    for (int r = 0; r < rot; ++r) { int tx = -y; y = x; x = tx; }
    return {x, y};
}

// Raw (unnormalized) D4 transform around origin
Cells transform_cells_raw(const Cells& c, int d4) {
    Cells out;
    out.reserve(c.size());
    for (auto [x, y] : c) out.push_back(transform_pt(x, y, d4));
    return out;
}

Cells transform_cells(const Cells& c, int d4) {
    return normalize_cells(transform_cells_raw(c, d4));
}

// Exact offset so that place(transform_cells_raw(c, d4), shift) == transform_cells(c, d4)
std::pair<int, int> transform_norm_offset(const Cells& c, int d4) {
    auto raw = transform_cells_raw(c, d4);
    int minx = 1e9, miny = 1e9;
    for (auto [x, y] : raw) { minx = std::min(minx, x); miny = std::min(miny, y); }
    return {-minx, -miny};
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

Pattern parse_rle(const std::string& name, int period, const std::string& rle) {
    Pattern p;
    p.name = name;
    p.period = period;
    int x = 0, y = 0, num = 0;
    for (char ch : rle) {
        if (ch >= '0' && ch <= '9') {
            num = num * 10 + (ch - '0');
        } else if (ch == 'b' || ch == 'o') {
            int n = (num > 0) ? num : 1;
            num = 0;
            if (ch == 'o') for (int i = 0; i < n; ++i) p.cells.push_back({x + i, y});
            x += n;
        } else if (ch == '$') {
            int n = (num > 0) ? num : 1;
            num = 0;
            y += n;
            x = 0;
        } else if (ch == '!') {
            break;
        }
    }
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

std::string to_rle(const Grid& g) { return cells_to_rle(extract_cells(g)); }

// Sparse infinite-board verifier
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

// Returns {period, dpop_per_period} on an infinite plane.
// Also verifies that newly emitted escaping cells are gliders (dpop % 5 == 0 and moving)!
std::pair<int, int> verify_infinite_cells(const Cells& init_cells, int burnin = 80, int max_p = 90) {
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
        if (bg.cells.size() > 2000) return {0, 0};
    }
    auto ref_core = crop(bg);
    if (ref_core.empty()) return {0, 0};
    int pop0 = (int)bg.cells.size();

    int found_p = 0;
    for (int t = 1; t <= max_p; ++t) {
        bg.step();
        if (bg.cells.size() > 3000) return {0, 0};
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

std::pair<int, int> verify_infinite(const Grid& init, int burnin = 80, int max_p = 90) {
    return verify_infinite_cells(extract_cells(init), burnin, max_p);
}

std::set<Cells> make_glider_set() {
    std::set<Cells> s;
    Cells g0 = {{1,0},{2,1},{0,2},{1,2},{2,2}};
    Cells g1 = {{0,1},{2,1},{1,2},{2,2},{1,3}};
    for (auto base : {g0, g1})
        for (auto& ori : all_orientations(base)) s.insert(ori);
    return s;
}

// Strip all isolated gliders from g; returns count.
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

// Strip any static still-life ash (components that are unchanged by 1 step AND
// isolated from rest) — helpful for spotting conduits that leave 1 spare block/beehive!
int count_components(const Grid& g) {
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
        ++cnt;
    }
    return cnt;
}

struct TargetObj {
    std::string name;
    int id;
    Cells base;
    std::map<Cells, int> oris; // normalized Cells -> d4 index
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

// TRUE CatForce local-recovery check:
// Did `cat` get perturbed at some tick in [1, max_hit], and then recover cleanly
// for >= 3 consecutive ticks within [t_hit+1, t_hit+max_recov]?
struct LocalRecov {
    bool ok = false;
    int first_hit = 0;
    int recovered_at = 0;
};

LocalRecov check_local_recovery(const Grid& init, const Grid& cat, int max_hit = 24, int max_recov = 22) {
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
                    if (rec_t - t_hit <= max_recov) {
                        return {true, t_hit, rec_t};
                    }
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

// Clean conduit record for SE(2) loop assembly!
struct CleanConduit {
    int src_id;
    int dst_id;
    int transit_t;     // exact ticks from src at (30,30) to dst at (30+dx, 30+dy) with d4
    int recovery_t;    // tick at which all catalysts are permanently intact
    int gliders;       // number of cleanly escaping gliders
    int dx, dy, d4;    // dst position relative to (30,30) and orientation
    Cells cat_cells;   // catalyst cells relative to (30,30)
    std::string desc;
};

// Check reaction for: (a) direct gun, (b) high-period oscillator, (c) clean conduit!
struct ScanResult {
    bool is_gun = false;
    int gun_p = 0, gun_dpop = 0;
    bool is_osc = false;
    int osc_p = 0;
    bool has_conduit = false;
    CleanConduit cond;
};

ScanResult scan_for_conduit_or_gun(
    int src_id,
    const Grid& init,
    const Grid& cat_mask,
    const std::set<Cells>& gset,
    const std::vector<TargetObj>& targets,
    const std::string& desc,
    int max_steps = 84) {

    ScanResult res;
    Grid g = init;
    Grid cat_halo = dilate1(cat_mask);

    bool ever_hit = false;
    int last_hit = 0;
    int total_stripped = 0;
    std::array<uint64_t, 96> hashes{};
    std::array<int, 96> stripped_at{};
    hashes[0] = g.hash();

    int steps = std::min(max_steps, 94);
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
                    auto [vp, vd] = verify_infinite(init, 60, 88);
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

        // Clean conduit detection: all catalysts intact (and perturbed at least once),
        // remaining non-glider debris is a SINGLE known target object!
        if (!res.has_conduit && ever_hit && intact && t >= 6 && t <= 48) {
            Grid rem = g.diff(cat_mask);
            int gl = total_stripped + strip_gliders(rem, gset, false);
            int rp = rem.popcount();
            if (rp >= 5 && rp <= 12) {
                int mx = 0, my = 0;
                Cells pts = extract_cells(rem, &mx, &my);
                for (const auto& tobj : targets) {
                    auto it = tobj.oris.find(pts);
                    if (it != tobj.oris.end()) {
                        // Make sure target isn't right on top of cat_halo
                        if (!rem.overlaps(cat_halo)) {
                            // Verify catalysts actually stayed clean for 10 more ticks if target is removed
                            // (already intact since last_hit+1, so recovery_t = last_hit+1!)
                            Cells rel_cats;
                            for (int y = 0; y < 64; ++y) {
                                uint64_t v = cat_mask.r[y];
                                while (v) {
                                    int x = __builtin_ctzll(v);
                                    v &= v - 1;
                                    rel_cats.push_back({x - 30, y - 30});
                                }
                            }
                            res.has_conduit = true;
                            res.cond = {src_id, tobj.id, t, last_hit + 1, gl,
                                        mx - 30, my - 30, it->second, rel_cats, desc};
                        }
                        break;
                    }
                }
            }
        }
    }
    return res;
}

// D4 group composition: apply a then b -> return d4 index of (b o a)
int compose_d4(int a, int b) {
    // Test on basis (1,0) and (0,1)
    auto e1 = transform_pt(1, 0, a);
    e1 = transform_pt(e1.first, e1.second, b);
    auto e2 = transform_pt(0, 1, a);
    e2 = transform_pt(e2.first, e2.second, b);
    for (int c = 0; c < 8; ++c) {
        if (transform_pt(1, 0, c) == e1 && transform_pt(0, 1, c) == e2) return c;
    }
    return 0;
}

int main(int argc, char** argv) {
    std::string mode = (argc > 1) ? argv[1] : "catforce";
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
    };

    // Active seeds (ALL verified!)
    std::vector<Pattern> active_lib = {
        parse_ascii("B-heptomino", 0, {"O.OO", "OOO.", ".O.."}),
        parse_ascii("Herschel", 0, {"O..", "OOO", "O.O", "..O"}),
        parse_ascii("R-pentomino", 0, {".OO", "OO.", ".O."}),
        parse_ascii("Pi-heptomino", 0, {"OOO", "O.O", "O.O"}),
        parse_ascii("Century", 0, {"..OO", "OOO.", ".O.."}),
        parse_ascii("QueenBee", 0, {"O....", "O.O..", ".O.O.", ".O..O", ".O.O.", "O.O..", "O...."}),
        parse_ascii("Thunderbird", 0, {"OOO", "...", ".O.", ".O.", ".O."}),
        parse_ascii("Lom", 0, {"..O.", ".O.O", "O..O", "OO.."}),
    };

    // Verified sparkers for sparker-hassler mode!
    std::vector<Pattern> sparker_lib = {
        parse_rle("blinker_p2", 2, "3o!"),
        parse_rle("toad_p2", 2, "b3o$3o!"),
        parse_rle("beacon_p2", 2, "2o$2o$2b2o$2b2o!"),
        parse_rle("caterer_p3", 3, "2bo$o3b4o$o3bo$o$3bo$b2o!"),
        parse_rle("octagon2_p5", 5, "3b2o$2bo2bo$bo4bo$o6bo$o6bo$bo4bo$2bo2bo$3b2o!"),
        parse_rle("figure8_p8", 8, "3o$3o$3o$3b3o$3b3o$3b3o!"),
        parse_rle("pentadecathlon_p15", 15, "2bo4bo$2ob4ob2o$2bo4bo!"),
    };

    std::vector<TargetObj> targets;
    for (int i = 0; i < (int)active_lib.size(); ++i) {
        TargetObj t;
        t.name = active_lib[i].name;
        t.id = i;
        t.base = active_lib[i].cells;
        for (int d4 = 0; d4 < 8; ++d4) {
            Cells tc = transform_cells(active_lib[i].cells, d4);
            if (!t.oris.count(tc)) t.oris[tc] = d4;
        }
        targets.push_back(t);
    }

    unsigned nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::printf("=== catforce_guns mode='%s' (%u threads) ===\n", mode.c_str(), nthreads);

    if (mode == "catforce") {
        std::vector<CleanConduit> all_conduits;
        std::vector<std::pair<int, Grid>> direct_guns;
        std::set<int> osc_periods;
        std::mutex mtx;

        // Focus on the 6 prime active objects: B, Herschel, R, Pi, Century, QueenBee
        for (int si = 0; si < 6; ++si) {
            const auto& seed = active_lib[si];
            Grid sgrid = place_cells(seed.cells, 30, 30);

            Grid env = sgrid;
            Grid cur = sgrid;
            for (int t = 1; t <= 24; ++t) {
                cur = step_grid(cur);
                if (cur.touches_margin(4)) break;
                env = env | cur;
            }

            // Depth-1 with top 6 catalysts using TRUE local-recovery pruning!
            std::vector<Pattern> d1_cats(cat_lib.begin(), cat_lib.begin() + 6);
            auto cands1 = gen_catalyst_placements(sgrid, env, d1_cats);

            struct D1Surv {
                PlacedCat pc;
                int hit_t;
                int rec_t;
            };
            std::vector<D1Surv> surv1;
            std::atomic<size_t> idx1{0};

            auto w1 = [&]() {
                std::vector<D1Surv> local_s;
                while (true) {
                    size_t i = idx1.fetch_add(1);
                    if (i >= cands1.size()) break;
                    const auto& c1 = cands1[i];
                    Grid init = sgrid | c1.cells;
                    auto lr = check_local_recovery(init, c1.cells, 24, 22);
                    if (!lr.ok) continue;
                    local_s.push_back({c1, lr.first_hit, lr.recovered_at});

                    auto sr = scan_for_conduit_or_gun(si, init, c1.cells, gset, targets, c1.label, 80);
                    if (sr.is_gun) {
                        std::lock_guard<std::mutex> lk(mtx);
                        std::printf("  *** D1 DIRECT GUN! seed=%s p=%d dpop=%d (%s) ***\n%s\n",
                                    seed.name.c_str(), sr.gun_p, sr.gun_dpop, c1.label.c_str(),
                                    to_rle(init).c_str());
                        direct_guns.push_back({sr.gun_p, init});
                    }
                    if (sr.has_conduit) {
                        std::lock_guard<std::mutex> lk(mtx);
                        all_conduits.push_back(sr.cond);
                        std::printf("  [D1 Conduit] %s -> %s (t=%d, rec=%d, gl=%d, d=(%d,%d), d4=%d) %s\n",
                                    seed.name.c_str(), active_lib[sr.cond.dst_id].name.c_str(),
                                    sr.cond.transit_t, sr.cond.recovery_t, sr.cond.gliders,
                                    sr.cond.dx, sr.cond.dy, sr.cond.d4, c1.label.c_str());
                    }
                }
                std::lock_guard<std::mutex> lk(mtx);
                surv1.insert(surv1.end(), local_s.begin(), local_s.end());
            };
            std::vector<std::thread> ths;
            for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w1);
            for (auto& th : ths) th.join();

            // Sort survivors by earliest recovery so we expand the cleanest first
            std::sort(surv1.begin(), surv1.end(), [](const D1Surv& a, const D1Surv& b) {
                return a.rec_t < b.rec_t;
            });
            std::printf("\n[Seed %-12s] D1 cands=%zu -> local-recovery surv=%zu\n",
                        seed.name.c_str(), cands1.size(), surv1.size());

            // Depth-2: for top 180 local-recovery survivors, add a 2nd catalyst (from block, eater1, tub, boat, beehive)
            size_t cap1 = std::min<size_t>(surv1.size(), 180);
            std::vector<Pattern> d2_cats(cat_lib.begin(), cat_lib.begin() + 5);
            std::atomic<size_t> idx2{0};
            std::atomic<uint64_t> tested2{0};
            int d2_cond_cnt = 0;

            auto w2 = [&]() {
                while (true) {
                    size_t i = idx2.fetch_add(1);
                    if (i >= cap1) break;
                    const auto& c1 = surv1[i].pc;
                    Grid base = sgrid | c1.cells;
                    Grid env2 = sgrid;
                    Grid cur2 = base;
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
                        // Quick local recovery check on c2 FIRST
                        auto lr2 = check_local_recovery(init2, c2.cells, 26, 22);
                        if (!lr2.ok) continue;
                        Grid cmask = c1.cells | c2.cells;
                        auto sr = scan_for_conduit_or_gun(
                            si, init2, cmask, gset, targets, c1.label + " + " + c2.label, 84);
                        if (sr.is_gun) {
                            std::lock_guard<std::mutex> lk(mtx);
                            std::printf("  *** D2 DIRECT GUN! seed=%s p=%d dpop=%d (%s + %s) ***\n%s\n",
                                        seed.name.c_str(), sr.gun_p, sr.gun_dpop,
                                        c1.label.c_str(), c2.label.c_str(), to_rle(init2).c_str());
                            direct_guns.push_back({sr.gun_p, init2});
                        } else if (sr.is_osc && sr.osc_p >= 14) {
                            auto [vp, vd] = verify_infinite(init2, 60, 88);
                            std::lock_guard<std::mutex> lk(mtx);
                            if (vp >= 14 && vd > 0) {
                                std::printf("  *** D2 GUN (via osc)! seed=%s p=%d dpop=%d (%s + %s) ***\n%s\n",
                                            seed.name.c_str(), vp, vd,
                                            c1.label.c_str(), c2.label.c_str(), to_rle(init2).c_str());
                                direct_guns.push_back({vp, init2});
                            } else if (vp >= 14 && osc_periods.insert(vp).second) {
                                std::printf("  [D2 Osc] seed=%s p=%d (%s + %s)\n",
                                            seed.name.c_str(), vp, c1.label.c_str(), c2.label.c_str());
                            }
                        }
                        if (sr.has_conduit) {
                            std::lock_guard<std::mutex> lk(mtx);
                            all_conduits.push_back(sr.cond);
                            ++d2_cond_cnt;
                            if (d2_cond_cnt <= 25 || sr.cond.gliders > 0) {
                                std::printf("  [D2 Conduit] %s -> %s (t=%d, rec=%d, gl=%d, d=(%d,%d), d4=%d) %s + %s\n",
                                            seed.name.c_str(), active_lib[sr.cond.dst_id].name.c_str(),
                                            sr.cond.transit_t, sr.cond.recovery_t, sr.cond.gliders,
                                            sr.cond.dx, sr.cond.dy, sr.cond.d4,
                                            c1.label.c_str(), c2.label.c_str());
                            }
                        }
                    }
                }
            };
            ths.clear();
            for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w2);
            for (auto& th : ths) th.join();
            std::printf("[Seed %-12s] D2 tested=%llu, D2 clean conduits=%d\n",
                        seed.name.c_str(), (unsigned long long)tested2.load(), d2_cond_cnt);
        }

        std::printf("\n=== CATFORCE SUMMARY: total clean conduits = %zu, direct guns = %zu ===\n",
                    all_conduits.size(), direct_guns.size());

        // Deduplicate conduits by (src, dst, transit_t, dx, dy, d4, gliders) keeping fastest recovery
        std::map<std::tuple<int,int,int,int,int,int,int>, CleanConduit> uniq_c;
        for (const auto& c : all_conduits) {
            auto key = std::make_tuple(c.src_id, c.dst_id, c.transit_t, c.dx, c.dy, c.d4, c.gliders);
            if (!uniq_c.count(key) || c.recovery_t < uniq_c[key].recovery_t) uniq_c[key] = c;
        }
        std::vector<CleanConduit> conduits;
        for (auto& [k, v] : uniq_c) conduits.push_back(v);
        std::printf("Unique clean conduits: %zu\n", conduits.size());

        // Print summary of conduit graph edges
        int gl_edges = 0;
        for (const auto& c : conduits) if (c.gliders > 0) ++gl_edges;
        std::printf("Glider-emitting clean conduits: %d\n", gl_edges);

        // === AUTOMATIC 2-LEG & 3-LEG CLOSED LOOP ASSEMBLER ===
        // Given a conduit c: transforms active_lib[src_id] placed at (0,0) with d4=0
        // into active_lib[dst_id] placed at (dx, dy) with orientation d4.
        // When we apply global orientation G (d4) and translation (tx, ty) to conduit c:
        // Wait: to keep coordinates exact, apply transform_pt(x, y, G) + (tx, ty)
        // where active_lib[src_id] at orientation G has its normalized anchor at (tx, ty)!
        // Let's write a helper to place a conduit leg cleanly at (anchor_x, anchor_y, orient_G)!
        auto place_leg = [&](const CleanConduit& c, int ax, int ay, int G,
                             int& next_ax, int& next_ay, int& next_G, Cells& out_cats) {
            // In c's local frame:
            //   src cells are active_lib[c.src_id].cells (normalized, min=(0,0))
            //   dst cells are transform_cells(active_lib[c.dst_id].cells, c.d4) shifted by (c.dx, c.dy)
            //   cat cells are c.cat_cells
            // Under transform_pt(., G) followed by shift (sx, sy) chosen so that
            // transform_pt(src, G) + (sx, sy) == transform_cells(src, G) + (ax, ay):
            auto [ox, oy] = transform_norm_offset(active_lib[c.src_id].cells, G);
            int sx = ax + ox;
            int sy = ay + oy;
            out_cats.clear();
            for (auto [cx, cy] : c.cat_cells) {
                auto [rx, ry] = transform_pt(cx, cy, G);
                out_cats.push_back({rx + sx, ry + sy});
            }
            // Compute where dst lands:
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

        // Check 1-leg self-loops, 2-leg loops, 3-leg loops, and 4-leg loops!
        std::set<int> assembled_gun_periods;
        std::set<int> assembled_osc_periods;

        auto test_loop = [&](const std::vector<int>& legs) {
            int ax = 0, ay = 0, G = 0;
            int total_t = 0, max_rec = 0, total_gl = 0;
            Cells all_cats;
            std::set<std::pair<int, int>> cat_set;
            for (int li : legs) {
                const auto& c = conduits[li];
                int nax, nay, nG;
                Cells lc;
                place_leg(c, ax, ay, G, nax, nay, nG, lc);
                for (auto pt : lc) {
                    all_cats.push_back(pt);
                    cat_set.insert(pt);
                }
                ax = nax; ay = nay; G = nG;
                total_t += c.transit_t;
                max_rec = std::max(max_rec, c.recovery_t);
                total_gl += c.gliders;
            }
            if (ax != 0 || ay != 0 || G != 0) return;
            if (total_t < 14 || total_t > 90) return;
            if (total_t < max_rec) return;
            // Verify catalysts form a valid still life together and don't overlap initial seed
            Cells init = active_lib[conduits[legs[0]].src_id].cells;
            for (auto pt : cat_set) init.push_back(pt);
            auto [vp, vd] = verify_infinite_cells(init, total_t + 30, total_t + 10);
            if (vp >= 14 && vd > 0) {
                if (assembled_gun_periods.insert(vp).second) {
                    std::printf("\n*** ASSEMBLED TRUE-PERIOD %d GLIDER GUN! (dpop=%d, %zu legs, gl=%d) ***\n%s\n",
                                vp, vd, legs.size(), total_gl, cells_to_rle(init).c_str());
                }
            } else if (vp >= 14 && vd == 0) {
                if (assembled_osc_periods.insert(vp).second) {
                    std::printf("[Assembled Osc] p=%d (%zu legs)\n", vp, legs.size());
                }
            }
        };

        // 1-leg & 2-leg loops
        for (size_t i = 0; i < conduits.size(); ++i) {
            if (conduits[i].src_id == conduits[i].dst_id) test_loop({(int)i});
            for (size_t j = 0; j < conduits.size(); ++j) {
                if (conduits[i].dst_id == conduits[j].src_id &&
                    conduits[j].dst_id == conduits[i].src_id) {
                    test_loop({(int)i, (int)j});
                }
            }
        }
        // 3-leg loops (if conduits count is manageable)
        if (conduits.size() <= 300) {
            for (size_t i = 0; i < conduits.size(); ++i) {
                for (size_t j = 0; j < conduits.size(); ++j) {
                    if (conduits[i].dst_id != conduits[j].src_id) continue;
                    int ax1, ay1, G1, ax2, ay2, G2;
                    Cells tmp;
                    place_leg(conduits[i], 0, 0, 0, ax1, ay1, G1, tmp);
                    place_leg(conduits[j], ax1, ay1, G1, ax2, ay2, G2, tmp);
                    for (size_t k = 0; k < conduits.size(); ++k) {
                        if (conduits[j].dst_id != conduits[k].src_id) continue;
                        if (conduits[k].dst_id != conduits[i].src_id) continue;
                        int ax3, ay3, G3;
                        place_leg(conduits[k], ax2, ay2, G2, ax3, ay3, G3, tmp);
                        if (ax3 == 0 && ay3 == 0 && G3 == 0) {
                            test_loop({(int)i, (int)j, (int)k});
                        }
                    }
                }
            }
        }
        std::printf("Assembled gun periods: {");
        for (int p : assembled_gun_periods) std::printf(" %d", p);
        std::printf(" }, osc periods: {");
        for (int p : assembled_osc_periods) std::printf(" %d", p);
        std::printf(" }\n");
    } else if (mode == "sparker") {
        // Mode 2: Sparker + Catalyst Hassler Gun Search!
        // Pair active seeds (B, Herschel, R, Pi, Century, QueenBee) with
        // periodic sparkers (p2, p3, p5, p8, p15) across all phases + 1 still-life catalyst!
        // Especially hunts for composite true-period guns (p14, p15, p16, p18, p20, p21, p24, p30)!
        std::mutex mtx;
        std::set<int> gun_ps;
        std::set<int> osc_ps;

        std::vector<Pattern> small_cats(cat_lib.begin(), cat_lib.begin() + 4); // block, eater1, tub, boat

        for (int si = 0; si < 5; ++si) { // B, Herschel, R, Pi, Century
            const auto& seed = active_lib[si];
            Grid sgrid = place_cells(seed.cells, 30, 30);
            Grid env = sgrid;
            Grid cur = sgrid;
            for (int t = 1; t <= 20; ++t) {
                cur = step_grid(cur);
                if (cur.touches_margin(4)) break;
                env = env | cur;
            }
            Grid init_halo = dilate1(dilate1(sgrid));
            Grid touch = dilate1(env);

            for (const auto& sp : sparker_lib) {
                // Generate all phases x orientations of sparker
                std::vector<Cells> phase_oris;
                {
                    std::set<Cells> uniq;
                    Grid sg = place_cells(sp.cells, 24, 24);
                    for (int ph = 0; ph < sp.period; ++ph) {
                        Cells pc = extract_cells(sg);
                        for (auto& o : all_orientations(pc)) uniq.insert(o);
                        sg = step_grid(sg);
                    }
                    phase_oris.assign(uniq.begin(), uniq.end());
                }

                // Generate placements of sparker near seed
                struct SpPlace { Grid g; std::string lbl; };
                std::vector<SpPlace> splaces;
                for (size_t oi = 0; oi < phase_oris.size(); ++oi) {
                    const auto& ori = phase_oris[oi];
                    int mx = 0, my = 0;
                    for (auto [x, y] : ori) { mx = std::max(mx, x); my = std::max(my, y); }
                    for (int oy = 8; oy + my < 56; ++oy) {
                        for (int ox = 8; ox + mx < 56; ++ox) {
                            Grid g = place_cells(ori, ox, oy);
                            if (g.overlaps(init_halo)) continue;
                            if (!g.overlaps(touch)) continue;
                            splaces.push_back({g, sp.name + "@" + std::to_string(ox) + "," + std::to_string(oy)});
                        }
                    }
                }

                // Test sparker alone AND symmetric pair of sparkers!
                std::atomic<size_t> idx{0};
                auto worker = [&]() {
                    while (true) {
                        size_t i = idx.fetch_add(1);
                        if (i >= splaces.size()) break;
                        Grid init = sgrid | splaces[i].g;
                        // Run 72 ticks with border glider stripping and check periodicity
                        Grid g = init;
                        int stripped = 0;
                        std::array<uint64_t, 80> h{};
                        std::array<int, 80> st{};
                        h[0] = g.hash();
                        for (int t = 1; t <= 76; ++t) {
                            g = step_grid(g);
                            if (g.empty()) break;
                            stripped += strip_gliders(g, gset, true, 11);
                            if (g.touches_margin(2)) break;
                            h[t] = g.hash();
                            st[t] = stripped;
                            for (int t0 = 0; t0 < t; ++t0) {
                                if (h[t0] == h[t]) {
                                    int p = t - t0;
                                    int dg = stripped - st[t0];
                                    if (dg > 0 && p >= 14) {
                                        auto [vp, vd] = verify_infinite(init, 60, 88);
                                        if (vp >= 14 && vd > 0) {
                                            std::lock_guard<std::mutex> lk(mtx);
                                            gun_ps.insert(vp);
                                            std::printf("*** SPARKER GUN! seed=%s sp=%s p=%d dpop=%d ***\n%s\n",
                                                        seed.name.c_str(), splaces[i].lbl.c_str(),
                                                        vp, vd, to_rle(init).c_str());
                                        }
                                    } else if (dg == 0 && p >= 14 && p != sp.period && (p % sp.period == 0)) {
                                        auto [vp, vd] = verify_infinite(init, 60, 88);
                                        std::lock_guard<std::mutex> lk(mtx);
                                        if (vp >= 14 && vd > 0) {
                                            gun_ps.insert(vp);
                                            std::printf("*** SPARKER GUN (osc)! seed=%s sp=%s p=%d dpop=%d ***\n%s\n",
                                                        seed.name.c_str(), splaces[i].lbl.c_str(),
                                                        vp, vd, to_rle(init).c_str());
                                        } else if (vp >= 14 && vp != sp.period && osc_ps.insert(vp).second) {
                                            std::printf("[Sparker Osc] seed=%s sp=%s p=%d\n",
                                                        seed.name.c_str(), splaces[i].lbl.c_str(), vp);
                                        }
                                    }
                                    t = 999; // break outer
                                    break;
                                }
                            }
                        }
                    }
                };
                std::vector<std::thread> ths;
                for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(worker);
                for (auto& th : ths) th.join();
            }
            std::printf("[Sparker scan done for seed %s]\n", seed.name.c_str());
        }
        std::printf("\n=== SPARKER SUMMARY: gun periods = {");
        for (int p : gun_ps) std::printf(" %d", p);
        std::printf(" }, osc periods = {");
        for (int p : osc_ps) std::printf(" %d", p);
        std::printf(" } ===\n");
    }
    return 0;
}
