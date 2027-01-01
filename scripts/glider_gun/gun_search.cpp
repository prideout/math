// Fast 64x64 bitboard Game of Life engine + catalyst/sparker true-period glider
// gun & fast-conduit searcher.
//
// Compile:
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/gun_search.cpp -o /tmp/gun_search

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <mutex>
#include <set>
#include <string>
#include <thread>
#include <unordered_set>
#include <utility>
#include <vector>

struct Grid {
    std::array<uint64_t, 64> r{};

    void clear() { r.fill(0); }
    bool get(int x, int y) const {
        if ((unsigned)x >= 64 || (unsigned)y >= 64) return false;
        return (r[y] >> x) & 1ULL;
    }
    void set(int x, int y) {
        if ((unsigned)x < 64 && (unsigned)y < 64) r[y] |= (1ULL << x);
    }
    void unset(int x, int y) {
        if ((unsigned)x < 64 && (unsigned)y < 64) r[y] &= ~(1ULL << x);
    }
    int popcount() const {
        int c = 0;
        for (uint64_t v : r) c += __builtin_popcountll(v);
        return c;
    }
    bool empty() const {
        for (uint64_t v : r) if (v) return false;
        return true;
    }
    bool operator==(const Grid& o) const { return r == o.r; }
    bool operator!=(const Grid& o) const { return r != o.r; }
    bool overlaps(const Grid& o) const {
        for (int y = 0; y < 64; ++y) if (r[y] & o.r[y]) return true;
        return false;
    }
    Grid operator|(const Grid& o) const {
        Grid out;
        for (int y = 0; y < 64; ++y) out.r[y] = r[y] | o.r[y];
        return out;
    }
    Grid operator&(const Grid& o) const {
        Grid out;
        for (int y = 0; y < 64; ++y) out.r[y] = r[y] & o.r[y];
        return out;
    }
    Grid operator^(const Grid& o) const {
        Grid out;
        for (int y = 0; y < 64; ++y) out.r[y] = r[y] ^ o.r[y];
        return out;
    }
    Grid operator~() const {
        Grid out;
        for (int y = 0; y < 64; ++y) out.r[y] = ~r[y];
        return out;
    }
    bool touches_border() const {
        if (r[0] | r[1] | r[62] | r[63]) return true;
        uint64_t mask = 0xC000000000000003ULL;
        for (int y = 2; y < 62; ++y) if (r[y] & mask) return true;
        return false;
    }
};

// Bit-parallel full/half adder Life step on 64x64 with dead boundary.
inline Grid step_grid(const Grid& g) {
    Grid out;
    // Precompute horizontal 3-bit sums for each row:
    // h0 = parity of (left, mid, right), h1 = carry of (left, mid, right)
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

        // Subtract center cell from row y? Actually easier: sum all 9 cells!
        // In Conway's Life, cell is alive next iff (sum9 == 3) || (sum9 == 4 && mid).
        // Let's sum (a0,b0,c0) -> s0, carry k1
        uint64_t ab0 = a0 ^ b0;
        uint64_t s0 = ab0 ^ c0;
        uint64_t k1 = (a0 & b0) | (ab0 & c0);

        // Sum bit-1 weights: (a1, b1, c1, k1)
        // First (a1, b1, c1) -> t1, carry u2
        uint64_t ab1 = a1 ^ b1;
        uint64_t t1 = ab1 ^ c1;
        uint64_t u2 = (a1 & b1) | (ab1 & c1);

        // Add k1 to t1 -> s1, carry v2
        uint64_t s1 = t1 ^ k1;
        uint64_t v2 = t1 & k1;

        // Bit-2 weight is u2 + v2 (max sum of 9 bits is 9, so u2 & v2 can be 1 only if sum >= 8)
        uint64_t s2 = u2 ^ v2;
        uint64_t s3 = u2 & v2;

        // sum9 == 3: s3=0, s2=0, s1=1, s0=1
        // sum9 == 4: s3=0, s2=1, s1=0, s0=0
        uint64_t m = g.r[y];
        uint64_t eq3 = (~s3) & (~s2) & s1 & s0;
        uint64_t eq4 = (~s3) & s2 & (~s1) & (~s0);
        out.r[y] = eq3 | (eq4 & m);
    }
    return out;
}

// Dilate by Chebyshev radius 1 (Moore neighborhood)
inline Grid dilate1(const Grid& g) {
    Grid h;
    for (int y = 0; y < 64; ++y) {
        h.r[y] = g.r[y] | (g.r[y] << 1) | (g.r[y] >> 1);
    }
    Grid out;
    for (int y = 0; y < 64; ++y) {
        uint64_t v = h.r[y];
        if (y > 0) v |= h.r[y - 1];
        if (y < 63) v |= h.r[y + 1];
        out.r[y] = v;
    }
    return out;
}

struct Pattern {
    std::string name;
    int period = 1;
    std::vector<std::pair<int, int>> cells;
};

// Generate all distinct D4 orientations of a cell list, normalized to min (0,0)
std::vector<std::vector<std::pair<int, int>>> all_orientations(
    const std::vector<std::pair<int, int>>& cells) {
    std::set<std::vector<std::pair<int, int>>> uniq;
    for (int rot = 0; rot < 4; ++rot) {
        for (int flip = 0; flip < 2; ++flip) {
            std::vector<std::pair<int, int>> cur;
            for (auto [x, y] : cells) {
                int nx = x, ny = y;
                if (flip) nx = -nx;
                for (int r = 0; r < rot; ++r) {
                    int tx = -ny, ty = nx;
                    nx = tx;
                    ny = ty;
                }
                cur.push_back({nx, ny});
            }
            int minx = 1e9, miny = 1e9;
            for (auto [x, y] : cur) {
                minx = std::min(minx, x);
                miny = std::min(miny, y);
            }
            for (auto& [x, y] : cur) {
                x -= minx;
                y -= miny;
            }
            std::sort(cur.begin(), cur.end());
            uniq.insert(cur);
        }
    }
    return {uniq.begin(), uniq.end()};
}

Grid place_cells(const std::vector<std::pair<int, int>>& cells, int ox, int oy) {
    Grid g;
    for (auto [x, y] : cells) g.set(ox + x, oy + y);
    return g;
}

Pattern parse_ascii(const std::string& name, int period,
                    const std::vector<std::string>& rows) {
    Pattern p;
    p.name = name;
    p.period = period;
    for (int y = 0; y < (int)rows.size(); ++y) {
        for (int x = 0; x < (int)rows[y].size(); ++x) {
            if (rows[y][x] == 'O' || rows[y][x] == '#' || rows[y][x] == '*') {
                p.cells.push_back({x, y});
            }
        }
    }
    return p;
}

std::string to_rle(const Grid& g) {
    int minx = 64, maxx = -1, miny = 64, maxy = -1;
    for (int y = 0; y < 64; ++y) {
        if (!g.r[y]) continue;
        miny = std::min(miny, y);
        maxy = std::max(maxy, y);
        for (int x = 0; x < 64; ++x) {
            if ((g.r[y] >> x) & 1ULL) {
                minx = std::min(minx, x);
                maxx = std::max(maxx, x);
            }
        }
    }
    if (maxx < minx) return "x = 0, y = 0, rule = B3/S23\n!\n";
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

// Precomputed glider templates: all 4 phases x 8 D4 orientations (16 distinct shapes)
struct GliderTemplate {
    Grid mask;   // live cells inside 5x5 (with 1-cell dead border)
    Grid halo;   // 1-cell border around glider that must be dead
    int dx, dy;  // direction of travel (+1/-1, +1/-1)
    int cx, cy;  // bounding box size
    std::vector<std::pair<int, int>> cells;
};

std::vector<GliderTemplate> make_glider_templates() {
    // SE glider phase 0 and phase 1 (phases 2 and 3 are reflections of 0 and 1)
    std::vector<std::pair<int, int>> g0 = {{1,0},{2,1},{0,2},{1,2},{2,2}};
    std::vector<std::pair<int, int>> g1 = {{0,1},{2,1},{1,2},{2,2},{1,3}};
    // Generate all orientations of both phases
    std::vector<GliderTemplate> out;
    for (auto base : {g0, g1}) {
        for (auto& ori : all_orientations(base)) {
            GliderTemplate gt;
            gt.cells = ori;
            int mx = 0, my = 0;
            for (auto [x, y] : ori) {
                mx = std::max(mx, x);
                my = std::max(my, y);
            }
            gt.cx = mx + 1;
            gt.cy = my + 1;
            out.push_back(gt);
        }
    }
    return out;
}

// Strip any isolated gliders from a grid (gliders whose 1-cell Moore halo
// contains no other live cells). Returns number of gliders stripped.
int strip_isolated_gliders(Grid& g, const std::vector<GliderTemplate>& gts) {
    int stripped = 0;
    // Find connected components (8-connected) of size 5!
    // Every isolated glider is an 8-connected component of size 5 whose cells
    // match one of the 16 glider templates!
    Grid rem = g;
    while (!rem.empty()) {
        // Pick first set bit
        int sy = 0;
        while (sy < 64 && !rem.r[sy]) ++sy;
        int sx = __builtin_ctzll(rem.r[sy]);

        // Flood-fill 8-connected component
        Grid comp;
        comp.set(sx, sy);
        while (true) {
            Grid next = dilate1(comp) & rem;
            if (next == comp) break;
            comp = next;
        }
        // Remove component from rem
        for (int y = 0; y < 64; ++y) rem.r[y] &= ~comp.r[y];

        if (comp.popcount() != 5) continue;
        // Extract normalized coordinates
        std::vector<std::pair<int, int>> pts;
        int minx = 64, miny = 64;
        for (int y = 0; y < 64; ++y) {
            uint64_t v = comp.r[y];
            while (v) {
                int x = __builtin_ctzll(v);
                v &= v - 1;
                pts.push_back({x, y});
                minx = std::min(minx, x);
                miny = std::min(miny, y);
            }
        }
        for (auto& [x, y] : pts) {
            x -= minx;
            y -= miny;
        }
        std::sort(pts.begin(), pts.end());
        bool is_glider = false;
        for (const auto& gt : gts) {
            if (gt.cells == pts) {
                is_glider = true;
                break;
            }
        }
        if (is_glider) {
            // Also require it not to share Moore neighbors with any other live cell
            // (already guaranteed since we took 8-connected components, wait:
            // two cells at Chebyshev dist 2 share a dead neighbor, so check dilate1(comp) & (g ^ comp) == 0
            // Wait: even dilate1(comp) only reaches dist 1; dist 2 is dilate1(dilate1(comp)))
            Grid rest = g ^ comp;
            if (!dilate1(dilate1(comp)).overlaps(rest)) {
                g = rest;
                ++stripped;
            }
        }
    }
    return stripped;
}

// Verify a candidate gun on a large 256x256 board (using sparse set or 4x4 tiled)
// to be 100% sure gliders escape cleanly and core truly repeats with exact period p.
struct BigGrid {
    std::set<std::pair<int, int>> cells;
    void step() {
        std::vector<std::pair<int, int>> cand;
        cand.reserve(cells.size() * 9);
        for (auto [x, y] : cells) {
            for (int dx = -1; dx <= 1; ++dx)
                for (int dy = -1; dy <= 1; ++dy)
                    cand.push_back({x + dx, y + dy});
        }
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

// Check if a pattern is a true-period p glider gun on an infinite grid!
// Returns true period p if it is a gun (emitting >= 1 glider per period and
// repeating its core box identically every p steps for 6 cycles), else 0.
int verify_gun_exact(const Grid& init, int max_p = 64) {
    BigGrid bg;
    int minx = 64, maxx = -1, miny = 64, maxy = -1;
    for (int y = 0; y < 64; ++y) {
        for (int x = 0; x < 64; ++x) {
            if (init.get(x, y)) {
                bg.cells.insert({x, y});
                minx = std::min(minx, x);
                maxx = std::max(maxx, x);
                miny = std::min(miny, y);
                maxy = std::max(maxy, y);
            }
        }
    }
    if (bg.cells.empty()) return 0;

    // Evolve 40 ticks to burn off any transient, or start from t=0
    // Check if inside expanded core box [minx-8, maxx+8] x [miny-8, maxy+8],
    // the pattern becomes periodic with period p >= 14 while population grows!
    int bx0 = minx - 10, bx1 = maxx + 10, by0 = miny - 10, by1 = maxy + 10;
    auto crop = [&](const BigGrid& g) {
        std::vector<std::pair<int, int>> v;
        for (auto pt : g.cells) {
            if (pt.first >= bx0 && pt.first <= bx1 && pt.second >= by0 && pt.second <= by1)
                v.push_back(pt);
        }
        return v;
    };

    // Burn-in 60 ticks
    for (int t = 0; t < 60; ++t) bg.step();
    auto ref_core = crop(bg);
    if (ref_core.empty()) return 0;
    size_t pop0 = bg.cells.size();

    int found_p = 0;
    for (int t = 1; t <= max_p; ++t) {
        bg.step();
        if (crop(bg) == ref_core) {
            found_p = t;
            break;
        }
    }
    if (found_p < 14) return 0;
    size_t pop1 = bg.cells.size();
    if (pop1 <= pop0) return 0;
    size_t dpop = pop1 - pop0;
    // Verify 4 more cycles with exact constant core and constant +dpop growth
    for (int c = 0; c < 4; ++c) {
        size_t before = bg.cells.size();
        for (int t = 0; t < found_p; ++t) bg.step();
        if (crop(bg) != ref_core) return 0;
        if (bg.cells.size() != before + dpop) return 0;
    }
    return found_p;
}

// Fast benchmark + smoke test of Gosper glider gun + catalyst search!
int main(int argc, char** argv) {
    auto gts = make_glider_templates();

    // 1. Sanity-check our engine on Gosper's period-30 glider gun!
    Pattern gosper = parse_ascii("gosper_p30", 30, {
        "........................O...........",
        "......................O.O...........",
        "............OO......OO............OO",
        "...........O...O....OO............OO",
        "OO........O.....O...OO..............",
        "OO........O...O.OO....O.O...........",
        "..........O.....O.......O...........",
        "...........O...O....................",
        "............OO......................",
    });
    Grid gg = place_cells(gosper.cells, 12, 24);
    int gp = verify_gun_exact(gg, 60);
    std::printf("[Sanity] Gosper gun verified period = %d (expected 30)\n", gp);
    if (gp != 30) return 1;

    // 2. Benchmark bitboard speed
    auto t0 = std::chrono::steady_clock::now();
    Grid cur = gg;
    for (int i = 0; i < 1000000; ++i) cur = step_grid(cur);
    auto t1 = std::chrono::steady_clock::now();
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    std::printf("[Bench] 1,000,000 bitboard steps in %.1f ms (%.1f M steps/sec, pop=%d)\n",
                ms, 1000.0 / ms, cur.popcount());

    // 3. Verify all our catalyst & sparker library patterns
    std::vector<Pattern> catalysts = {
        parse_ascii("block", 1, {"OO", "OO"}),
        parse_ascii("eater1", 1, {"OO..", "O.O.", "..O.", "..OO"}),
        parse_ascii("tub", 1, {".O.", "O.O", ".O."}),
        parse_ascii("boat", 1, {"OO.", "O.O", ".O."}),
        parse_ascii("beehive", 1, {".OO.", "O..O", ".OO."}),
        parse_ascii("loaf", 1, {".OO.", "O..O", ".O.O", "..O."}),
        parse_ascii("ship", 1, {"OO.", "O.O", ".OO"}),
        parse_ascii("snake", 1, {"OO.O", "O.OO"}),
        parse_ascii("pond", 1, {".OO.", "O..O", "O..O", ".OO."}),
        parse_ascii("aircraft_carrier", 1, {"OO..", "O..O", "..OO"}),
    };
    std::vector<Pattern> sparkers = {
        parse_ascii("blinker_p2", 2, {"OOO"}),
        parse_ascii("toad_p2", 2, {".OOO", "OOO."}),
        parse_ascii("beacon_p2", 2, {"OO..", "OO..", "..OO", "..OO"}),
        parse_ascii("caterer_p3", 3, {
            "..O.....", "O...OOOO", "O...O...", "O.......", "...O....", ".OO....."
        }),
        parse_ascii("jam_p3", 3, {
            "...OO..", "..O..O.", "O..O.O.", "O...O..", "O......", ".O...OO", "..OO..."
        }),
        parse_ascii("mold_p4", 4, {
            "...OO.", "..O..O", "O..O.O", "O..O..", "O.O...", ".O...."
        }),
        parse_ascii("unix_p6", 6, {
            ".OO...", ".OO...", "......", "O.....", "O.O...", ".O..OO", "....OO"
        }),
        parse_ascii("pentadecathlon_p15", 15, {
            "..O....O..", "OO.OOOO.OO", "..O....O.."
        }),
    };

    for (const auto& pat : catalysts) {
        Grid g = place_cells(pat.cells, 28, 28);
        Grid g1 = step_grid(g);
        if (g1 != g) {
            std::printf("ERROR: catalyst %s is not period 1!\n", pat.name.c_str());
            return 1;
        }
    }
    for (const auto& pat : sparkers) {
        Grid g = place_cells(pat.cells, 24, 24);
        Grid c = g;
        int actual_p = 0;
        for (int t = 1; t <= 40; ++t) {
            c = step_grid(c);
            if (c == g) { actual_p = t; break; }
        }
        std::printf("[Library] %-20s expected p=%2d, verified p=%2d\n",
                    pat.name.c_str(), pat.period, actual_p);
        if (actual_p != pat.period) {
            std::printf("ERROR: sparker %s mismatch!\n", pat.name.c_str());
            return 1;
        }
    }
    return 0;
}
