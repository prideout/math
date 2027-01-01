// 128x128 11-thread True-Period Glider Gun Converter
// Modes:
//   A: External addition of still-life catalysts & divisor sparkers (all D4, all phases)
//   B: Single active-catalyst removal + replacement (still lifes & divisor sparkers)
//   C: Depth-2 still-life catalyst replacement on active removals (local-recovery pruned)
//
// Builds on verified_catalog / engine_library.txt and verifies every hit on an
// infinite sparse BigGrid over 6 full periods before reporting.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using u128 = unsigned __int128;
using u64 = uint64_t;

struct Cell {
    int x, y;
    bool operator==(const Cell& o) const { return x == o.x && y == o.y; }
    bool operator<(const Cell& o) const { return x != o.x ? x < o.x : y < o.y; }
};

struct Board128 {
    u128 r[128]{};

    void clear() {
        for (int i = 0; i < 128; ++i) r[i] = 0;
    }
    inline void set(int x, int y) {
        if ((unsigned)x < 128u && (unsigned)y < 128u) r[y] |= (u128(1) << x);
    }
    inline bool get(int x, int y) const {
        if ((unsigned)x >= 128u || (unsigned)y >= 128u) return false;
        return (r[y] >> x) & 1;
    }
    inline bool empty() const {
        u128 acc = 0;
        for (int i = 0; i < 128; ++i) acc |= r[i];
        return acc == 0;
    }
    inline int popcount() const {
        int c = 0;
        for (int i = 0; i < 128; ++i) {
            u64 lo = (u64)r[i];
            u64 hi = (u64)(r[i] >> 64);
            c += __builtin_popcountll(lo) + __builtin_popcountll(hi);
        }
        return c;
    }
    inline bool operator==(const Board128& o) const {
        for (int i = 0; i < 128; ++i) if (r[i] != o.r[i]) return false;
        return true;
    }
    inline bool operator!=(const Board128& o) const { return !(*this == o); }

    inline bool equals_masked(const Board128& o, const Board128& mask) const {
        for (int i = 0; i < 128; ++i) {
            if (((r[i] ^ o.r[i]) & mask.r[i]) != 0) return false;
        }
        return true;
    }
    inline bool disjoint(const Board128& o) const {
        for (int i = 0; i < 128; ++i) if (r[i] & o.r[i]) return false;
        return true;
    }
    inline bool contains(const Board128& sub) const {
        for (int i = 0; i < 128; ++i) if ((r[i] & sub.r[i]) != sub.r[i]) return false;
        return true;
    }
    inline void or_with(const Board128& o) {
        for (int i = 0; i < 128; ++i) r[i] |= o.r[i];
    }
    inline Board128 dilate1() const {
        Board128 h;
        for (int y = 0; y < 128; ++y) {
            u128 v = r[y];
            h.r[y] = v | (v << 1) | (v >> 1);
        }
        Board128 out;
        for (int y = 0; y < 128; ++y) {
            u128 v = h.r[y];
            if (y > 0) v |= h.r[y - 1];
            if (y < 127) v |= h.r[y + 1];
            out.r[y] = v;
        }
        return out;
    }
};

// Fast SWAR B3/S23 step on 128x128 (open boundary: bits outside [0..127] are 0)
static inline Board128 step128(const Board128& b) {
    u128 s0[128], s1[128];
    for (int y = 0; y < 128; ++y) {
        u128 c = b.r[y];
        u128 l = c << 1;
        u128 ri = c >> 1;
        u128 x = l ^ ri;
        s0[y] = x ^ c;
        s1[y] = (l & ri) | (x & c);
    }
    Board128 out;
    for (int y = 0; y < 128; ++y) {
        u128 a0 = (y > 0) ? s0[y - 1] : 0;
        u128 a1 = (y > 0) ? s1[y - 1] : 0;
        u128 b0 = s0[y];
        u128 b1 = s1[y];
        u128 c0 = (y < 127) ? s0[y + 1] : 0;
        u128 c1 = (y < 127) ? s1[y + 1] : 0;

        // Add (a0,b0,c0) -> (sum0, cry0)
        u128 ab0 = a0 ^ b0;
        u128 sum0 = ab0 ^ c0;
        u128 cry0 = (a0 & b0) | (ab0 & c0);

        // Add (a1,b1,c1) -> (sum1a, cry1a)
        u128 ab1 = a1 ^ b1;
        u128 sum1a = ab1 ^ c1;
        u128 cry1a = (a1 & b1) | (ab1 & c1);

        // Add cry0 to sum1a -> (bit1, cry1b)
        u128 bit1 = sum1a ^ cry0;
        u128 bit2 = cry1a | (sum1a & cry0); // >= 4 total (including center)
        // Wait: total count T = (a+b+c) includes center cell!
        // B3/S23 with center included: next is 1 iff T == 3 OR (T == 4 && center == 1)
        // Wait: check if (cry1a & sum1a & cry0) possible? Max T = 9:
        // If T == 8 or 9, cry1a == 1 AND (sum1a & cry0) == 1 -> T >= 8 -> bit2=1, bit3=1!
        // Let's compute exact 4-bit sum (sum0, bit1, bit2_exact, bit3_exact):
        u128 c1b = sum1a & cry0;
        u128 bit2_exact = cry1a ^ c1b;
        u128 bit3_exact = cry1a & c1b;

        // T == 3: !bit3 && !bit2 && bit1 && sum0
        // T == 4: !bit3 && bit2 && !bit1 && !sum0
        u128 t3 = (~bit3_exact) & (~bit2_exact) & bit1 & sum0;
        u128 t4 = (~bit3_exact) & bit2_exact & (~bit1) & (~sum0);
        out.r[y] = t3 | (t4 & b.r[y]);
    }
    return out;
}

// ---------- Infinite Sparse BigGrid for Exact Verification ----------
static inline uint64_t pack_xy(int x, int y) {
    return (uint64_t(uint32_t(x)) << 32) | uint64_t(uint32_t(y));
}

struct BigGrid {
    std::vector<Cell> cells;

    void normalize_sort() {
        std::sort(cells.begin(), cells.end());
        cells.erase(std::unique(cells.begin(), cells.end()), cells.end());
    }

    BigGrid step() const {
        std::unordered_map<uint64_t, uint8_t> cnt;
        cnt.reserve(cells.size() * 6 + 16);
        for (const auto& c : cells) {
            for (int dx = -1; dx <= 1; ++dx) {
                for (int dy = -1; dy <= 1; ++dy) {
                    if (dx == 0 && dy == 0) {
                        cnt[pack_xy(c.x, c.y)] |= 16; // mark alive
                    } else {
                        cnt[pack_xy(c.x + dx, c.y + dy)] += 1;
                    }
                }
            }
        }
        BigGrid nxt;
        nxt.cells.reserve(cells.size() + 32);
        for (const auto& kv : cnt) {
            uint8_t v = kv.second;
            int n = v & 15;
            bool alive = (v & 16) != 0;
            if (n == 3 || (n == 2 && alive)) {
                int x = (int)(int32_t)(kv.first >> 32);
                int y = (int)(int32_t)(kv.first & 0xFFFFFFFFu);
                nxt.cells.push_back({x, y});
            }
        }
        nxt.normalize_sort();
        return nxt;
    }

    std::vector<Cell> in_box(int x0, int y0, int x1, int y1) const {
        std::vector<Cell> out;
        for (const auto& c : cells) {
            if (c.x >= x0 && c.x <= x1 && c.y >= y0 && c.y <= y1) out.push_back(c);
        }
        return out;
    }
};

static std::string cells_to_rle(const std::vector<Cell>& raw) {
    if (raw.empty()) return "!";
    int mx = raw[0].x, my = raw[0].y, Mx = mx, My = my;
    for (auto& c : raw) {
        mx = std::min(mx, c.x); Mx = std::max(Mx, c.x);
        my = std::min(my, c.y); My = std::max(My, c.y);
    }
    int w = Mx - mx + 1, h = My - my + 1;
    std::vector<std::string> grid(h, std::string(w, 'b'));
    for (auto& c : raw) grid[c.y - my][c.x - mx] = 'o';
    std::ostringstream oss;
    oss << "x = " << w << ", y = " << h << ", rule = B3/S23\n";
    for (int y = 0; y < h; ++y) {
        const std::string& row = grid[y];
        int last_o = (int)row.rfind('o');
        if (last_o >= 0) {
            int i = 0;
            while (i <= last_o) {
                char ch = row[i];
                int j = i;
                while (j <= last_o && row[j] == ch) ++j;
                int len = j - i;
                if (len > 1) oss << len;
                oss << ch;
                i = j;
            }
        }
        if (y + 1 < h) oss << '$';
    }
    oss << '!';
    return oss.str();
}

static std::vector<Cell> board_to_cells(const Board128& b) {
    std::vector<Cell> out;
    for (int y = 0; y < 128; ++y) {
        u128 row = b.r[y];
        while (row) {
            u64 lo = (u64)row;
            int bit;
            if (lo) {
                bit = __builtin_ctzll(lo);
            } else {
                u64 hi = (u64)(row >> 64);
                bit = 64 + __builtin_ctzll(hi);
            }
            out.push_back({bit, y});
            row &= ~(u128(1) << bit);
        }
    }
    return out;
}

static std::vector<Cell> parse_rle_simple(const std::string& rle) {
    std::vector<Cell> out;
    int x = 0, y = 0, num = 0;
    for (char ch : rle) {
        if (ch >= '0' && ch <= '9') {
            num = num * 10 + (ch - '0');
        } else if (ch == 'b' || ch == 'o') {
            int n = num ? num : 1;
            num = 0;
            if (ch == 'o') for (int i = 0; i < n; ++i) out.push_back({x + i, y});
            x += n;
        } else if (ch == '$') {
            int n = num ? num : 1;
            num = 0;
            y += n;
            x = 0;
        } else if (ch == '!') {
            break;
        }
    }
    return out;
}

// Verify on infinite BigGrid whether cells form a true-period P glider/spaceship gun
struct GunVerifyResult {
    bool is_gun = false;
    int true_period = 0;
    int dpop = 0;
};

static GunVerifyResult verify_gun_infinite(const std::vector<Cell>& init, int cand_p) {
    GunVerifyResult res;
    if (init.empty()) return res;
    int mx = init[0].x, my = init[0].y, Mx = mx, My = my;
    for (auto& c : init) {
        mx = std::min(mx, c.x); Mx = std::max(Mx, c.x);
        my = std::min(my, c.y); My = std::max(My, c.y);
    }
    int bx0 = mx - 2, by0 = my - 2, bx1 = Mx + 2, by1 = My + 2;

    BigGrid cur;
    cur.cells = init;
    cur.normalize_sort();

    // Warm up 4 periods so any emitted glider clears pad=2 cleanly
    for (int t = 0; t < 4 * cand_p; ++t) cur = cur.step();

    // Capture 5 snapshots spaced by cand_p
    std::vector<BigGrid> snaps;
    snaps.push_back(cur);
    for (int k = 0; k < 5; ++k) {
        for (int t = 0; t < cand_p; ++t) cur = cur.step();
        snaps.push_back(cur);
    }

    // Check constant positive population growth
    int d0 = (int)snaps[1].cells.size() - (int)snaps[0].cells.size();
    if (d0 <= 0) return res;
    for (int k = 1; k < 5; ++k) {
        int dk = (int)snaps[k + 1].cells.size() - (int)snaps[k].cells.size();
        if (dk != d0) return res;
    }

    // Check core returns identically at snaps[2], snaps[3], snaps[4], snaps[5]
    auto core0 = snaps[2].in_box(bx0, by0, bx1, by1);
    if (core0.empty()) return res;
    for (int k = 3; k <= 5; ++k) {
        if (snaps[k].in_box(bx0, by0, bx1, by1) != core0) return res;
    }

    // Find true fundamental period of the core (smallest t >= 1 dividing cand_p)
    BigGrid probe = snaps[2];
    int true_p = cand_p;
    for (int t = 1; t < cand_p; ++t) {
        probe = probe.step();
        if (cand_p % t == 0) {
            if (probe.in_box(bx0, by0, bx1, by1) == core0) {
                true_p = t;
                break;
            }
        }
    }

    res.is_gun = true;
    res.true_period = true_p;
    res.dpop = d0;
    return res;
}

// ---------- Shape & D4 Orientation Helpers ----------
struct Shape {
    std::string name;
    int period = 1;
    int phase = 0;
    int w = 0, h = 0;
    std::vector<Cell> cells;
    std::vector<Cell> ever_cells; // union of all phases in the same coordinate frame
};

static std::vector<Cell> normalize_cells(const std::vector<Cell>& pts) {
    if (pts.empty()) return {};
    int mx = pts[0].x, my = pts[0].y;
    for (auto& c : pts) { mx = std::min(mx, c.x); my = std::min(my, c.y); }
    std::vector<Cell> out;
    out.reserve(pts.size());
    for (auto& c : pts) out.push_back({c.x - mx, c.y - my});
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
}

static std::vector<std::vector<Cell>> unique_d4(const std::vector<Cell>& pts) {
    std::set<std::vector<Cell>> uniq;
    for (int sx : {-1, 1}) {
        for (int sy : {-1, 1}) {
            for (int sw : {0, 1}) {
                std::vector<Cell> t;
                t.reserve(pts.size());
                for (auto& c : pts) {
                    int nx = sw ? c.y : c.x;
                    int ny = sw ? c.x : c.y;
                    t.push_back({sx * nx, sy * ny});
                }
                uniq.insert(normalize_cells(t));
            }
        }
    }
    return {uniq.begin(), uniq.end()};
}

static std::vector<Shape> build_still_life_shapes(bool core_only) {
    struct RawSL { const char* name; const char* rle; };
    std::vector<RawSL> list = {
        {"block", "2o$2o!"},
        {"eater1", "2o$bo$bobo$2b2o!"},
        {"tub", "bo$obo$bo!"},
        {"boat", "2o$obo$bo!"},
        {"beehive", "b2o$o2bo$b2o!"},
        {"loaf", "b2o$o2bo$bobo$2bo!"},
        {"snake", "2obo$ob2o!"},
        {"carrier", "2o$o2bo$2b2o!"},
    };
    if (!core_only) {
        list.push_back({"pond", "b2o$o2bo$o2bo$b2o!"});
        list.push_back({"ship", "2o$obo$b2o!"});
        list.push_back({"long_boat", "b2o$obo$obo$bo!"});
        list.push_back({"barge", "bo$obo$bobo$2bo!"});
        list.push_back({"mango", "b2o$o2bo$bo2bo$2b2o!"});
        list.push_back({"eater2", "3bo$b3o$o$2o3b2o$5b2o!"});
    }
    std::vector<Shape> out;
    for (auto& sl : list) {
        auto base = parse_rle_simple(sl.rle);
        for (auto& ori : unique_d4(base)) {
            Shape s;
            s.name = sl.name;
            s.period = 1;
            s.phase = 0;
            s.cells = ori;
            s.ever_cells = ori;
            for (auto& c : ori) { s.w = std::max(s.w, c.x + 1); s.h = std::max(s.h, c.y + 1); }
            out.push_back(std::move(s));
        }
    }
    return out;
}

struct TargetHassler {
    std::string name;
    int period = 0;
    std::vector<Cell> cells;
    std::vector<std::vector<Cell>> cats;
};

struct RawSparker {
    std::string name;
    int period = 0;
    std::vector<Cell> cells;
};

static bool load_library(
    const std::string& path,
    std::vector<TargetHassler>& targets,
    std::vector<RawSparker>& sparkers
) {
    std::ifstream in(path);
    if (!in) return false;
    std::string tok;
    int nt = 0;
    in >> tok >> nt;
    if (tok != "TARGETS") return false;
    for (int i = 0; i < nt; ++i) {
        TargetHassler th;
        int ncells = 0, ncats = 0;
        in >> tok >> th.name >> th.period >> ncells >> ncats;
        for (int j = 0; j < ncells; ++j) {
            std::string pair;
            in >> pair;
            auto comma = pair.find(',');
            th.cells.push_back({std::stoi(pair.substr(0, comma)), std::stoi(pair.substr(comma + 1))});
        }
        for (int k = 0; k < ncats; ++k) {
            int kc = 0;
            in >> tok >> kc;
            std::vector<Cell> cat;
            for (int j = 0; j < kc; ++j) {
                std::string pair;
                in >> pair;
                auto comma = pair.find(',');
                cat.push_back({std::stoi(pair.substr(0, comma)), std::stoi(pair.substr(comma + 1))});
            }
            th.cats.push_back(std::move(cat));
        }
        targets.push_back(std::move(th));
    }
    int ns = 0;
    in >> tok >> ns;
    if (tok != "SPARKERS") return false;
    for (int i = 0; i < ns; ++i) {
        RawSparker sp;
        int ncells = 0;
        in >> tok >> sp.name >> sp.period >> ncells;
        for (int j = 0; j < ncells; ++j) {
            std::string pair;
            in >> pair;
            auto comma = pair.find(',');
            sp.cells.push_back({std::stoi(pair.substr(0, comma)), std::stoi(pair.substr(comma + 1))});
        }
        sparkers.push_back(std::move(sp));
    }
    return true;
}

// Expand a sparker into all (phase, D4 orientation) shapes, deduplicated,
// preserving each phase's exact full-cycle envelope `ever_cells` in the same frame!
static std::vector<Shape> expand_sparker(const RawSparker& sp) {
    // Compute full cycle of sp in fixed coordinates
    std::vector<std::vector<Cell>> cycle(sp.period);
    BigGrid cur;
    cur.cells = sp.cells;
    cur.normalize_sort();
    std::set<Cell> ever_base;
    for (int ph = 0; ph < sp.period; ++ph) {
        cycle[ph] = cur.cells;
        for (auto& c : cur.cells) ever_base.insert(c);
        cur = cur.step();
    }
    std::vector<Cell> ever_vec(ever_base.begin(), ever_base.end());

    std::set<std::vector<Cell>> seen;
    std::vector<Shape> out;
    for (int ph = 0; ph < sp.period; ++ph) {
        for (int sx : {-1, 1}) {
            for (int sy : {-1, 1}) {
                for (int sw : {0, 1}) {
                    std::vector<Cell> t, te;
                    t.reserve(cycle[ph].size());
                    te.reserve(ever_vec.size());
                    int mx = 1e9, my = 1e9;
                    for (auto& c : cycle[ph]) {
                        int nx = sx * (sw ? c.y : c.x);
                        int ny = sy * (sw ? c.x : c.y);
                        mx = std::min(mx, nx);
                        my = std::min(my, ny);
                        t.push_back({nx, ny});
                    }
                    for (auto& c : t) { c.x -= mx; c.y -= my; }
                    std::sort(t.begin(), t.end());
                    t.erase(std::unique(t.begin(), t.end()), t.end());
                    if (!seen.insert(t).second) continue;

                    for (auto& c : ever_vec) {
                        int nx = sx * (sw ? c.y : c.x) - mx;
                        int ny = sy * (sw ? c.x : c.y) - my;
                        te.push_back({nx, ny});
                    }
                    std::sort(te.begin(), te.end());
                    te.erase(std::unique(te.begin(), te.end()), te.end());

                    Shape s;
                    s.name = sp.name + "_ph" + std::to_string(ph);
                    s.period = sp.period;
                    s.phase = ph;
                    s.cells = std::move(t);
                    s.ever_cells = std::move(te);
                    for (auto& c : s.cells) { s.w = std::max(s.w, c.x + 1); s.h = std::max(s.h, c.y + 1); }
                    out.push_back(std::move(s));
                }
            }
        }
    }
    return out;
}

// Fast 128x128 gun screen: checks settling by 2*p OR 3*p, and also checks 2*p double period
static inline int fast_gun_screen(const Board128& init, const Board128& core_mask, int p) {
    Board128 cur = init;
    for (int t = 0; t < 2 * p; ++t) cur = step128(cur);
    Board128 s2 = cur;
    bool core_alive = false;
    for (int y = 0; y < 128; ++y) {
        if (s2.r[y] & core_mask.r[y]) { core_alive = true; break; }
    }
    if (!core_alive) return 0;

    for (int t = 0; t < p; ++t) cur = step128(cur);
    Board128 s3 = cur;

    if (s3.equals_masked(s2, core_mask)) {
        if (s3 != s2) {
            for (int t = 0; t < p; ++t) cur = step128(cur);
            if (cur.equals_masked(s2, core_mask) && cur != s3) return p;
        }
        return 0;
    }

    // Check s4 (3*p -> 4*p settling, or 2*p period s4 == s2)
    for (int t = 0; t < p; ++t) cur = step128(cur);
    Board128 s4 = cur;
    if (s4.equals_masked(s3, core_mask) && s4 != s3) {
        return p;
    }
    if (p <= 21 && s4.equals_masked(s2, core_mask) && s4 != s2) {
        return 2 * p;
    }
    return 0;
}

struct HitRecord {
    std::string desc;
    int period;
    int dpop;
    std::string rle;
};

static std::mutex g_log_mtx;
static std::vector<HitRecord> g_hits;
static std::atomic<uint64_t> g_tests{0};

static void record_if_verified_gun(const Board128& init, int cand_p, const std::string& desc) {
    auto cells = board_to_cells(init);
    auto vr = verify_gun_infinite(cells, cand_p);
    if (!vr.is_gun) return;
    std::string rle = cells_to_rle(cells);
    std::lock_guard<std::mutex> lk(g_log_mtx);
    g_hits.push_back({desc, vr.true_period, vr.dpop, rle});
    std::cout << "\n========================================================\n";
    std::cout << "[VERIFIED GUN!!] " << desc
              << " | TRUE PERIOD = " << vr.true_period
              << " | dpop = +" << vr.dpop << "\n";
    std::cout << rle << "\n";
    std::cout << "========================================================\n" << std::flush;
    std::ofstream fout("scripts/glider_gun/hits_log.txt", std::ios::app);
    fout << "# " << desc << " | true_p=" << vr.true_period << " | dpop=" << vr.dpop << "\n"
         << rle << "\n\n";
}

// Compute tight padded box mask around a board's live cells
static Board128 make_box_mask(const Board128& b, int pad) {
    int mx = 127, my = 127, Mx = 0, My = 0;
    for (int y = 0; y < 128; ++y) {
        if (!b.r[y]) continue;
        my = std::min(my, y);
        My = std::max(My, y);
        for (int x = 0; x < 128; ++x) {
            if ((b.r[y] >> x) & 1) { mx = std::min(mx, x); Mx = std::max(Mx, x); }
        }
    }
    Board128 m;
    int x0 = std::max(0, mx - pad), x1 = std::min(127, Mx + pad);
    int y0 = std::max(0, my - pad), y1 = std::min(127, My + pad);
    u128 rowmask = 0;
    for (int x = x0; x <= x1; ++x) rowmask |= (u128(1) << x);
    for (int y = y0; y <= y1; ++y) m.r[y] = rowmask;
    return m;
}

// Generate all legal placements of `shape` on `base_board` such that:
//   - shape does NOT touch base_board's dilated t=0 cells (no t=0 collision)
//   - shape's cells overlap `interact_mask` (so it actually intersects the target envelope)
//   - stays inside [14, 113] to keep generous glider margin
struct Placement {
    int dx, dy;
};

static std::vector<Placement> gen_placements(
    const Shape& s,
    const Board128& forbid_mask,
    const Board128& interact_mask,
    int min_x, int min_y, int max_x, int max_y
) {
    std::vector<Placement> out;
    int emx = 0, emy = 0, eMx = s.w - 1, eMy = s.h - 1;
    for (const auto& c : s.ever_cells) {
        emx = std::min(emx, c.x); eMx = std::max(eMx, c.x);
        emy = std::min(emy, c.y); eMy = std::max(eMy, c.y);
    }
    int x_lo = std::max(14, min_x - eMx);
    int x_hi = std::min(113 - s.w, max_x - emx);
    int y_lo = std::max(14, min_y - eMy);
    int y_hi = std::min(113 - s.h, max_y - emy);
    for (int dy = y_lo; dy <= y_hi; ++dy) {
        for (int dx = x_lo; dx <= x_hi; ++dx) {
            bool ok = true;
            for (const auto& c : s.cells) {
                if (forbid_mask.get(dx + c.x, dy + c.y)) { ok = false; break; }
            }
            if (!ok) continue;
            bool touches = false;
            for (const auto& c : s.ever_cells) {
                if (interact_mask.get(dx + c.x, dy + c.y)) { touches = true; break; }
            }
            if (touches) out.push_back({dx, dy});
        }
    }
    return out;
}

static void get_bbox(const Board128& b, int& mx, int& my, int& Mx, int& My) {
    mx = 127; my = 127; Mx = 0; My = 0;
    for (int y = 0; y < 128; ++y) {
        if (!b.r[y]) continue;
        my = std::min(my, y);
        My = std::max(My, y);
        for (int x = 0; x < 128; ++x) {
            if ((b.r[y] >> x) & 1) { mx = std::min(mx, x); Mx = std::max(Mx, x); }
        }
    }
}

static bool self_test() {
    // 1. Verify 38x9 true-p30 gun is DETECTED by both Board128 screen and infinite BigGrid
    std::string gun30_rle =
        "2o22bo$bo22b2o$bobo9bo5b2o4b2o$2b2o9bobo3b2o4b3o$14bobo2b2o4b2o$"
        "14bo2bo6b2o8b2o$14bobo7bo9bobo$13bobo20bo$13bo22b2o!";
    auto gun_cells = parse_rle_simple(gun30_rle);
    Board128 gb;
    for (auto& c : gun_cells) gb.set(c.x + 45, c.y + 58);
    auto gmask = make_box_mask(gb, 6);
    int scr = fast_gun_screen(gb, gmask, 30);
    auto vr = verify_gun_infinite(board_to_cells(gb), 30);

    // 2. Verify Eater1-QBS p30 oscillator is REJECTED by gun screen
    std::string qbs_rle =
        "2o$bo$bobo9bo$2b2o9bobo$14bobo$14bo2bo$14bobo$13bobo4b2o$13bo6bobo$22bo$22b2o!";
    auto qbs_cells = parse_rle_simple(qbs_rle);
    Board128 qb;
    for (auto& c : qbs_cells) qb.set(c.x + 50, c.y + 58);
    auto qmask = make_box_mask(qb, 6);
    int qscr = fast_gun_screen(qb, qmask, 30);

    bool ok = (scr == 30) && vr.is_gun && (vr.true_period == 30) && (vr.dpop == 5) && (qscr == 0);
    std::cout << "[SELF-TEST] p30 gun screen=" << scr << " inf_gun=" << vr.is_gun
              << " true_p=" << vr.true_period << " dpop=" << vr.dpop
              << " | p30 osc screen=" << qscr << " -> " << (ok ? "PASS" : "FAIL") << "\n";
    return ok;
}

int main(int argc, char** argv) {
    if (!self_test()) {
        std::cerr << "Self-test failed! Aborting.\n";
        return 1;
    }

    bool run_mode_a = true;
    bool run_mode_b = true;
    bool run_mode_c = true;
    int max_p_filter = 40;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--only-ab") run_mode_c = false;
        if (a == "--only-c") { run_mode_a = false; run_mode_b = false; }
        if (a == "--max-p" && i + 1 < argc) max_p_filter = std::stoi(argv[++i]);
    }

    std::vector<TargetHassler> targets;
    std::vector<RawSparker> raw_sparkers;
    if (!load_library("scripts/glider_gun/rles/engine_library.txt", targets, raw_sparkers)) {
        std::cerr << "Failed to load engine_library.txt\n";
        return 1;
    }
    std::cout << "Loaded " << targets.size() << " target hasslers, "
              << raw_sparkers.size() << " sparkers.\n";

    auto all_still_shapes = build_still_life_shapes(false);
    auto core_still_shapes = build_still_life_shapes(true);

    // Pre-expand all sparkers by period
    std::map<int, std::vector<Shape>> sparkers_by_p;
    for (const auto& sp : raw_sparkers) {
        auto exp = expand_sparker(sp);
        auto& vec = sparkers_by_p[sp.period];
        vec.insert(vec.end(), exp.begin(), exp.end());
    }
    std::cout << "Still-life orientations: " << all_still_shapes.size()
              << " (core: " << core_still_shapes.size() << ")\n";
    for (auto& kv : sparkers_by_p) {
        std::cout << "  Sparker p=" << kv.first << ": " << kv.second.size() << " (phase, D4) shapes\n";
    }

    const int nthreads = std::max(1, (int)std::thread::hardware_concurrency());
    std::cout << "Running on " << nthreads << " threads...\n" << std::flush;
    auto t_start = std::chrono::steady_clock::now();

    for (const auto& th : targets) {
        if (th.period > max_p_filter) continue;
        int p = th.period;

        // Center hassler at (64, 64)
        int hmx = th.cells[0].x, hmy = th.cells[0].y, hMx = hmx, hMy = hmy;
        for (auto& c : th.cells) {
            hmx = std::min(hmx, c.x); hMx = std::max(hMx, c.x);
            hmy = std::min(hmy, c.y); hMy = std::max(hMy, c.y);
        }
        int ox = 64 - (hmx + hMx) / 2;
        int oy = 64 - (hmy + hMy) / 2;

        Board128 H0;
        for (auto& c : th.cells) H0.set(c.x + ox, c.y + oy);

        // Compute full p-tick trajectory of H0, stator, rotor, and rotor dilated
        std::vector<Board128> H_states(p);
        Board128 H_ever, H_stator;
        H_states[0] = H0;
        H_ever = H0;
        H_stator = H0;
        for (int t = 1; t < p; ++t) {
            H_states[t] = step128(H_states[t - 1]);
            for (int y = 0; y < 128; ++y) {
                H_ever.r[y] |= H_states[t].r[y];
                H_stator.r[y] &= H_states[t].r[y];
            }
        }
        Board128 H_rotor;
        for (int y = 0; y < 128; ++y) H_rotor.r[y] = H_ever.r[y] & ~H_stator.r[y];
        Board128 H_rotor_d2 = H_rotor.dilate1().dilate1();
        Board128 H0_d1 = H0.dilate1();
        Board128 core_mask = make_box_mask(H_ever, 2);

        // Collect all legal perturber shapes for this period p:
        // 14 still lifes + all divisor sparkers (d | p, d >= 2, d < p; plus d == p if compact)
        std::vector<const Shape*> perturbers;
        for (const auto& s : all_still_shapes) perturbers.push_back(&s);
        for (auto& kv : sparkers_by_p) {
            int d = kv.first;
            if (p % d == 0) {
                for (const auto& s : kv.second) perturbers.push_back(&s);
            }
        }

        auto t0 = std::chrono::steady_clock::now();
        uint64_t tests_before = g_tests.load();

        // ==================== MODE A: External Addition ====================
        if (run_mode_a) {
            int rx0, ry0, rx1, ry1;
            get_bbox(H_rotor_d2, rx0, ry0, rx1, ry1);

            std::atomic<size_t> idx{0};
            auto worker_a = [&]() {
                while (true) {
                    size_t i = idx.fetch_add(1);
                    if (i >= perturbers.size()) break;
                    const Shape& s = *perturbers[i];
                    auto pls = gen_placements(s, H0_d1, H_rotor_d2, rx0, ry0, rx1, ry1);
                    for (const auto& pl : pls) {
                        Board128 cand = H0;
                        Board128 cmask = core_mask;
                        for (const auto& c : s.cells) {
                            cand.set(pl.dx + c.x, pl.dy + c.y);
                        }
                        // Extend core_mask to cover perturber + 2 cells
                        int px0 = std::max(0, pl.dx - 2), px1 = std::min(127, pl.dx + s.w + 1);
                        int py0 = std::max(0, pl.dy - 2), py1 = std::min(127, pl.dy + s.h + 1);
                        u128 rmask = 0;
                        for (int x = px0; x <= px1; ++x) rmask |= (u128(1) << x);
                        for (int y = py0; y <= py1; ++y) cmask.r[y] |= rmask;

                        g_tests.fetch_add(1, std::memory_order_relaxed);
                        int hit_p = fast_gun_screen(cand, cmask, p);
                        if (hit_p > 0) {
                            record_if_verified_gun(
                                cand, hit_p,
                                "ModeA " + th.name + " + " + s.name
                            );
                        }
                    }
                }
            };
            std::vector<std::thread> threads;
            for (int t = 0; t < nthreads; ++t) threads.emplace_back(worker_a);
            for (auto& thd : threads) thd.join();
        }

        // ==================== MODE B: Single-Catalyst Removal + Replacement ====================
        if (run_mode_b && !th.cats.empty()) {
            // Deduplicate symmetry-equivalent catalyst removals by checking canonical post-removal evolution
            std::set<std::vector<Cell>> seen_removals;
            for (size_t ci = 0; ci < th.cats.size(); ++ci) {
                Board128 Hm = H0;
                Board128 cat_b;
                for (auto& c : th.cats[ci]) {
                    int x = c.x + ox, y = c.y + oy;
                    Hm.r[y] &= ~(u128(1) << x);
                    cat_b.set(x, y);
                }

                // Deduplicate identical symmetry removals via D4 canonical of Hm
                auto hm_cells = board_to_cells(Hm);
                auto d4s = unique_d4(hm_cells);
                if (!seen_removals.insert(d4s[0]).second) continue;

                // Test pure removal first!
                g_tests.fetch_add(1, std::memory_order_relaxed);
                int hit0 = fast_gun_screen(Hm, core_mask, p);
                if (hit0 > 0) {
                    record_if_verified_gun(
                        Hm, hit0,
                        "ModeB-pure-remove " + th.name + " -cat" + std::to_string(ci)
                    );
                }

                // Compute difference envelope over 1 full period (where Hm diverges from H0)
                Board128 diff_env = cat_b;
                Board128 cur = Hm;
                for (int t = 1; t < p; ++t) {
                    cur = step128(cur);
                    for (int y = 0; y < 128; ++y) {
                        diff_env.r[y] |= (cur.r[y] ^ H_states[t].r[y]);
                    }
                }
                Board128 diff_d2 = diff_env.dilate1().dilate1();
                Board128 Hm_d1 = Hm.dilate1();
                int dx0, dy0, dx1, dy1;
                get_bbox(diff_d2, dx0, dy0, dx1, dy1);

                std::atomic<size_t> idx{0};
                auto worker_b = [&]() {
                    while (true) {
                        size_t i = idx.fetch_add(1);
                        if (i >= perturbers.size()) break;
                        const Shape& s = *perturbers[i];
                        auto pls = gen_placements(s, Hm_d1, diff_d2, dx0, dy0, dx1, dy1);
                        for (const auto& pl : pls) {
                            Board128 cand = Hm;
                            Board128 cmask = core_mask;
                            for (const auto& c : s.cells) {
                                cand.set(pl.dx + c.x, pl.dy + c.y);
                            }
                            int px0 = std::max(0, pl.dx - 2), px1 = std::min(127, pl.dx + s.w + 1);
                            int py0 = std::max(0, pl.dy - 2), py1 = std::min(127, pl.dy + s.h + 1);
                            u128 rmask = 0;
                            for (int x = px0; x <= px1; ++x) rmask |= (u128(1) << x);
                            for (int y = py0; y <= py1; ++y) cmask.r[y] |= rmask;

                            g_tests.fetch_add(1, std::memory_order_relaxed);
                            int hit_p = fast_gun_screen(cand, cmask, p);
                            if (hit_p > 0) {
                                record_if_verified_gun(
                                    cand, hit_p,
                                    "ModeB " + th.name + " -cat" + std::to_string(ci) + " +" + s.name
                                );
                            }
                        }
                    }
                };
                std::vector<std::thread> threads;
                for (int t = 0; t < nthreads; ++t) threads.emplace_back(worker_b);
                for (auto& thd : threads) thd.join();
            }
        }

        // ==================== MODE C: Depth-2 Still-Life Replacement ====================
        // Focus on prime & key open targets p in {16, 18, 19, 21, 22, 23, 25, 29, 31, 34, 37}
        if (run_mode_c && !th.cats.empty() && p <= 37) {
            std::set<std::vector<Cell>> seen_removals;
            for (size_t ci = 0; ci < th.cats.size(); ++ci) {
                Board128 Hm = H0;
                Board128 cat_b;
                for (auto& c : th.cats[ci]) {
                    int x = c.x + ox, y = c.y + oy;
                    Hm.r[y] &= ~(u128(1) << x);
                    cat_b.set(x, y);
                }
                auto d4s = unique_d4(board_to_cells(Hm));
                if (!seen_removals.insert(d4s[0]).second) continue;

                // Difference envelope over p ticks
                Board128 diff_env = cat_b;
                Board128 cur = Hm;
                for (int t = 1; t < p; ++t) {
                    cur = step128(cur);
                    for (int y = 0; y < 128; ++y) {
                        diff_env.r[y] |= (cur.r[y] ^ H_states[t].r[y]);
                    }
                }
                Board128 diff_d2 = diff_env.dilate1().dilate1();
                Board128 Hm_d1 = Hm.dilate1();
                int dx0, dy0, dx1, dy1;
                get_bbox(diff_d2, dx0, dy0, dx1, dy1);

                // Stage C1: Find all core still-life placements `cat1` that are perturbed
                // within ticks [1..p] and locally recover (intact + clean halo) within ticks [1..p+12]
                struct C1Cand {
                    int shape_idx;
                    int dx, dy;
                    int score; // smaller diff from H0 at tick p inside core_mask = better
                    Board128 cat_board;
                };
                std::vector<C1Cand> c1_all;
                std::mutex c1_mtx;

                std::atomic<size_t> idx1{0};
                auto worker_c1 = [&]() {
                    std::vector<C1Cand> local;
                    while (true) {
                        size_t si = idx1.fetch_add(1);
                        if (si >= core_still_shapes.size()) break;
                        const Shape& s = core_still_shapes[si];
                        auto pls = gen_placements(s, Hm_d1, diff_d2, dx0, dy0, dx1, dy1);
                        for (const auto& pl : pls) {
                            Board128 cb;
                            for (const auto& c : s.cells) cb.set(pl.dx + c.x, pl.dy + c.y);
                            Board128 cb_d1 = cb.dilate1();
                            Board128 cb_halo;
                            for (int y = 0; y < 128; ++y) cb_halo.r[y] = cb_d1.r[y] & ~cb.r[y];

                            Board128 st = Hm;
                            st.or_with(cb);
                            bool hit = false;
                            bool rec = false;
                            int rec_streak = 0;
                            int diff_at_p = 9999;
                            int limit_t = p + 10;
                            for (int t = 1; t <= limit_t; ++t) {
                                st = step128(st);
                                bool intact = st.contains(cb) && st.disjoint(cb_halo);
                                if (!hit && !intact) hit = true;
                                else if (hit && intact) {
                                    rec_streak++;
                                    if (rec_streak >= 2) rec = true;
                                } else if (hit && !intact) {
                                    rec_streak = 0;
                                }
                                if (t == p) {
                                    int d = 0;
                                    for (int y = 0; y < 128; ++y) {
                                        u128 df = (st.r[y] ^ (H0.r[y] | cb.r[y])) & core_mask.r[y];
                                        d += __builtin_popcountll((u64)df) + __builtin_popcountll((u64)(df >> 64));
                                    }
                                    diff_at_p = d;
                                }
                            }
                            if (hit && rec) {
                                local.push_back({(int)si, pl.dx, pl.dy, diff_at_p, cb});
                            }
                        }
                    }
                    std::lock_guard<std::mutex> lk(c1_mtx);
                    c1_all.insert(c1_all.end(), local.begin(), local.end());
                };
                std::vector<std::thread> th1;
                for (int t = 0; t < nthreads; ++t) th1.emplace_back(worker_c1);
                for (auto& thd : th1) thd.join();

                // Sort by lowest diff_at_p and take top 250 for Stage C2
                std::sort(c1_all.begin(), c1_all.end(), [](const C1Cand& a, const C1Cand& b) {
                    return a.score < b.score;
                });
                if (c1_all.size() > 250) c1_all.resize(250);

                // Stage C2: For each surviving cat1, try adding cat2 from core still lifes
                std::atomic<size_t> idx2{0};
                auto worker_c2 = [&]() {
                    while (true) {
                        size_t k = idx2.fetch_add(1);
                        if (k >= c1_all.size()) break;
                        const auto& c1 = c1_all[k];
                        Board128 B1 = Hm;
                        B1.or_with(c1.cat_board);
                        Board128 B1_d1 = B1.dilate1();

                        // Compute remaining diff envelope of B1 vs H0 over p ticks
                        Board128 d2_env = cat_b;
                        Board128 cur2 = B1;
                        for (int t = 1; t < p; ++t) {
                            cur2 = step128(cur2);
                            for (int y = 0; y < 128; ++y) {
                                d2_env.r[y] |= ((cur2.r[y] ^ H_states[t].r[y]) & ~c1.cat_board.r[y]);
                            }
                        }
                        Board128 d2_d2 = d2_env.dilate1().dilate1();
                        int ex0, ey0, ex1, ey1;
                        get_bbox(d2_d2, ex0, ey0, ex1, ey1);

                        for (size_t si2 = 0; si2 < core_still_shapes.size(); ++si2) {
                            const Shape& s2 = core_still_shapes[si2];
                            auto pls2 = gen_placements(s2, B1_d1, d2_d2, ex0, ey0, ex1, ey1);
                            for (const auto& pl2 : pls2) {
                                Board128 cand = B1;
                                for (const auto& c : s2.cells) cand.set(pl2.dx + c.x, pl2.dy + c.y);
                                g_tests.fetch_add(1, std::memory_order_relaxed);
                                int hit_p = fast_gun_screen(cand, core_mask, p);
                                if (hit_p > 0) {
                                    record_if_verified_gun(
                                        cand, hit_p,
                                        "ModeC " + th.name + " -cat" + std::to_string(ci) +
                                        " +" + core_still_shapes[c1.shape_idx].name +
                                        " +" + s2.name
                                    );
                                }
                            }
                        }
                    }
                };
                std::vector<std::thread> th2;
                for (int t = 0; t < nthreads; ++t) th2.emplace_back(worker_c2);
                for (auto& thd : th2) thd.join();
            }
        }

        auto t1 = std::chrono::steady_clock::now();
        double dt = std::chrono::duration<double>(t1 - t0).count();
        uint64_t tested = g_tests.load() - tests_before;
        std::cout << "[DONE] p=" << std::setw(2) << p << " " << std::left << std::setw(34)
                  << th.name.substr(0, 34) << std::right
                  << " | cats=" << std::setw(2) << th.cats.size()
                  << " | pert=" << std::setw(4) << perturbers.size()
                  << " | tests=" << std::setw(9) << tested
                  << " | " << std::fixed << std::setprecision(1) << dt << "s"
                  << " | hits=" << g_hits.size() << "\n" << std::flush;
    }

    double total_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cout << "\nFinished all targets in " << std::fixed << std::setprecision(1) << total_s
              << "s | Total tests = " << g_tests.load()
              << " | Verified guns = " << g_hits.size() << "\n";
    return 0;
}
