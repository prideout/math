// 128x128 11-thread CRT Cross-Period Spark-Collision Glider Gun Synthesizer
// Exploits the Chinese Remainder Theorem: when colliding oscillators of periods pA and pB
// with P = lcm(pA, pB), only g = gcd(pA, pB) distinct relative phase offsets exist!
// Targets true-period guns at P in {14, 15, 16, 18, 20, 21, 22, 24, 28, 30}.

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
    void clear() { for (int i = 0; i < 128; ++i) r[i] = 0; }
    inline void set(int x, int y) {
        if ((unsigned)x < 128u && (unsigned)y < 128u) r[y] |= (u128(1) << x);
    }
    inline bool get(int x, int y) const {
        if ((unsigned)x >= 128u || (unsigned)y >= 128u) return false;
        return (r[y] >> x) & 1;
    }
    inline bool operator==(const Board128& o) const {
        for (int i = 0; i < 128; ++i) if (r[i] != o.r[i]) return false;
        return true;
    }
    inline bool operator!=(const Board128& o) const { return !(*this == o); }
    inline bool equals_masked(const Board128& o, const Board128& mask) const {
        for (int i = 0; i < 128; ++i) if (((r[i] ^ o.r[i]) & mask.r[i]) != 0) return false;
        return true;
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

        u128 ab0 = a0 ^ b0;
        u128 sum0 = ab0 ^ c0;
        u128 cry0 = (a0 & b0) | (ab0 & c0);

        u128 ab1 = a1 ^ b1;
        u128 sum1a = ab1 ^ c1;
        u128 cry1a = (a1 & b1) | (ab1 & c1);

        u128 bit1 = sum1a ^ cry0;
        u128 c1b = sum1a & cry0;
        u128 bit2 = cry1a ^ c1b;
        u128 bit3 = cry1a & c1b;

        u128 t3 = (~bit3) & (~bit2) & bit1 & sum0;
        u128 t4 = (~bit3) & bit2 & (~bit1) & (~sum0);
        out.r[y] = t3 | (t4 & b.r[y]);
    }
    return out;
}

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
            for (int dx = -1; dx <= 1; ++dx)
                for (int dy = -1; dy <= 1; ++dy)
                    if (dx == 0 && dy == 0) cnt[pack_xy(c.x, c.y)] |= 16;
                    else cnt[pack_xy(c.x + dx, c.y + dy)] += 1;
        }
        BigGrid nxt;
        nxt.cells.reserve(cells.size() + 32);
        for (const auto& kv : cnt) {
            uint8_t v = kv.second;
            int n = v & 15;
            if (n == 3 || (n == 2 && (v & 16))) {
                nxt.cells.push_back({(int)(int32_t)(kv.first >> 32), (int)(int32_t)(kv.first & 0xFFFFFFFFu)});
            }
        }
        nxt.normalize_sort();
        return nxt;
    }
    std::vector<Cell> in_box(int x0, int y0, int x1, int y1) const {
        std::vector<Cell> out;
        for (const auto& c : cells)
            if (c.x >= x0 && c.x <= x1 && c.y >= y0 && c.y <= y1) out.push_back(c);
        return out;
    }
};

static std::vector<Cell> board_to_cells(const Board128& b) {
    std::vector<Cell> out;
    for (int y = 0; y < 128; ++y) {
        u128 row = b.r[y];
        while (row) {
            u64 lo = (u64)row;
            int bit = lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((u64)(row >> 64));
            out.push_back({bit, y});
            row &= ~(u128(1) << bit);
        }
    }
    return out;
}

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
    for (int t = 0; t < 4 * cand_p; ++t) cur = cur.step();

    std::vector<BigGrid> snaps;
    snaps.push_back(cur);
    for (int k = 0; k < 5; ++k) {
        for (int t = 0; t < cand_p; ++t) cur = cur.step();
        snaps.push_back(cur);
    }
    int d0 = (int)snaps[1].cells.size() - (int)snaps[0].cells.size();
    if (d0 <= 0) return res;
    for (int k = 1; k < 5; ++k) {
        if ((int)snaps[k + 1].cells.size() - (int)snaps[k].cells.size() != d0) return res;
    }
    auto core0 = snaps[1].in_box(bx0, by0, bx1, by1);
    if (core0.empty()) return res;
    for (int k = 2; k <= 5; ++k) {
        if (snaps[k].in_box(bx0, by0, bx1, by1) != core0) return res;
    }
    BigGrid probe = snaps[1];
    int true_p = cand_p;
    for (int t = 1; t < cand_p; ++t) {
        probe = probe.step();
        if (cand_p % t == 0 && probe.in_box(bx0, by0, bx1, by1) == core0) {
            true_p = t;
            break;
        }
    }
    res.is_gun = true;
    res.true_period = true_p;
    res.dpop = d0;
    return res;
}

static Board128 make_box_mask(const Board128& b, int pad) {
    int mx = 127, my = 127, Mx = 0, My = 0;
    for (int y = 0; y < 128; ++y) {
        if (!b.r[y]) continue;
        my = std::min(my, y); My = std::max(My, y);
        for (int x = 0; x < 128; ++x)
            if ((b.r[y] >> x) & 1) { mx = std::min(mx, x); Mx = std::max(Mx, x); }
    }
    Board128 m;
    int x0 = std::max(0, mx - pad), x1 = std::min(127, Mx + pad);
    int y0 = std::max(0, my - pad), y1 = std::min(127, My + pad);
    u128 rowmask = 0;
    for (int x = x0; x <= x1; ++x) rowmask |= (u128(1) << x);
    for (int y = y0; y <= y1; ++y) m.r[y] = rowmask;
    return m;
}

static void get_bbox(const Board128& b, int& mx, int& my, int& Mx, int& My) {
    mx = 127; my = 127; Mx = 0; My = 0;
    for (int y = 0; y < 128; ++y) {
        if (!b.r[y]) continue;
        my = std::min(my, y); My = std::max(My, y);
        for (int x = 0; x < 128; ++x)
            if ((b.r[y] >> x) & 1) { mx = std::min(mx, x); Mx = std::max(Mx, x); }
    }
}

static inline int fast_gun_screen(const Board128& init, const Board128& core_mask, int p) {
    Board128 cur = init;
    for (int t = 0; t < 2 * p; ++t) cur = step128(cur);
    Board128 s2 = cur;
    bool core_alive = false;
    for (int y = 0; y < 128; ++y) if (s2.r[y] & core_mask.r[y]) { core_alive = true; break; }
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
    for (int t = 0; t < p; ++t) cur = step128(cur);
    Board128 s4 = cur;
    if (s4.equals_masked(s3, core_mask) && s4 != s3) return p;
    return 0;
}

struct Osc {
    std::string name;
    int period = 0;
    std::vector<Cell> cells;
    // Precomputed centered at (52, 64)
    Board128 A0, A0_d1, A_rotor_d2, A_stator_d1;
    int rx0, ry0, rx1, ry1;
    // Precomputed cycle in local coords
    std::vector<std::vector<Cell>> cycle;
    std::vector<Cell> rotor_local;
    std::vector<Cell> stator_local;
};

struct OrientedB {
    int phase;
    int w, h;
    std::vector<Cell> cells;
    std::vector<Cell> rotor;
    std::vector<Cell> stator;
};

static std::vector<OrientedB> expand_B_crt(const Osc& B, int max_phases) {
    std::set<std::vector<Cell>> seen;
    std::vector<OrientedB> out;
    int np = std::min(max_phases, B.period);
    for (int ph = 0; ph < np; ++ph) {
        const auto& base = B.cycle[ph];
        for (int sx : {-1, 1}) {
            for (int sy : {-1, 1}) {
                for (int sw : {0, 1}) {
                    std::vector<Cell> t;
                    int mx = 1e9, my = 1e9;
                    for (auto& c : base) {
                        int nx = sx * (sw ? c.y : c.x);
                        int ny = sy * (sw ? c.x : c.y);
                        mx = std::min(mx, nx); my = std::min(my, ny);
                        t.push_back({nx, ny});
                    }
                    for (auto& c : t) { c.x -= mx; c.y -= my; }
                    std::sort(t.begin(), t.end());
                    if (!seen.insert(t).second) continue;

                    OrientedB ob;
                    ob.phase = ph;
                    ob.w = 0; ob.h = 0;
                    for (auto& c : t) { ob.w = std::max(ob.w, c.x + 1); ob.h = std::max(ob.h, c.y + 1); }
                    ob.cells = std::move(t);
                    for (auto& c : B.rotor_local)
                        ob.rotor.push_back({sx * (sw ? c.y : c.x) - mx, sy * (sw ? c.x : c.y) - my});
                    for (auto& c : B.stator_local)
                        ob.stator.push_back({sx * (sw ? c.y : c.x) - mx, sy * (sw ? c.x : c.y) - my});
                    out.push_back(std::move(ob));
                }
            }
        }
    }
    return out;
}

static bool load_pool(const std::string& path, std::vector<Osc>& oscs) {
    std::ifstream in(path);
    if (!in) return false;
    std::string tok;
    int n = 0;
    in >> tok >> n;
    if (tok != "OSCS") return false;
    for (int i = 0; i < n; ++i) {
        Osc o;
        int nc = 0;
        in >> tok >> o.name >> o.period >> nc;
        for (int j = 0; j < nc; ++j) {
            std::string pair; in >> pair;
            auto cm = pair.find(',');
            o.cells.push_back({std::stoi(pair.substr(0, cm)), std::stoi(pair.substr(cm + 1))});
        }
        // Precompute full cycle & stator/rotor
        BigGrid cur; cur.cells = o.cells; cur.normalize_sort();
        o.cycle.resize(o.period);
        std::set<Cell> ever, stat(cur.cells.begin(), cur.cells.end());
        for (int t = 0; t < o.period; ++t) {
            o.cycle[t] = cur.cells;
            for (auto& c : cur.cells) ever.insert(c);
            std::set<Cell> next_stat;
            for (auto& c : cur.cells) if (stat.count(c)) next_stat.insert(c);
            stat = std::move(next_stat);
            cur = cur.step();
        }
        for (auto& c : ever) {
            if (stat.count(c)) o.stator_local.push_back(c);
            else o.rotor_local.push_back(c);
        }
        // Centered at (52, 64)
        int mx = o.cells[0].x, my = o.cells[0].y, Mx = mx, My = my;
        for (auto& c : o.cells) {
            mx = std::min(mx, c.x); Mx = std::max(Mx, c.x);
            my = std::min(my, c.y); My = std::max(My, c.y);
        }
        int ox = 52 - (mx + Mx) / 2, oy = 64 - (my + My) / 2;
        for (auto& c : o.cells) o.A0.set(c.x + ox, c.y + oy);
        Board128 rot, st;
        for (auto& c : o.rotor_local) rot.set(c.x + ox, c.y + oy);
        for (auto& c : o.stator_local) st.set(c.x + ox, c.y + oy);
        o.A0_d1 = o.A0.dilate1();
        o.A_rotor_d2 = rot.dilate1().dilate1();
        o.A_stator_d1 = st.dilate1();
        get_bbox(o.A_rotor_d2, o.rx0, o.ry0, o.rx1, o.ry1);
        oscs.push_back(std::move(o));
    }
    return true;
}

static std::mutex g_mtx;
static std::atomic<uint64_t> g_tests{0};
static int g_hits = 0;
static std::map<int, int> g_hits_by_p;

int main() {
    std::vector<Osc> oscs;
    if (!load_pool("scripts/glider_gun/rles/lcm_pool.txt", oscs)) {
        std::cerr << "Failed to load lcm_pool.txt\n";
        return 1;
    }
    std::map<int, std::vector<int>> by_p;
    for (int i = 0; i < (int)oscs.size(); ++i) by_p[oscs[i].period].push_back(i);

    // Target period pairs (pA, pB) -> P = lcm(pA, pB)
    std::vector<std::pair<int, int>> pair_types = {
        {2, 7},   // P = 14 (gcd=1)
        {3, 5},   // P = 15 (gcd=1)
        {2, 9},   // P = 18 (gcd=1)  <-- OPEN TARGET p=18!
        {6, 9},   // P = 18 (gcd=3)  <-- OPEN TARGET p=18!
        {4, 5},   // P = 20 (gcd=1)
        {3, 7},   // P = 21 (gcd=1)  <-- OPEN TARGET p=21!
        {2, 11},  // P = 22 (gcd=1)
        {3, 8},   // P = 24 (gcd=1)
        {14, 14}, // P = 14 (cross-pairs)
        {15, 15}, // P = 15 (cross-pairs)
        {16, 16}, // P = 16 (cross-pairs)
        {18, 9},  // P = 18
        {18, 6},  // P = 18
        {21, 7},  // P = 21
        {21, 3},  // P = 21
    };

    const int nthreads = std::max(1, (int)std::thread::hardware_concurrency());
    std::cout << "Loaded " << oscs.size() << " oscillators. Running CRT spark-collision search on "
              << nthreads << " threads...\n" << std::flush;
    auto t_start = std::chrono::steady_clock::now();

    for (auto [pA, pB] : pair_types) {
        if (!by_p.count(pA) || !by_p.count(pB)) continue;
        int P = std::lcm(pA, pB);
        int g = std::gcd(pA, pB);

        // Build pair job list (for pA == pB, take i <= j and cap for speed)
        struct Job { int ia, ib; };
        std::vector<Job> jobs;
        const auto& vA = by_p[pA];
        const auto& vB = by_p[pB];
        int capA = (pA == pB && pA >= 14) ? std::min((int)vA.size(), 10) : (int)vA.size();
        int capB = (pA == pB && pA >= 14) ? std::min((int)vB.size(), 10) : (int)vB.size();
        for (int i = 0; i < capA; ++i) {
            int j0 = (pA == pB) ? i : 0;
            for (int j = j0; j < capB; ++j) jobs.push_back({vA[i], vB[j]});
        }

        // Pre-expand B oscillators with exactly `g` CRT phases!
        std::unordered_map<int, std::vector<OrientedB>> B_cache;
        for (int j = 0; j < capB; ++j) {
            int ib = vB[j];
            B_cache[ib] = expand_B_crt(oscs[ib], g);
        }

        auto t0 = std::chrono::steady_clock::now();
        uint64_t tb = g_tests.load();
        int hits_before = g_hits;

        std::atomic<size_t> jidx{0};
        auto worker = [&]() {
            while (true) {
                size_t k = jidx.fetch_add(1);
                if (k >= jobs.size()) break;
                const Osc& A = oscs[jobs[k].ia];
                const Osc& B = oscs[jobs[k].ib];
                const auto& B_list = B_cache[jobs[k].ib];

                for (const auto& ob : B_list) {
                    int rmx = 0, rmy = 0, rMx = ob.w - 1, rMy = ob.h - 1;
                    for (const auto& c : ob.rotor) {
                        rmx = std::min(rmx, c.x); rMx = std::max(rMx, c.x);
                        rmy = std::min(rmy, c.y); rMy = std::max(rMy, c.y);
                    }
                    int x_lo = std::max(14, A.rx0 - rMx);
                    int x_hi = std::min(113 - ob.w, A.rx1 - rmx);
                    int y_lo = std::max(14, A.ry0 - rMy);
                    int y_hi = std::min(113 - ob.h, A.ry1 - rmy);

                    for (int dy = y_lo; dy <= y_hi; ++dy) {
                        for (int dx = x_lo; dx <= x_hi; ++dx) {
                            bool ok = true;
                            for (const auto& c : ob.cells) {
                                if (A.A0_d1.get(dx + c.x, dy + c.y)) { ok = false; break; }
                            }
                            if (!ok) continue;
                            // Must touch A's rotor_d2 with B's rotor
                            bool touches = false;
                            for (const auto& c : ob.rotor) {
                                if (A.A_rotor_d2.get(dx + c.x, dy + c.y)) { touches = true; break; }
                            }
                            if (!touches) continue;
                            // Avoid B's stator touching A's stator
                            bool stat_clash = false;
                            for (const auto& c : ob.stator) {
                                if (A.A_stator_d1.get(dx + c.x, dy + c.y)) { stat_clash = true; break; }
                            }
                            if (stat_clash) continue;

                            Board128 cand = A.A0;
                            for (const auto& c : ob.cells) cand.set(dx + c.x, dy + c.y);
                            Board128 cmask = make_box_mask(cand, 2);

                            g_tests.fetch_add(1, std::memory_order_relaxed);
                            int hit_p = fast_gun_screen(cand, cmask, P);
                            if (hit_p > 0) {
                                auto cells = board_to_cells(cand);
                                auto vr = verify_gun_infinite(cells, hit_p);
                                if (vr.is_gun && vr.true_period == P) {
                                    std::string rle = cells_to_rle(cells);
                                    std::lock_guard<std::mutex> lk(g_mtx);
                                    g_hits++;
                                    g_hits_by_p[vr.true_period]++;
                                    if (g_hits_by_p[vr.true_period] <= 5) {
                                        std::cout << "\n========================================================\n";
                                        std::cout << "[VERIFIED LCM GUN!!] (" << pA << "+" << pB << "->p" << P << ") "
                                                  << A.name << " + " << B.name << " ph=" << ob.phase
                                                  << " | TRUE_P=" << vr.true_period << " | dpop=+" << vr.dpop << "\n";
                                        std::cout << rle << "\n";
                                        std::cout << "========================================================\n" << std::flush;
                                    }
                                    std::ofstream fout("scripts/glider_gun/lcm_hits_log.txt", std::ios::app);
                                    fout << "# (" << pA << "+" << pB << "->p" << P << ") "
                                         << A.name << " + " << B.name << " ph=" << ob.phase
                                         << " true_p=" << vr.true_period << " dpop=" << vr.dpop << "\n"
                                         << rle << "\n\n";
                                }
                            }
                        }
                    }
                }
            }
        };

        std::vector<std::thread> ths;
        for (int t = 0; t < nthreads; ++t) ths.emplace_back(worker);
        for (auto& th : ths) th.join();

        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "[DONE] (" << std::setw(2) << pA << " + " << std::setw(2) << pB
                  << " -> p=" << std::setw(2) << P << ", gcd=" << std::setw(2) << g << ")"
                  << " | jobs=" << std::setw(4) << jobs.size()
                  << " | tests=" << std::setw(9) << (g_tests.load() - tb)
                  << " | " << std::fixed << std::setprecision(1) << dt << "s"
                  << " | new_hits=" << (g_hits - hits_before) << "\n" << std::flush;
    }

    double total_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cout << "\nFinished all CRT spark collisions in " << std::fixed << std::setprecision(1)
              << total_s << "s | Total tests=" << g_tests.load()
              << " | Verified guns=" << g_hits << "\n";
    for (auto& kv : g_hits_by_p) {
        std::cout << "  TRUE PERIOD " << kv.first << ": " << kv.second << " verified guns\n";
    }
    return 0;
}
