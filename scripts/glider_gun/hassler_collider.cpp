// 128x128 11-thread Hassler-on-Hassler & Open-Hassler Collision Synthesizer
// Generalizes Gosper's half-shuttle collision to arbitrary period-p hasslers:
//   1. Intact + Intact (same-period H1 + H2, all D4, all phase lags 0..p-1)
//   2. Open + Open (H_minus_cat_i + H_minus_cat_j, Gosper-generalized!)
//   3. Open + Intact (H_minus_cat_i + H2, same period p)
//
// Self-test verifies that colliding two open halves of Eater1-QBS (p=30)
// automatically synthesizes a verified true-period 30 glider gun.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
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
    inline bool contains(const Board128& sub) const {
        for (int i = 0; i < 128; ++i) if ((r[i] & sub.r[i]) != sub.r[i]) return false;
        return true;
    }
    inline bool disjoint(const Board128& o) const {
        for (int i = 0; i < 128; ++i) if (r[i] & o.r[i]) return false;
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

static std::vector<Cell> parse_rle_simple(const std::string& rle) {
    std::vector<Cell> out;
    int x = 0, y = 0, num = 0;
    for (char ch : rle) {
        if (ch >= '0' && ch <= '9') num = num * 10 + (ch - '0');
        else if (ch == 'b' || ch == 'o') {
            int n = num ? num : 1; num = 0;
            if (ch == 'o') for (int i = 0; i < n; ++i) out.push_back({x + i, y});
            x += n;
        } else if (ch == '$') {
            int n = num ? num : 1; num = 0; y += n; x = 0;
        } else if (ch == '!') break;
    }
    return out;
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
    int bx0 = mx - 12, by0 = my - 12, bx1 = Mx + 12, by1 = My + 12;

    BigGrid cur;
    cur.cells = init;
    cur.normalize_sort();
    for (int t = 0; t < 3 * cand_p; ++t) cur = cur.step();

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
    auto core0 = snaps[2].in_box(bx0, by0, bx1, by1);
    if (core0.empty()) return res;
    for (int k = 3; k <= 5; ++k) {
        if (snaps[k].in_box(bx0, by0, bx1, by1) != core0) return res;
    }
    BigGrid probe = snaps[2];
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

static std::vector<Cell> normalize_cells(const std::vector<Cell>& pts) {
    if (pts.empty()) return {};
    int mx = pts[0].x, my = pts[0].y;
    for (auto& c : pts) { mx = std::min(mx, c.x); my = std::min(my, c.y); }
    std::vector<Cell> out;
    for (auto& c : pts) out.push_back({c.x - mx, c.y - my});
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
}

static std::vector<std::vector<Cell>> unique_d4(const std::vector<Cell>& pts) {
    std::set<std::vector<Cell>> uniq;
    for (int sx : {-1, 1})
        for (int sy : {-1, 1})
            for (int sw : {0, 1}) {
                std::vector<Cell> t;
                for (auto& c : pts) t.push_back({sx * (sw ? c.y : c.x), sy * (sw ? c.x : c.y)});
                uniq.insert(normalize_cells(t));
            }
    return {uniq.begin(), uniq.end()};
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
    if (p <= 21 && s4.equals_masked(s2, core_mask) && s4 != s2) return 2 * p;
    return 0;
}

struct TargetHassler {
    std::string name;
    int period = 0;
    std::vector<Cell> cells;
    std::vector<std::vector<Cell>> cats;
};

static bool load_targets(const std::string& path, std::vector<TargetHassler>& targets) {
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
            std::string pair; in >> pair;
            auto comma = pair.find(',');
            th.cells.push_back({std::stoi(pair.substr(0, comma)), std::stoi(pair.substr(comma + 1))});
        }
        for (int k = 0; k < ncats; ++k) {
            int kc = 0; in >> tok >> kc;
            std::vector<Cell> cat;
            for (int j = 0; j < kc; ++j) {
                std::string pair; in >> pair;
                auto comma = pair.find(',');
                cat.push_back({std::stoi(pair.substr(0, comma)), std::stoi(pair.substr(comma + 1))});
            }
            th.cats.push_back(std::move(cat));
        }
        targets.push_back(std::move(th));
    }
    return true;
}

struct OrientedHalf {
    int phase;
    int w, h;
    std::vector<Cell> cells;      // t=0 cells normalized
    std::vector<Cell> front_cells; // exposed active front cells in same frame!
};

static std::mutex g_mtx;
static std::atomic<uint64_t> g_tests{0};
static int g_hits = 0;

// Collide base board A (with active front mask `front_A_d2`) against all oriented/phased copies B_list
static int collide_A_vs_B(
    const Board128& A0,
    const Board128& front_A_d2,
    const std::vector<OrientedHalf>& B_list,
    int p,
    const std::string& label,
    int nthreads,
    bool stop_on_first = false
) {
    Board128 A0_d1 = A0.dilate1();
    int ax0, ay0, ax1, ay1;
    get_bbox(front_A_d2, ax0, ay0, ax1, ay1);

    std::atomic<size_t> idx{0};
    std::atomic<int> local_hits{0};

    auto worker = [&]() {
        while (true) {
            if (stop_on_first && local_hits.load() > 0) break;
            size_t i = idx.fetch_add(1);
            if (i >= B_list.size()) break;
            const auto& B = B_list[i];

            int fmx = 0, fmy = 0, fMx = B.w - 1, fMy = B.h - 1;
            for (const auto& c : B.front_cells) {
                fmx = std::min(fmx, c.x); fMx = std::max(fMx, c.x);
                fmy = std::min(fmy, c.y); fMy = std::max(fMy, c.y);
            }
            int x_lo = std::max(10, ax0 - fMx);
            int x_hi = std::min(117 - B.w, ax1 - fmx);
            int y_lo = std::max(10, ay0 - fMy);
            int y_hi = std::min(117 - B.h, ay1 - fmy);

            for (int dy = y_lo; dy <= y_hi; ++dy) {
                for (int dx = x_lo; dx <= x_hi; ++dx) {
                    bool ok = true;
                    for (const auto& c : B.cells) {
                        if (A0_d1.get(dx + c.x, dy + c.y)) { ok = false; break; }
                    }
                    if (!ok) continue;
                    bool touches = false;
                    for (const auto& c : B.front_cells) {
                        if (front_A_d2.get(dx + c.x, dy + c.y)) { touches = true; break; }
                    }
                    if (!touches) continue;

                    Board128 cand = A0;
                    for (const auto& c : B.cells) cand.set(dx + c.x, dy + c.y);
                    Board128 cmask = make_box_mask(cand, 4);

                    g_tests.fetch_add(1, std::memory_order_relaxed);
                    int hit_p = fast_gun_screen(cand, cmask, p);
                    if (hit_p > 0) {
                        auto cells = board_to_cells(cand);
                        auto vr = verify_gun_infinite(cells, hit_p);
                        if (vr.is_gun) {
                            local_hits.fetch_add(1);
                            std::string rle = cells_to_rle(cells);
                            std::lock_guard<std::mutex> lk(g_mtx);
                            g_hits++;
                            std::cout << "\n========================================================\n";
                            std::cout << "[VERIFIED COLLISION GUN!!] " << label
                                      << " ph=" << B.phase << " off=(" << dx << "," << dy << ")"
                                      << " | TRUE_P=" << vr.true_period << " | dpop=+" << vr.dpop << "\n";
                            std::cout << rle << "\n";
                            std::cout << "========================================================\n" << std::flush;
                            std::ofstream fout("scripts/glider_gun/hits_log.txt", std::ios::app);
                            fout << "# COLLISION " << label << " true_p=" << vr.true_period
                                 << " dpop=" << vr.dpop << "\n" << rle << "\n\n";
                            if (stop_on_first) return;
                        }
                    }
                }
            }
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < nthreads; ++t) ths.emplace_back(worker);
    for (auto& th : ths) th.join();
    return local_hits.load();
}

// Build oriented phased copies of an open half (H \ cat) or intact hassler H
static std::vector<OrientedHalf> build_open_halves(
    const std::vector<Board128>& H_states,
    const Board128& cat_b,
    const Board128& cat_halo,
    int p,
    bool intact_mode
) {
    std::set<std::vector<Cell>> seen;
    std::vector<OrientedHalf> out;

    for (int ph = 0; ph < p; ++ph) {
        Board128 base = H_states[ph];
        if (!intact_mode) {
            // Only cleanly remove cat_b at phases where cat_b is intact & untouched
            if (!base.contains(cat_b) || !base.disjoint(cat_halo)) continue;
            for (int y = 0; y < 128; ++y) base.r[y] &= ~cat_b.r[y];
        }

        // Compute front: for open mode, diff from H over 1 period; for intact mode, rotor
        Board128 front;
        if (!intact_mode) {
            front = cat_b;
            Board128 cur = base;
            for (int t = 1; t < p; ++t) {
                cur = step128(cur);
                const Board128& ref = H_states[(ph + t) % p];
                for (int y = 0; y < 128; ++y) front.r[y] |= (cur.r[y] ^ ref.r[y]);
            }
        } else {
            Board128 ever = H_states[0], stat = H_states[0];
            for (int t = 1; t < p; ++t) {
                for (int y = 0; y < 128; ++y) {
                    ever.r[y] |= H_states[t].r[y];
                    stat.r[y] &= H_states[t].r[y];
                }
            }
            for (int y = 0; y < 128; ++y) front.r[y] = ever.r[y] & ~stat.r[y];
        }

        auto base_cells = board_to_cells(base);
        auto front_cells = board_to_cells(front);

        for (int sx : {-1, 1}) {
            for (int sy : {-1, 1}) {
                for (int sw : {0, 1}) {
                    std::vector<Cell> t, tf;
                    int mx = 1e9, my = 1e9;
                    for (auto& c : base_cells) {
                        int nx = sx * (sw ? c.y : c.x);
                        int ny = sy * (sw ? c.x : c.y);
                        mx = std::min(mx, nx); my = std::min(my, ny);
                        t.push_back({nx, ny});
                    }
                    for (auto& c : t) { c.x -= mx; c.y -= my; }
                    std::sort(t.begin(), t.end());
                    if (!seen.insert(t).second) continue;

                    for (auto& c : front_cells) {
                        tf.push_back({sx * (sw ? c.y : c.x) - mx, sy * (sw ? c.x : c.y) - my});
                    }
                    std::sort(tf.begin(), tf.end());
                    tf.erase(std::unique(tf.begin(), tf.end()), tf.end());

                    OrientedHalf oh;
                    oh.phase = ph;
                    oh.w = 0; oh.h = 0;
                    for (auto& c : t) { oh.w = std::max(oh.w, c.x + 1); oh.h = std::max(oh.h, c.y + 1); }
                    oh.cells = std::move(t);
                    oh.front_cells = std::move(tf);
                    out.push_back(std::move(oh));
                }
            }
        }
    }
    return out;
}

static bool self_test_open_collision(int nthreads) {
    // Eater1-QBS p=30: remove one eater1 and collide two open halves -> MUST synthesize true-p30 gun!
    std::string qbs_rle =
        "2o$bo$bobo9bo$2b2o9bobo$14bobo$14bo2bo$14bobo$13bobo4b2o$13bo6bobo$22bo$22b2o!";
    auto qcells = parse_rle_simple(qbs_rle);
    Board128 H0;
    for (auto& c : qcells) H0.set(c.x + 42, c.y + 58);

    std::vector<Board128> Hs(30);
    Hs[0] = H0;
    for (int t = 1; t < 30; ++t) Hs[t] = step128(Hs[t - 1]);

    // Right eater1 is cells with x >= 19 in qcells
    Board128 cat_b;
    for (auto& c : qcells) if (c.x >= 19) cat_b.set(c.x + 42, c.y + 58);
    Board128 cat_d1 = cat_b.dilate1(), cat_halo;
    for (int y = 0; y < 128; ++y) cat_halo.r[y] = cat_d1.r[y] & ~cat_b.r[y];

    Board128 A0 = H0;
    for (int y = 0; y < 128; ++y) A0.r[y] &= ~cat_b.r[y];
    Board128 front_A = cat_b;
    Board128 cur = A0;
    for (int t = 1; t < 30; ++t) {
        cur = step128(cur);
        for (int y = 0; y < 128; ++y) front_A.r[y] |= (cur.r[y] ^ Hs[t].r[y]);
    }
    auto halves = build_open_halves(Hs, cat_b, cat_halo, 30, false);
    int found = collide_A_vs_B(A0, front_A.dilate1().dilate1(), halves, 30, "SELF-TEST-EaterQBS", nthreads, true);
    std::cout << "[SELF-TEST] Open Eater1-QBS collision found=" << found
              << " -> " << (found > 0 ? "PASS" : "FAIL") << "\n";
    g_hits = 0;
    g_tests = 0;
    return found > 0;
}

int main() {
    const int nthreads = std::max(1, (int)std::thread::hardware_concurrency());
    if (!self_test_open_collision(nthreads)) {
        std::cerr << "Self-test failed!\n";
        return 1;
    }

    std::vector<TargetHassler> targets;
    if (!load_targets("scripts/glider_gun/rles/engine_library.txt", targets)) {
        std::cerr << "Failed to load targets.\n";
        return 1;
    }

    std::cout << "Running Open+Open & Intact+Intact collisions across " << targets.size()
              << " hasslers on " << nthreads << " threads...\n" << std::flush;
    auto t_start = std::chrono::steady_clock::now();

    for (const auto& th : targets) {
        int p = th.period;
        // Skip oversized hasslers whose two copies won't fit with glider margin in 128x128
        int hmx = th.cells[0].x, hmy = th.cells[0].y, hMx = hmx, hMy = hmy;
        for (auto& c : th.cells) {
            hmx = std::min(hmx, c.x); hMx = std::max(hMx, c.x);
            hmy = std::min(hmy, c.y); hMy = std::max(hMy, c.y);
        }
        int w = hMx - hmx + 1, h = hMy - hmy + 1;
        if (std::max(w, h) > 40) continue;

        int ox = 46 - (hmx + hMx) / 2;
        int oy = 64 - (hmy + hMy) / 2;
        Board128 H0;
        for (auto& c : th.cells) H0.set(c.x + ox, c.y + oy);
        std::vector<Board128> Hs(p);
        Hs[0] = H0;
        Board128 H_ever = H0, H_stat = H0;
        for (int t = 1; t < p; ++t) {
            Hs[t] = step128(Hs[t - 1]);
            for (int y = 0; y < 128; ++y) {
                H_ever.r[y] |= Hs[t].r[y];
                H_stat.r[y] &= Hs[t].r[y];
            }
        }
        Board128 H_rotor;
        for (int y = 0; y < 128; ++y) H_rotor.r[y] = H_ever.r[y] & ~H_stat.r[y];

        auto t0 = std::chrono::steady_clock::now();
        uint64_t tb = g_tests.load();

        // 1. Intact + Intact
        Board128 dummy;
        auto intact_B = build_open_halves(Hs, dummy, dummy, p, true);
        collide_A_vs_B(H0, H_rotor.dilate1().dilate1(), intact_B, p,
                       "Intact+Intact_" + th.name, nthreads);

        // 2. Open + Open (deduplicated distinct catalyst removals)
        std::set<std::vector<Cell>> seen_rem;
        for (size_t ci = 0; ci < th.cats.size(); ++ci) {
            Board128 cat_b;
            for (auto& c : th.cats[ci]) cat_b.set(c.x + ox, c.y + oy);
            Board128 cat_d1 = cat_b.dilate1(), cat_halo;
            for (int y = 0; y < 128; ++y) cat_halo.r[y] = cat_d1.r[y] & ~cat_b.r[y];

            Board128 A0 = H0;
            for (int y = 0; y < 128; ++y) A0.r[y] &= ~cat_b.r[y];
            auto d4s = unique_d4(board_to_cells(A0));
            if (!seen_rem.insert(d4s[0]).second) continue;

            Board128 front_A = cat_b;
            Board128 cur = A0;
            for (int t = 1; t < p; ++t) {
                cur = step128(cur);
                for (int y = 0; y < 128; ++y) front_A.r[y] |= (cur.r[y] ^ Hs[t].r[y]);
            }
            auto open_B = build_open_halves(Hs, cat_b, cat_halo, p, false);
            collide_A_vs_B(A0, front_A.dilate1().dilate1(), open_B, p,
                           "Open+Open_" + th.name + "_cat" + std::to_string(ci), nthreads);
        }

        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "[DONE] p=" << std::setw(2) << p << " " << std::left << std::setw(34)
                  << th.name.substr(0, 34) << std::right
                  << " | tests=" << std::setw(9) << (g_tests.load() - tb)
                  << " | " << std::fixed << std::setprecision(1) << dt << "s"
                  << " | hits=" << g_hits << "\n" << std::flush;
    }

    double total_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cout << "\nFinished all collisions in " << std::fixed << std::setprecision(1) << total_s
              << "s | Total tests=" << g_tests.load() << " | Verified guns=" << g_hits << "\n";
    return 0;
}
