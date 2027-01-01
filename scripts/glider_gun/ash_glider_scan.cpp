// Fast Ash-Tolerant Glider-Emitting Conduit Scanner (Depth 1 & Depth 2).
//
// Specifically hunts for fast-recovery (r <= 40) catalytic conduits X -> Y + G
// (emitting >= 1 escaping glider cleanly, allowing 0 or 1 isolated static ash
// component) across B-heptomino, Herschel, R-pentomino, Pi-heptomino, Century.
//
// Compile:
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/ash_glider_scan.cpp -o /tmp/ash_glider_scan

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <mutex>
#include <set>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>

struct Grid {
    std::array<uint64_t, 64> r{};
    inline bool get(int x, int y) const { return ((unsigned)x < 64 && (unsigned)y < 64) && ((r[y] >> x) & 1ULL); }
    inline void set(int x, int y) { if ((unsigned)x < 64 && (unsigned)y < 64) r[y] |= (1ULL << x); }
    inline int popcount() const { int c = 0; for (uint64_t v : r) c += __builtin_popcountll(v); return c; }
    inline bool empty() const { for (uint64_t v : r) if (v) return false; return true; }
    inline bool operator==(const Grid& o) const { return r == o.r; }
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

using Cells = std::vector<std::pair<int, int>>;
Cells normalize_cells(Cells c) {
    if (c.empty()) return c;
    int minx = 1e9, miny = 1e9;
    for (auto [x, y] : c) { minx = std::min(minx, x); miny = std::min(miny, y); }
    for (auto& [x, y] : c) { x -= minx; y -= miny; }
    std::sort(c.begin(), c.end()); return c;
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
Cells extract_cells(const Grid& g, int* out_mx = nullptr, int* out_my = nullptr) {
    Cells pts; int minx = 64, miny = 64;
    for (int y = 0; y < 64; ++y) { uint64_t v = g.r[y]; while (v) { int x = __builtin_ctzll(v); v &= v - 1; pts.push_back({x, y}); minx = std::min(minx, x); miny = std::min(miny, y); } }
    if (out_mx) *out_mx = minx; if (out_my) *out_my = miny;
    for (auto& [x, y] : pts) { x -= minx; y -= miny; }
    std::sort(pts.begin(), pts.end()); return pts;
}
Cells parse_ascii(const std::vector<std::string>& rows) {
    Cells c; for (int y = 0; y < (int)rows.size(); ++y) for (int x = 0; x < (int)rows[y].size(); ++x)
        if (rows[y][x] == 'O' || rows[y][x] == '#') c.push_back({x, y});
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

std::set<Cells> make_glider_set() {
    std::set<Cells> s;
    Cells g0 = {{1,0},{2,1},{0,2},{1,2},{2,2}}, g1 = {{0,1},{2,1},{1,2},{2,2},{1,3}};
    for (auto b : {g0, g1}) for (auto& o : all_orientations(b)) s.insert(o);
    return s;
}

int strip_gliders(Grid& g, const std::set<Cells>& gset, bool border_only = false, int margin = 10) {
    int cnt = 0; Grid rem = g;
    while (!rem.empty()) {
        int sy = 0; while (sy < 64 && !rem.r[sy]) ++sy;
        int sx = __builtin_ctzll(rem.r[sy]);
        Grid comp; comp.set(sx, sy);
        while (true) { Grid nxt = dilate1(comp) & rem; if (nxt == comp) break; comp = nxt; }
        for (int y = 0; y < 64; ++y) rem.r[y] &= ~comp.r[y];
        if (comp.popcount() != 5 || (border_only && !comp.touches_margin(margin))) continue;
        if (gset.count(extract_cells(comp))) {
            Grid rest = g ^ comp;
            if (!dilate1(dilate1(comp)).overlaps(rest)) { g = rest; ++cnt; }
        }
    }
    return cnt;
}

// Strip isolated static still lifes (blocks, beehives, loaves, boats, etc.) from g; returns count stripped.
int strip_isolated_ash(Grid& g) {
    int cnt = 0; Grid rem = g;
    while (!rem.empty()) {
        int sy = 0; while (sy < 64 && !rem.r[sy]) ++sy;
        int sx = __builtin_ctzll(rem.r[sy]);
        Grid comp; comp.set(sx, sy);
        while (true) { Grid nxt = dilate1(comp) & rem; if (nxt == comp) break; comp = nxt; }
        for (int y = 0; y < 64; ++y) rem.r[y] &= ~comp.r[y];
        if (step_grid(comp) == comp) {
            Grid rest = g ^ comp;
            if (!dilate1(dilate1(comp)).overlaps(rest)) { g = rest; ++cnt; }
        }
    }
    return cnt;
}

bool local_recov(const Grid& init, const Grid& cat, int max_hit = 30, int max_rec = 28) {
    Grid g = init, ch = dilate1(cat);
    bool hit = false; int th = 0, streak = 0;
    for (int t = 1; t <= max_hit + max_rec + 4; ++t) {
        g = step_grid(g);
        if (g.empty() || g.touches_margin(2)) return false;
        bool intact = g.contains(cat) && !(g.diff(cat).overlaps(ch));
        if (!hit) { if (!intact) { if (t > max_hit) return false; hit = true; th = t; } }
        else {
            if (intact) { if (++streak >= 3) return (t - 2 - th <= max_rec); }
            else { streak = 0; if (t - th > max_rec) return false; }
        }
    }
    return false;
}

struct GliderConduitHit {
    std::string src, dst;
    int t, rec, gl, ash, dx, dy;
    std::string rle;
};

int main() {
    auto gset = make_glider_set();
    std::vector<std::pair<std::string, Cells>> cats = {
        {"block", parse_ascii({"OO", "OO"})},
        {"eater1", parse_ascii({"OO..", "O.O.", "..O.", "..OO"})},
        {"tub", parse_ascii({".O.", "O.O", ".O."})},
        {"boat", parse_ascii({"OO.", "O.O", ".O."})},
        {"beehive", parse_ascii({".OO.", "O..O", ".OO."})},
        {"loaf", parse_ascii({".OO.", "O..O", ".O.O", "..O."})},
    };
    std::vector<std::pair<std::string, Cells>> active = {
        {"B-hept", parse_ascii({"O.OO", "OOO.", ".O.."})},
        {"Herschel", parse_ascii({"O..", "OOO", "O.O", "..O"})},
        {"R-pent", parse_ascii({".OO", "OO.", ".O."})},
        {"Pi-hept", parse_ascii({"OOO", "O.O", "O.O"})},
        {"Century", parse_ascii({"..OO", "OOO.", ".O.."})},
    };

    // Multi-phase target map (phases 0..3)
    std::map<Cells, std::pair<int, int>> ptable; // Cells -> {obj_id, phase_k}
    for (int id = 0; id < (int)active.size(); ++id) {
        Grid g = place_cells(active[id].second, 30, 30);
        for (int k = 0; k < 4; ++k) {
            for (auto& o : all_orientations(extract_cells(g)))
                if (!ptable.count(o)) ptable[o] = {id, k};
            g = step_grid(g);
        }
    }

    unsigned nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::mutex mtx;
    std::map<std::tuple<int, int, int, int, int>, GliderConduitHit> best_hits;

    auto scan = [&](int si, const Grid& init, const Grid& cm) {
        Grid g = init, ch = dilate1(cm);
        bool hit = false; int last_hit = 0, stripped = 0;
        for (int t = 1; t <= 68; ++t) {
            g = step_grid(g);
            if (g.empty()) break;
            stripped += strip_gliders(g, gset, true, 10);
            if (g.touches_margin(2)) break;
            bool intact = g.contains(cm) && !(g.diff(cm).overlaps(ch));
            if (!intact) { hit = true; last_hit = t; }
            if (hit && intact && t >= 12 && last_hit + 1 <= 40) {
                Grid rem = g.diff(cm);
                int gl = stripped + strip_gliders(rem, gset, false);
                if (gl < 1) continue;
                int ash = strip_isolated_ash(rem);
                if (ash > 1) continue;
                int rp = rem.popcount();
                if (rp >= 5 && rp <= 18) {
                    int mx = 0, my = 0;
                    Cells pts = extract_cells(rem, &mx, &my);
                    auto it = ptable.find(pts);
                    if (it != ptable.end() && !rem.overlaps(ch)) {
                        int dst_id = it->second.first;
                        int eff_t = t - it->second.second;
                        int dx = mx - 30, dy = my - 30;
                        auto key = std::make_tuple(si, dst_id, eff_t, ash, gl);
                        std::lock_guard<std::mutex> lk(mtx);
                        if (!best_hits.count(key) || (last_hit + 1) < best_hits[key].rec) {
                            best_hits[key] = {active[si].first, active[dst_id].first, eff_t, last_hit + 1,
                                              gl, ash, dx, dy, cells_to_rle(extract_cells(init))};
                        }
                        return;
                    }
                }
            }
        }
    };

    for (int si = 0; si < (int)active.size(); ++si) {
        Grid sgrid = place_cells(active[si].second, 30, 30);
        Grid env = sgrid, cur = sgrid;
        for (int t = 1; t <= 30; ++t) { cur = step_grid(cur); if (cur.touches_margin(4)) break; env = env | cur; }
        Grid init_halo = dilate1(dilate1(sgrid)), touch = dilate1(env);

        std::vector<Grid> cands1; std::unordered_set<uint64_t> seen1;
        for (const auto& [cn, cc] : cats) {
            for (const auto& ori : all_orientations(cc)) {
                int mx = 0, my = 0; for (auto [x, y] : ori) { mx = std::max(mx, x); my = std::max(my, y); }
                for (int oy = 5; oy + my < 59; ++oy)
                    for (int ox = 5; ox + mx < 59; ++ox) {
                        Grid cg = place_cells(ori, ox, oy);
                        if (!cg.overlaps(init_halo) && cg.overlaps(touch) && seen1.insert(cg.hash()).second)
                            cands1.push_back(cg);
                    }
            }
        }

        std::vector<Grid> surv1; std::atomic<size_t> i1{0};
        auto w1 = [&]() {
            std::vector<Grid> ls;
            while (true) {
                size_t i = i1.fetch_add(1); if (i >= cands1.size()) break;
                Grid init = sgrid | cands1[i];
                if (!local_recov(init, cands1[i], 30, 28)) continue;
                ls.push_back(cands1[i]);
                scan(si, init, cands1[i]);
            }
            std::lock_guard<std::mutex> lk(mtx);
            surv1.insert(surv1.end(), ls.begin(), ls.end());
        };
        std::vector<std::thread> ths;
        for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w1);
        for (auto& th : ths) th.join();

        // Depth 2 on ALL surv1 with all 6 catalysts!
        std::atomic<size_t> i2{0};
        auto w2 = [&]() {
            while (true) {
                size_t i = i2.fetch_add(1); if (i >= surv1.size()) break;
                Grid base = sgrid | surv1[i], h1 = dilate1(surv1[i]);
                Grid env2 = sgrid, cur2 = base;
                for (int t = 1; t <= 32; ++t) { cur2 = step_grid(cur2); if (cur2.touches_margin(4)) break; env2 = env2 | cur2.diff(surv1[i]); }
                Grid halo_b = dilate1(dilate1(base)), touch2 = dilate1(env2);
                std::unordered_set<uint64_t> seen2;
                for (const auto& [cn, cc] : cats) {
                    for (const auto& ori : all_orientations(cc)) {
                        int mx = 0, my = 0; for (auto [x, y] : ori) { mx = std::max(mx, x); my = std::max(my, y); }
                        for (int oy = 5; oy + my < 59; ++oy)
                            for (int ox = 5; ox + mx < 59; ++ox) {
                                Grid cg = place_cells(ori, ox, oy);
                                if (cg.overlaps(halo_b) || cg.overlaps(h1) || !cg.overlaps(touch2)) continue;
                                if (!seen2.insert(cg.hash()).second) continue;
                                Grid init2 = base | cg;
                                if (!local_recov(init2, cg, 32, 28)) continue;
                                scan(si, init2, surv1[i] | cg);
                            }
                    }
                }
            }
        };
        ths.clear();
        for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w2);
        for (auto& th : ths) th.join();
        std::printf("[Seed %-9s] surv1=%zu scanned\n", active[si].first.c_str(), surv1.size());
    }

    std::printf("\n=== FAST-RECOVERY GLIDER-EMITTING CONDUITS (ash <= 1, rec <= 40): %zu ===\n",
                best_hits.size());
    for (const auto& [k, h] : best_hits) {
        std::printf("  %-9s -> %-9s | t=%2d rec=%2d gl=%d ash=%d d=(%3d,%3d) | %s\n",
                    h.src.c_str(), h.dst.c_str(), h.t, h.rec, h.gl, h.ash, h.dx, h.dy,
                    h.rle.substr(h.rle.find('\n') + 1).c_str());
    }
    return 0;
}
