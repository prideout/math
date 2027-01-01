// Deep Modified-Envelope C4/D2 8-Catalyst Hassler & True-Period Glider Gun Hunter
// + Automated Stage-2 Perturbation-to-Gun Engine!
//
// Compile:
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/c4_d2_deep.cpp -o /tmp/c4_d2_deep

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
#include <unordered_set>
#include <utility>
#include <vector>

struct Grid {
    std::array<uint64_t, 64> r{};
    void clear() { r.fill(0); }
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

Grid symmetrize(const Grid& g, int sym) {
    Grid out;
    for (int y = 0; y < 64; ++y) {
        uint64_t v = g.r[y];
        while (v) {
            int x = __builtin_ctzll(v); v &= v - 1;
            if (sym == 0) { out.set(x, y); out.set(63 - y, x); out.set(63 - x, 63 - y); out.set(y, 63 - x); }
            else if (sym == 2) { out.set(x, y); out.set(63 - x, y); out.set(x, 63 - y); out.set(63 - x, 63 - y); }
            else if (sym == 3 && x <= 62 && y <= 62) { out.set(x, y); out.set(62 - x, y); out.set(x, 62 - y); out.set(62 - x, 62 - y); }
        }
    }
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
Cells extract_cells(const Grid& g) {
    Cells pts; int minx = 64, miny = 64;
    for (int y = 0; y < 64; ++y) { uint64_t v = g.r[y]; while (v) { int x = __builtin_ctzll(v); v &= v - 1; pts.push_back({x, y}); minx = std::min(minx, x); miny = std::min(miny, y); } }
    for (auto& [x, y] : pts) { x -= minx; y -= miny; }
    std::sort(pts.begin(), pts.end()); return pts;
}
Cells parse_ascii(const std::vector<std::string>& rows) {
    Cells c; for (int y = 0; y < (int)rows.size(); ++y) for (int x = 0; x < (int)rows[y].size(); ++x)
        if (rows[y][x] == 'O' || rows[y][x] == '#') c.push_back({x, y});
    return normalize_cells(c);
}
Cells parse_rle(const std::string& rle) {
    Cells c; int x = 0, y = 0, num = 0;
    for (char ch : rle) {
        if (ch >= '0' && ch <= '9') num = num * 10 + (ch - '0');
        else if (ch == 'b' || ch == 'o') { int n = num ? num : 1; num = 0; if (ch == 'o') for (int i = 0; i < n; ++i) c.push_back({x + i, y}); x += n; }
        else if (ch == '$') { int n = num ? num : 1; num = 0; y += n; x = 0; }
        else if (ch == '!') break;
    }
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

struct BigGrid {
    std::set<std::pair<int, int>> cells;
    void step() {
        std::vector<std::pair<int, int>> cand; cand.reserve(cells.size() * 9);
        for (auto [x, y] : cells) for (int dx = -1; dx <= 1; ++dx) for (int dy = -1; dy <= 1; ++dy) cand.push_back({x+dx, y+dy});
        std::sort(cand.begin(), cand.end());
        std::set<std::pair<int, int>> nxt;
        for (size_t i = 0; i < cand.size();) {
            size_t j = i; while (j < cand.size() && cand[j] == cand[i]) ++j;
            int cnt = (int)(j - i); bool alive = cells.count(cand[i]) > 0;
            int nb = cnt - (alive ? 1 : 0);
            if (nb == 3 || (alive && nb == 2)) nxt.insert(cand[i]);
            i = j;
        }
        cells.swap(nxt);
    }
};

// Returns {period, dpop, stabilized_core_cells}
std::tuple<int, int, Cells> verify_infinite_cells(const Cells& init_cells, int burnin = 90, int max_p = 95) {
    BigGrid bg; int minx = 1e9, maxx = -1e9, miny = 1e9, maxy = -1e9;
    for (auto [x, y] : init_cells) { bg.cells.insert({x, y}); minx = std::min(minx, x); maxx = std::max(maxx, x); miny = std::min(miny, y); maxy = std::max(maxy, y); }
    if (bg.cells.empty()) return {0, 0, {}};
    int bx0 = minx - 16, bx1 = maxx + 16, by0 = miny - 16, by1 = maxy + 16;
    auto crop = [&](const BigGrid& g) { Cells v; for (auto pt : g.cells) if (pt.first>=bx0&&pt.first<=bx1&&pt.second>=by0&&pt.second<=by1) v.push_back(pt); return v; };
    for (int t = 0; t < burnin; ++t) { bg.step(); if (bg.cells.size() > 3500) return {0, 0, {}}; }
    auto ref_core = crop(bg); if (ref_core.empty()) return {0, 0, {}};
    int pop0 = (int)bg.cells.size(), found_p = 0;
    for (int t = 1; t <= max_p; ++t) { bg.step(); if (bg.cells.size() > 5000) return {0, 0, {}}; if (crop(bg) == ref_core) { found_p = t; break; } }
    if (!found_p) return {0, 0, {}};
    int dpop = (int)bg.cells.size() - pop0; if (dpop < 0) return {0, 0, {}};
    for (int c = 0; c < 4; ++c) {
        int before = (int)bg.cells.size();
        for (int t = 0; t < found_p; ++t) bg.step();
        if (crop(bg) != ref_core || (int)bg.cells.size() != before + dpop) return {0, 0, {}};
    }
    return {found_p, dpop, normalize_cells(ref_core)};
}

std::set<Cells> make_glider_set() {
    std::set<Cells> s;
    Cells g0 = {{1,0},{2,1},{0,2},{1,2},{2,2}}, g1 = {{0,1},{2,1},{1,2},{2,2},{1,3}};
    for (auto b : {g0, g1}) for (auto& o : all_orientations(b)) s.insert(o);
    return s;
}

int strip_border_gliders(Grid& g, const std::set<Cells>& gset, int margin = 10) {
    int cnt = 0; Grid rem = g;
    while (!rem.empty()) {
        int sy = 0; while (sy < 64 && !rem.r[sy]) ++sy;
        int sx = __builtin_ctzll(rem.r[sy]);
        Grid comp; comp.set(sx, sy);
        while (true) { Grid nxt = dilate1(comp) & rem; if (nxt == comp) break; comp = nxt; }
        for (int y = 0; y < 64; ++y) rem.r[y] &= ~comp.r[y];
        if (comp.popcount() != 5 || !comp.touches_margin(margin)) continue;
        if (gset.count(extract_cells(comp))) {
            Grid rest = g ^ comp;
            if (!dilate1(dilate1(comp)).overlaps(rest)) { g = rest; ++cnt; }
        }
    }
    return cnt;
}

bool local_recov(const Grid& init, const Grid& cat, int max_hit = 24, int max_rec = 22) {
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

std::pair<int, int> quick_check(const Grid& init, const std::set<Cells>& gset) {
    Grid g = init; int stripped = 0;
    std::array<uint64_t, 96> h{}; std::array<int, 96> st{};
    h[0] = g.hash();
    for (int t = 1; t <= 92; ++t) {
        g = step_grid(g); if (g.empty()) return {0, 0};
        stripped += strip_border_gliders(g, gset, 10);
        if (g.touches_margin(2)) return {0, 0};
        h[t] = g.hash(); st[t] = stripped;
        if (t >= 14) {
            for (int t0 = 0; t0 <= t - 14; ++t0)
                if (h[t0] == h[t]) return {t - t0, stripped - st[t0]};
        }
    }
    return {0, 0};
}

int main() {
    auto gset = make_glider_set();
    std::vector<std::pair<std::string, Cells>> cats = {
        {"block", parse_ascii({"OO", "OO"})},
        {"eater1", parse_ascii({"OO..", "O.O.", "..O.", "..OO"})},
        {"tub", parse_ascii({".O.", "O.O", ".O."})},
        {"boat", parse_ascii({"OO.", "O.O", ".O."})},
        {"beehive", parse_ascii({".OO.", "O..O", ".OO."})},
    };
    struct Sparker { std::string name; int period; Cells cells; };
    std::vector<Sparker> sparkers = {
        {"blinker_p2", 2, parse_rle("3o!")},
        {"clock_p2", 2, parse_rle("2bo$2o$2b2o$bo!")},
        {"toad_p2", 2, parse_rle("b3o$3o!")},
        {"caterer_p3", 3, parse_rle("2bo$o3b4o$o3bo$o$3bo$b2o!")},
        {"fumarole_p5", 5, parse_rle("3b2o$bo4bo$bo4bo$bo4bo$2bo2bo$obo2bobo$2o4b2o!")},
        {"figure8_p8", 8, parse_rle("3o$3o$3o$3b3o$3b3o$3b3o!")},
        {"tumbler_p14", 14, parse_rle("b2ob2o$b2ob2o$2bobo$obobobo$obobobo$2o3b2o!")},
        {"pentadec_p15", 15, parse_rle("2bo4bo$2ob4ob2o$2bo4bo!")},
    };

    std::vector<std::pair<std::string, Cells>> active = {
        {"B", parse_ascii({"O.OO", "OOO.", ".O.."})},
        {"H", parse_ascii({"O..", "OOO", "O.O", "..O"})},
        {"R", parse_ascii({".OO", "OO.", ".O."})},
        {"Pi", parse_ascii({"OOO", "O.O", "O.O"})},
        {"Cen", parse_ascii({"..OO", "OOO.", ".O.."})},
    };

    struct SymSeed { std::string name; Grid g; int sym; };
    std::vector<SymSeed> seeds;
    // Focused high-yield C4 and D2 rings for B, H, R, Pi, Cen
    for (int ai = 0; ai < 5; ++ai) {
        for (auto [dx, dy] : std::vector<std::pair<int,int>>{{3, 1}, {5, 1}, {4, 4}, {6, 2}}) {
            Grid g1 = place_cells(active[ai].second, 32 + dx, 32 + dy);
            Grid gs = symmetrize(g1, 0);
            if (gs.popcount() == 4 * (int)active[ai].second.size())
                seeds.push_back({active[ai].first + "_C4_" + std::to_string(dx) + "," + std::to_string(dy), gs, 0});
        }
        for (auto [dx, dy] : std::vector<std::pair<int,int>>{{2, 2}, {4, 2}, {5, 3}}) {
            Grid g1 = place_cells(active[ai].second, 32 + dx, 32 + dy);
            Grid gs = symmetrize(g1, 2);
            if (gs.popcount() == 4 * (int)active[ai].second.size())
                seeds.push_back({active[ai].first + "_D2_" + std::to_string(dx) + "," + std::to_string(dy), gs, 2});
        }
    }

    unsigned nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::printf("=== DEEP MODIFIED-ENVELOPE C4/D2 8-CATALYST HUNTER (%zu seeds, %u threads) ===\n",
                seeds.size(), nthreads);

    std::mutex mtx;
    std::map<int, std::string> gun_rles;
    struct DiscOsc { std::string name; int p; Cells core; };
    std::vector<DiscOsc> oscs;
    std::map<int, int> osc_cnt;
    uint64_t total_d2 = 0;

    // Pre-seed our verified D2 8-eater p15 B-heptomino hassler for Stage 2!
    oscs.push_back({"D2_8eater_B_p15", 15, parse_rle("o9bo2bo9bo$3o5b3o2b3o5b3o$3bo3bo8bo3bo$2b2o3b2o6b2o3b2o$$$$$$$5bo12bo$4b3o10b3o$3b2obo10bob2o$$$$$$$3b2obo10bob2o$4b3o10b3o$5bo12bo$$$$$$$2b2o3b2o6b2o3b2o$3bo3bo8bo3bo$3o5b3o2b3o5b3o$o9bo2bo9bo!")});

    for (const auto& ss : seeds) {
        Grid env = ss.g, cur = ss.g;
        for (int t = 1; t <= 22; ++t) { cur = step_grid(cur); if (cur.touches_margin(4)) break; env = env | cur; }
        Grid init_halo = dilate1(dilate1(ss.g));
        Grid touch = dilate1(env);

        std::vector<Grid> cands1;
        std::unordered_set<uint64_t> seen1;
        for (const auto& [cname, ccells] : cats) {
            for (const auto& ori : all_orientations(ccells)) {
                int mx = 0, my = 0; for (auto [x, y] : ori) { mx = std::max(mx, x); my = std::max(my, y); }
                for (int oy = 26; oy + my < 58; ++oy)
                    for (int ox = 26; ox + mx < 58; ++ox) {
                        Grid g1 = place_cells(ori, ox, oy);
                        if (g1.overlaps(init_halo) || !g1.overlaps(touch)) continue;
                        Grid gs = symmetrize(g1, ss.sym);
                        if (gs.overlaps(init_halo) || step_grid(gs) != gs) continue;
                        if (seen1.insert(gs.hash()).second) cands1.push_back(gs);
                    }
            }
        }

        std::vector<Grid> surv1;
        std::atomic<size_t> i1{0};
        auto w1 = [&]() {
            std::vector<Grid> ls;
            while (true) {
                size_t i = i1.fetch_add(1); if (i >= cands1.size()) break;
                Grid init = ss.g | cands1[i];
                if (!local_recov(init, cands1[i], 22, 22)) continue;
                ls.push_back(cands1[i]);
            }
            std::lock_guard<std::mutex> lk(mtx);
            surv1.insert(surv1.end(), ls.begin(), ls.end());
        };
        std::vector<std::thread> ths;
        for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w1);
        for (auto& th : ths) th.join();

        // Modified-envelope Depth 2 on up to 35 surv1 using top 3 catalysts (block, eater1, boat)!
        size_t cap = std::min<size_t>(surv1.size(), 35);
        std::vector<std::pair<std::string, Cells>> d2_cats = {cats[0], cats[1], cats[3]};
        std::atomic<size_t> i2{0};
        std::atomic<uint64_t> loc2{0};
        auto w2 = [&]() {
            while (true) {
                size_t i = i2.fetch_add(1); if (i >= cap) break;
                Grid base = ss.g | surv1[i];
                Grid env2 = ss.g, cur2 = base;
                for (int t = 1; t <= 24; ++t) { cur2 = step_grid(cur2); if (cur2.touches_margin(4)) break; env2 = env2 | cur2.diff(surv1[i]); }
                Grid halo_b = dilate1(dilate1(base));
                Grid touch2 = dilate1(env2);
                std::unordered_set<uint64_t> seen2;
                for (const auto& [cn, cc] : d2_cats) {
                    for (const auto& ori : all_orientations(cc)) {
                        int mx = 0, my = 0; for (auto [x, y] : ori) { mx = std::max(mx, x); my = std::max(my, y); }
                        for (int oy = 26; oy + my < 58; ++oy)
                            for (int ox = 26; ox + mx < 58; ++ox) {
                                Grid g2 = place_cells(ori, ox, oy);
                                if (g2.overlaps(halo_b) || !g2.overlaps(touch2)) continue;
                                Grid gs2 = symmetrize(g2, ss.sym);
                                if (gs2.overlaps(halo_b)) continue;
                                Grid cm = surv1[i] | gs2;
                                if (step_grid(cm) != cm) continue;
                                if (!seen2.insert(gs2.hash()).second) continue;
                                loc2.fetch_add(1, std::memory_order_relaxed);
                                Grid init2 = base | gs2;
                                auto [p, dg] = quick_check(init2, gset);
                                if (p >= 14 && (dg > 0 || osc_cnt[p] < 2)) {
                                    auto [vp, vd, core] = verify_infinite_cells(extract_cells(init2), 80, 92);
                                    std::lock_guard<std::mutex> lk(mtx);
                                    if (vp >= 14 && vd > 0 && !gun_rles.count(vp)) {
                                        gun_rles[vp] = cells_to_rle(extract_cells(init2));
                                        std::printf("\n*** DEEP C4/D2 TRUE-PERIOD %d GUN! seed=%s dpop=%d ***\n%s\n",
                                                    vp, ss.name.c_str(), vd, gun_rles[vp].c_str());
                                    } else if (vp >= 14 && vd == 0 && osc_cnt[vp] < 2) {
                                        ++osc_cnt[vp];
                                        oscs.push_back({ss.name + "_p" + std::to_string(vp), vp, core});
                                        std::printf("  [Deep C4/D2 Osc] p=%2d seed=%s (core pop=%zu)\n",
                                                    vp, ss.name.c_str(), core.size());
                                    }
                                }
                            }
                    }
                }
            }
        };
        ths.clear();
        for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w2);
        for (auto& th : ths) th.join();
        total_d2 += loc2.load();
    }

    std::printf("\n=== STAGE 1 DONE: tested %llu 8-cat configs | guns=%zu | new oscs=%zu ===\n",
                (unsigned long long)total_d2, gun_rles.size(), oscs.size());
    for (const auto& o : oscs) {
        std::printf("\n[Osc %s (p=%d)]\n%s\n", o.name.c_str(), o.p, cells_to_rle(o.core).c_str());
    }

    // Stage 2: Perturb ALL discovered oscillators with 1 catalyst OR 1 divisor sparker!
    std::printf("\n=== STAGE 2: Perturbing %zu discovered hasslers ===\n", oscs.size());
    for (const auto& osc : oscs) {
        int P = osc.p;
        int w = 0, h = 0;
        for (auto [x, y] : osc.core) { w = std::max(w, x + 1); h = std::max(h, y + 1); }
        if (w > 46 || h > 46) continue;
        Grid g0 = place_cells(osc.core, (64 - w) / 2, (64 - h) / 2);
        Grid ever = g0, always = g0, cur = g0;
        for (int t = 1; t < P; ++t) { cur = step_grid(cur); ever = ever | cur; always = always & cur; }
        Grid rotor = ever.diff(always), touch = dilate1(dilate1(rotor)), halo0 = dilate1(g0);

        std::vector<std::pair<Grid, std::string>> perts;
        std::unordered_set<uint64_t> sp_seen;
        for (const auto& [cn, cc] : cats) {
            for (const auto& ori : all_orientations(cc)) {
                int mx = 0, my = 0; for (auto [x, y] : ori) { mx = std::max(mx, x); my = std::max(my, y); }
                for (int oy = 3; oy + my < 61; ++oy)
                    for (int ox = 3; ox + mx < 61; ++ox) {
                        Grid cg = place_cells(ori, ox, oy);
                        if (!cg.overlaps(halo0) && cg.overlaps(touch) && sp_seen.insert(cg.hash()).second)
                            perts.push_back({cg, cn});
                    }
            }
        }
        for (const auto& sp : sparkers) {
            if (P % sp.period != 0) continue;
            std::set<Cells> po;
            Grid sg = place_cells(sp.cells, 24, 24);
            for (int ph = 0; ph < sp.period; ++ph) { for (auto& o : all_orientations(extract_cells(sg))) po.insert(o); sg = step_grid(sg); }
            for (const auto& ori : po) {
                int mx = 0, my = 0; for (auto [x, y] : ori) { mx = std::max(mx, x); my = std::max(my, y); }
                for (int oy = 3; oy + my < 61; ++oy)
                    for (int ox = 3; ox + mx < 61; ++ox) {
                        Grid cg = place_cells(ori, ox, oy);
                        if (!cg.overlaps(halo0) && cg.overlaps(touch) && sp_seen.insert(cg.hash()).second)
                            perts.push_back({cg, sp.name});
                    }
            }
        }
        std::atomic<size_t> pidx{0};
        auto wp = [&]() {
            while (true) {
                size_t i = pidx.fetch_add(1); if (i >= perts.size()) break;
                Grid init = g0 | perts[i].first;
                auto [p, dg] = quick_check(init, gset);
                if (p >= 14 && dg > 0) {
                    auto [vp, vd, _] = verify_infinite_cells(extract_cells(init), P + 40, std::max(P + 20, 60));
                    if (vp >= 14 && vd > 0) {
                        std::lock_guard<std::mutex> lk(mtx);
                        if (!gun_rles.count(vp)) {
                            gun_rles[vp] = cells_to_rle(extract_cells(init));
                            std::printf("\n*** STAGE-2 GUN! p=%d (%s + %s, dpop=%d) ***\n%s\n",
                                        vp, osc.name.c_str(), perts[i].second.c_str(), vd, gun_rles[vp].c_str());
                        }
                    }
                }
            }
        };
        std::vector<std::thread> ths;
        for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(wp);
        for (auto& th : ths) th.join();
        std::printf("[Perturbed %-26s (p=%2d)] tested %zu legal perturbers\n", osc.name.c_str(), P, perts.size());
    }

    std::printf("\n=== FINAL SUMMARY: guns={");
    for (auto& [p, _] : gun_rles) std::printf(" %d", p);
    std::printf(" } | osc periods={");
    for (auto& [p, c] : osc_cnt) std::printf(" %d(%d)", p, c);
    std::printf(" } ===\n");
    return 0;
}
