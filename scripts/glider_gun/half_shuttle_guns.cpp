// Gosper-Style Half-Shuttle Collision True-Period Glider Gun Synthesizer!
//
// Takes a "half-shuttle" (an active region + one-sided catalyst bounce) and
// collides two copies at all relative offsets (dx, dy), D4 orientations, and
// phase lags (0..max_phase) so the two active regions bounce off each other
// in the middle AND emit escaping gliders — generalizing Gosper's p30 gun!
//
// Also tests colliding a single half-shuttle against a low-period sparker
// (p2, p3, p5, p8, p15) to synthesize guns of composite periods!
//
// Compile:
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/half_shuttle_guns.cpp -o /tmp/half_shuttle_guns

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <set>
#include <string>
#include <thread>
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
        int c = 0; for (uint64_t v : r) c += __builtin_popcountll(v); return c;
    }
    inline bool empty() const {
        for (uint64_t v : r) if (v) return false; return true;
    }
    inline bool operator==(const Grid& o) const { return r == o.r; }
    inline bool overlaps(const Grid& o) const {
        for (int y = 0; y < 64; ++y) if (r[y] & o.r[y]) return true; return false;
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
    for (int r = 0; r < (d4 & 3); ++r) { int tx = -y; y = x; x = tx; }
    return {x, y};
}

Cells transform_cells(const Cells& c, int d4) {
    Cells out; out.reserve(c.size());
    for (auto [x, y] : c) out.push_back(transform_pt(x, y, d4));
    return normalize_cells(out);
}

std::vector<Cells> all_orientations(const Cells& c) {
    std::set<Cells> uniq;
    for (int d4 = 0; d4 < 8; ++d4) uniq.insert(transform_cells(c, d4));
    return {uniq.begin(), uniq.end()};
}

Grid place_cells(const Cells& cells, int ox, int oy) {
    Grid g; for (auto [x, y] : cells) g.set(ox + x, oy + y); return g;
}

Cells extract_cells(const Grid& g) {
    Cells pts;
    int minx = 64, miny = 64;
    for (int y = 0; y < 64; ++y) {
        uint64_t v = g.r[y];
        while (v) { int x = __builtin_ctzll(v); v &= v - 1; pts.push_back({x, y});
                    minx = std::min(minx, x); miny = std::min(miny, y); }
    }
    for (auto& [x, y] : pts) { x -= minx; y -= miny; }
    std::sort(pts.begin(), pts.end());
    return pts;
}

Cells parse_rle(const std::string& rle) {
    Cells c; int x = 0, y = 0, num = 0;
    for (char ch : rle) {
        if (ch >= '0' && ch <= '9') num = num * 10 + (ch - '0');
        else if (ch == 'b' || ch == 'o') {
            int n = (num > 0) ? num : 1; num = 0;
            if (ch == 'o') for (int i = 0; i < n; ++i) c.push_back({x + i, y});
            x += n;
        } else if (ch == '$') {
            int n = (num > 0) ? num : 1; num = 0; y += n; x = 0;
        } else if (ch == '!') break;
    }
    return normalize_cells(c);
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

std::pair<int, int> verify_infinite_cells(const Cells& init_cells, int burnin = 100, int max_p = 90) {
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
    if (dpop <= 0) return {found_p, 0};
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

int strip_border_gliders(Grid& g, const std::set<Cells>& gset, int margin = 10) {
    int cnt = 0;
    Grid rem = g;
    while (!rem.empty()) {
        int sy = 0;
        while (sy < 64 && !rem.r[sy]) ++sy;
        int sx = __builtin_ctzll(rem.r[sy]);
        Grid comp; comp.set(sx, sy);
        while (true) {
            Grid nxt = dilate1(comp) & rem;
            if (nxt == comp) break;
            comp = nxt;
        }
        for (int y = 0; y < 64; ++y) rem.r[y] &= ~comp.r[y];
        if (comp.popcount() != 5 || !comp.touches_margin(margin)) continue;
        if (gset.count(extract_cells(comp))) {
            Grid rest = g ^ comp;
            if (!dilate1(dilate1(comp)).overlaps(rest)) { g = rest; ++cnt; }
        }
    }
    return cnt;
}

void collide_half_shuttles(const std::string& name, const Cells& hs_a, int phases_a,
                           const Cells& hs_b, int phases_b, const std::set<Cells>& gset) {
    // Place A at (12, 26)
    Grid gA0 = place_cells(hs_a, 12, 26);
    Grid envA = gA0, curA = gA0;
    for (int t = 1; t < phases_a; ++t) { curA = step_grid(curA); envA = envA | curA; }
    Grid touchA = dilate1(dilate1(envA));
    Grid haloA0 = dilate1(gA0);

    // Precompute phases 0..phases_b-1 of B x all D4 orientations
    std::vector<Cells> b_variants;
    {
        std::set<Cells> uniq;
        Grid gB = place_cells(hs_b, 20, 20);
        for (int ph = 0; ph < phases_b; ++ph) {
            if (gB.empty() || gB.touches_margin(2)) break;
            Cells bc = extract_cells(gB);
            for (auto& o : all_orientations(bc)) uniq.insert(o);
            gB = step_grid(gB);
        }
        b_variants.assign(uniq.begin(), uniq.end());
    }

    struct Cand { Grid gB0; };
    std::vector<Cand> cands;
    for (const auto& bv : b_variants) {
        int mx = 0, my = 0;
        for (auto [x, y] : bv) { mx = std::max(mx, x); my = std::max(my, y); }
        for (int oy = 6; oy + my < 58; ++oy) {
            for (int ox = 6; ox + mx < 58; ++ox) {
                Grid gB0 = place_cells(bv, ox, oy);
                if (gB0.overlaps(haloA0)) continue;
                if (!gB0.overlaps(touchA)) continue;
                cands.push_back({gB0});
            }
        }
    }
    std::printf("\n[Half-Shuttle Collider: %s] variants=%zu, cands=%zu\n",
                name.c_str(), b_variants.size(), cands.size());

    unsigned nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::atomic<size_t> idx{0};
    std::mutex mtx;
    std::map<int, std::string> gun_rles;
    std::set<int> osc_ps;
    int total_guns = 0;

    auto worker = [&]() {
        while (true) {
            size_t i = idx.fetch_add(1);
            if (i >= cands.size()) break;
            Grid init = gA0 | cands[i].gB0;
            Grid g = init;
            int stripped = 0;
            std::array<uint64_t, 96> h{};
            std::array<int, 96> st{};
            h[0] = g.hash();
            for (int t = 1; t <= 92; ++t) {
                g = step_grid(g);
                if (g.empty()) break;
                stripped += strip_border_gliders(g, gset, 11);
                if (g.touches_margin(2)) break;
                h[t] = g.hash();
                st[t] = stripped;
                if (t >= 14) {
                    for (int t0 = 0; t0 <= t - 14; ++t0) {
                        if (h[t0] == h[t]) {
                            int p = t - t0;
                            int dg = stripped - st[t0];
                            if (dg > 0) {
                                auto [vp, vd] = verify_infinite_cells(extract_cells(init), 75, 90);
                                if (vp >= 14 && vd > 0) {
                                    std::lock_guard<std::mutex> lk(mtx);
                                    ++total_guns;
                                    if (!gun_rles.count(vp)) {
                                        std::string rle = cells_to_rle(extract_cells(init));
                                        gun_rles[vp] = rle;
                                        std::printf("  *** VERIFIED TRUE-PERIOD %d GLIDER GUN! (dpop=%d) ***\n%s\n",
                                                    vp, vd, rle.c_str());
                                    }
                                }
                            } else if (p >= 14 && p != 30) {
                                auto [vp, vd] = verify_infinite_cells(extract_cells(init), 75, 90);
                                std::lock_guard<std::mutex> lk(mtx);
                                if (vp >= 14 && vd > 0 && !gun_rles.count(vp)) {
                                    std::string rle = cells_to_rle(extract_cells(init));
                                    gun_rles[vp] = rle;
                                    std::printf("  *** VERIFIED TRUE-PERIOD %d GLIDER GUN (osc)! (dpop=%d) ***\n%s\n",
                                                vp, vd, rle.c_str());
                                } else if (vp >= 14 && vd == 0 && osc_ps.insert(vp).second) {
                                    std::printf("  [Osc] p=%d\n", vp);
                                }
                            }
                            t = 999;
                            break;
                        }
                    }
                }
            }
        }
    };
    std::vector<std::thread> ths;
    for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(worker);
    for (auto& th : ths) th.join();
    std::printf("[Half-Shuttle: %s] DONE -> total gun hits=%d, distinct gun periods={",
                name.c_str(), total_guns);
    for (auto& [p, _] : gun_rles) std::printf(" %d", p);
    std::printf(" }, osc periods={");
    for (int p : osc_ps) std::printf(" %d", p);
    std::printf(" }\n");
}

int main() {
    auto gset = make_glider_set();

    // 1. Classic Queen Bee + left Block (half of Gosper's shuttle!)
    Cells qb_block = parse_rle("9bo$7bobo$6bobo$2o3bo2bo$2o4bobo$7bobo$9bo!");
    // 2. Our CatForce-discovered Queen Bee + single Eater1!
    Cells qb_eater = parse_rle("2o$bo$bobo9bo$2b2o9bobo$14bobo$14bo2bo$14bobo$13bobo$13bo!");
    // 3. Century + 1 eater1 (our C052 conduit!)
    Cells cen_eater = parse_rle("2b2o$b3o$2bo$6b2o$6bobo$8bo$8b2o!");
    // 4. B-heptomino + single boat (part of C000!)
    Cells b_boat = parse_rle("2b2o$2bobo$3bo3$ob2o$3o$bo!");

    collide_half_shuttles("QB_Block + QB_Block (Gosper test)", qb_block, 15, qb_block, 15, gset);
    collide_half_shuttles("QB_Eater + QB_Eater (CatForce-Gosper)", qb_eater, 15, qb_eater, 15, gset);
    collide_half_shuttles("QB_Block + QB_Eater (Hybrid)", qb_block, 15, qb_eater, 15, gset);
    return 0;
}
