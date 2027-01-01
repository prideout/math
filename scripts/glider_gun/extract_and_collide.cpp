// Extract exact verified RLEs for our top CatForce-discovered conduits
// (C008: Herschel->Pi+G, C055: Century->Century h=15, C031: Pi->Pi h=16,
//  C013: R->R h=25) and run Gosper-style half-shuttle collisions on them!
//
// Compile:
//   clang++ -O3 -std=c++20 -pthread scripts/glider_gun/extract_and_collide.cpp -o /tmp/extract_collide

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
    std::sort(c.begin(), c.end());
    return c;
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

std::pair<int, int> verify_infinite_cells(const Cells& init_cells, int burnin = 90, int max_p = 90) {
    BigGrid bg; int minx = 1e9, maxx = -1e9, miny = 1e9, maxy = -1e9;
    for (auto [x, y] : init_cells) { bg.cells.insert({x, y}); minx = std::min(minx, x); maxx = std::max(maxx, x); miny = std::min(miny, y); maxy = std::max(maxy, y); }
    if (bg.cells.empty()) return {0, 0};
    int bx0 = minx - 16, bx1 = maxx + 16, by0 = miny - 16, by1 = maxy + 16;
    auto crop = [&](const BigGrid& g) { std::vector<std::pair<int,int>> v; for (auto pt : g.cells) if (pt.first>=bx0&&pt.first<=bx1&&pt.second>=by0&&pt.second<=by1) v.push_back(pt); return v; };
    for (int t = 0; t < burnin; ++t) { bg.step(); if (bg.cells.size() > 2500) return {0, 0}; }
    auto ref_core = crop(bg); if (ref_core.empty()) return {0, 0};
    int pop0 = (int)bg.cells.size(), found_p = 0;
    for (int t = 1; t <= max_p; ++t) { bg.step(); if (bg.cells.size() > 3500) return {0, 0}; if (crop(bg) == ref_core) { found_p = t; break; } }
    if (!found_p) return {0, 0};
    int dpop = (int)bg.cells.size() - pop0; if (dpop < 0) return {0, 0};
    for (int c = 0; c < 4; ++c) {
        int before = (int)bg.cells.size();
        for (int t = 0; t < found_p; ++t) bg.step();
        if (crop(bg) != ref_core || (int)bg.cells.size() != before + dpop) return {0, 0};
    }
    return {found_p, dpop};
}

std::set<Cells> make_glider_set() {
    std::set<Cells> s;
    Cells g0 = {{1,0},{2,1},{0,2},{1,2},{2,2}}, g1 = {{0,1},{2,1},{1,2},{2,2},{1,3}};
    for (auto b : {g0, g1}) for (auto& o : all_orientations(b)) s.insert(o);
    return s;
}

int strip_gliders(Grid& g, const std::set<Cells>& gset, bool border_only = false, int margin = 11) {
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

// Reconstruct exact cells of a specific named conduit by trying all D4 orientations
// of its catalysts at the exact reported (ox, oy) positions!
Cells reconstruct(const std::string& label, const Cells& src, const Cells& dst,
                  const std::vector<std::tuple<Cells, int, int>>& cat_specs,
                  int max_t, int need_gl, const std::set<Cells>& gset) {
    Grid s0 = place_cells(src, 30, 30);
    std::set<Cells> dst_shapes;
    {
        Grid g = place_cells(dst, 30, 30);
        for (int k = 0; k < 5; ++k) {
            for (auto& o : all_orientations(extract_cells(g))) dst_shapes.insert(o);
            g = step_grid(g);
        }
    }
    std::vector<std::vector<Grid>> opts;
    for (auto& [pat, ox, oy] : cat_specs) {
        std::vector<Grid> v;
        for (auto& o : all_orientations(pat)) v.push_back(place_cells(o, ox, oy));
        opts.push_back(v);
    }
    // Cartesian product over up to 3 catalysts
    Cells best;
    std::function<void(size_t, Grid)> dfs = [&](size_t idx, Grid cm) {
        if (!best.empty()) return;
        if (idx == opts.size()) {
            if (cm.overlaps(s0) || step_grid(cm) != cm) return;
            Grid init = s0 | cm, g = init, ch = dilate1(cm);
            bool hit = false; int stripped = 0;
            for (int t = 1; t <= max_t; ++t) {
                g = step_grid(g);
                if (g.empty() || g.touches_margin(2)) return;
                stripped += strip_gliders(g, gset, true, 10);
                bool intact = g.contains(cm) && !(g.diff(cm).overlaps(ch));
                if (!intact) hit = true;
                if (hit && intact && t >= 8) {
                    Grid rem = g.diff(cm);
                    int gl = stripped + strip_gliders(rem, gset, false);
                    if (gl >= need_gl && rem.popcount() >= 5 && rem.popcount() <= 18 &&
                        dst_shapes.count(extract_cells(rem))) {
                        best = extract_cells(init);
                        std::printf("[Reconstructed %-24s] t=%d gl=%d pop=%zu\n%s\n",
                                    label.c_str(), t, gl, best.size(), cells_to_rle(best).c_str());
                        return;
                    }
                }
            }
            return;
        }
        for (const auto& cg : opts[idx]) {
            if (cg.overlaps(cm)) continue;
            dfs(idx + 1, cm | cg);
        }
    };
    dfs(0, Grid{});
    return best;
}

void collide_pair(const std::string& name, const Cells& A, int hA, const Cells& B, int hB,
                  const std::set<Cells>& gset) {
    unsigned nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::mutex mtx;
    std::map<int, std::string> guns;
    std::set<int> oscs;

    for (int ap : {0, hA / 2}) {
        Grid gA = place_cells(A, 16, 22);
        for (int t = 0; t < ap; ++t) gA = step_grid(gA);
        if (gA.empty() || gA.touches_margin(3)) continue;
        Grid envA = gA, curA = gA;
        for (int t = 1; t <= hA; ++t) { curA = step_grid(curA); if (curA.touches_margin(3)) break; envA = envA | curA; }
        Grid touchA = dilate1(dilate1(envA)), haloA0 = dilate1(gA);

        std::vector<Cells> b_vars;
        {
            std::set<Cells> uniq;
            Grid gB = place_cells(B, 20, 20);
            for (int ph = 0; ph < hB; ++ph) {
                if (gB.empty() || gB.touches_margin(3)) break;
                for (auto& o : all_orientations(extract_cells(gB))) uniq.insert(o);
                gB = step_grid(gB);
            }
            b_vars.assign(uniq.begin(), uniq.end());
        }
        std::vector<Grid> cands;
        for (const auto& bv : b_vars) {
            int mx = 0, my = 0; for (auto [x, y] : bv) { mx = std::max(mx, x); my = std::max(my, y); }
            for (int oy = 5; oy + my < 59; ++oy)
                for (int ox = 5; ox + mx < 59; ++ox) {
                    Grid gB0 = place_cells(bv, ox, oy);
                    if (!gB0.overlaps(haloA0) && gB0.overlaps(touchA)) cands.push_back(gB0);
                }
        }
        std::atomic<size_t> idx{0};
        auto w = [&]() {
            while (true) {
                size_t i = idx.fetch_add(1); if (i >= cands.size()) break;
                Grid init = gA | cands[i], g = init;
                int stripped = 0;
                std::array<uint64_t, 96> h{}; std::array<int, 96> st{};
                h[0] = g.hash();
                for (int t = 1; t <= 92; ++t) {
                    g = step_grid(g); if (g.empty()) break;
                    stripped += strip_gliders(g, gset, true, 11);
                    if (g.touches_margin(2)) break;
                    h[t] = g.hash(); st[t] = stripped;
                    if (t >= 14) {
                        for (int t0 = 0; t0 <= t - 14; ++t0) {
                            if (h[t0] == h[t]) {
                                int p = t - t0, dg = stripped - st[t0];
                                if (dg > 0 || (p >= 14 && p <= 55 && !oscs.count(p))) {
                                    auto [vp, vd] = verify_infinite_cells(extract_cells(init), 80, 90);
                                    std::lock_guard<std::mutex> lk(mtx);
                                    if (vp >= 14 && vd > 0 && !guns.count(vp)) {
                                        guns[vp] = cells_to_rle(extract_cells(init));
                                        std::printf("  *** GUN! %s -> true period %d (dpop=%d) ***\n%s\n",
                                                    name.c_str(), vp, vd, guns[vp].c_str());
                                    } else if (vp >= 14 && vd == 0 && oscs.insert(vp).second) {
                                        std::printf("  [Osc] %s -> p=%d\n", name.c_str(), vp);
                                    }
                                }
                                t = 999; break;
                            }
                        }
                    }
                }
            }
        };
        std::vector<std::thread> ths;
        for (unsigned t = 0; t < nthreads; ++t) ths.emplace_back(w);
        for (auto& th : ths) th.join();
    }
    std::printf("[Collide %-28s] guns={", name.c_str());
    for (auto& [p, _] : guns) std::printf(" %d", p);
    std::printf(" } oscs={");
    for (int p : oscs) std::printf(" %d", p);
    std::printf(" }\n");
}

int main() {
    auto gset = make_glider_set();
    Cells H = parse_ascii({"O..", "OOO", "O.O", "..O"});
    Cells PI = parse_ascii({"OOO", "O.O", "O.O"});
    Cells CEN = parse_ascii({"..OO", "OOO.", ".O.."});
    Cells R = parse_ascii({".OO", "OO.", ".O."});
    Cells BLK = parse_ascii({"OO", "OO"});
    Cells EAT = parse_ascii({"OO..", "O.O.", "..O.", "..OO"});
    Cells BOAT = parse_ascii({"OO.", "O.O", ".O."});
    Cells TUB = parse_ascii({".O.", "O.O", ".O."});

    Cells c008 = reconstruct("C008_H_to_Pi+G", H, PI, {{BOAT, 25, 40}, {EAT, 18, 30}}, 42, 1, gset);
    Cells c055 = reconstruct("C055_Cen_to_Cen_h15", CEN, CEN, {{TUB, 35, 32}, {TUB, 28, 37}}, 25, 0, gset);
    Cells c031 = reconstruct("C031_Pi_to_Pi_h16", PI, PI, {{BLK, 25, 30}, {EAT, 26, 21}, {EAT, 38, 32}}, 25, 0, gset);
    Cells c013 = reconstruct("C013_R_to_R_h25", R, R, {{BOAT, 26, 23}, {EAT, 19, 25}, {BLK, 29, 37}}, 34, 0, gset);

    if (!c055.empty()) collide_pair("C055 + C055 (h=15)", c055, 15, c055, 15, gset);
    if (!c031.empty()) collide_pair("C031 + C031 (h=16)", c031, 16, c031, 16, gset);
    if (!c008.empty()) collide_pair("C008 + C008 (H->Pi+G)", c008, 29, c008, 29, gset);
    if (!c055.empty() && !c031.empty()) collide_pair("C055 + C031 (15+16)", c055, 15, c031, 16, gset);
    return 0;
}
