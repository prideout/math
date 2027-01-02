// Hidden guns: an oscillator may be a gun whose gliders are eaten by one of its own still parts.
// Removes every set of up to K connected parts that are still at every phase and runs what is left.
//   clang++ -O3 -std=c++20 -pthread -march=native scripts/glider_gun/hidden_guns.cpp -o /tmp/gg/hidden
//   /tmp/gg/hidden K P[,P..] POOL [POOL ..]      prints "period name parts-removed rle" for each gun
#include "gg.hpp"
using B = Board<2>;
int main(int ac, char** av) {
    const int K = atoi(av[1]); std::set<int> Ps; { std::string s = av[2]; for (auto& c : s) if (c == ',') c = ' '; std::istringstream i(s); int p; while (i >> p) Ps.insert(p); }
    struct J { int p; std::string n; Cells c; }; std::vector<J> pool; for (int i = 3; i < ac; ++i) { std::ifstream in(av[i]); std::string n, r; int p; while (in >> p >> n >> r) if (Ps.count(p)) pool.push_back({p, n, from_rle(r)}); }
    std::mutex mu; std::atomic<long> tried{0}, guns{0}, big{0};
    pfor(pool.size(), [&](size_t j) {
        const auto& O = pool[j]; const int P = O.p; int w = 0, h = 0; for (auto [x, y] : norm(O.c)) { w = std::max(w, x + 1); h = std::max(h, y + 1); } if (w > 100 || h > 100) { ++big; return; }
        B g0 = B::of(norm(O.c), 64 - w / 2, 64 - h / 2), st = g0, z = g0; for (int t = 1; t < P; ++t) { z = step(z); st = st & z; }
        // parts that are whole still lifes at some phase, from the start phase on
        std::vector<std::pair<B, std::vector<B>>> dum; std::set<std::vector<int>> none; std::vector<B> ph{g0}; for (int t = 1; t < P; ++t) ph.push_back(step(ph.back()));
        std::vector<B> parts; for (auto& f : ph) for (auto& k : comps(f)) if (k.pop() >= 4 && step(k) == k && std::find(parts.begin(), parts.end(), k) == parts.end()) parts.push_back(k);
        const int n = parts.size(); std::vector<int> pick;
        auto run = [&]() {
            B cut; for (int i : pick) cut |= parts[i]; int s = -1; for (int t = 0; t < P; ++t) if (ph[t].covers(cut)) { s = t; break; } if (s < 0) return; ++tried;
            B g = ph[s].minus(cut); std::vector<Gl> gl; const int T1 = 14 * P; B ref; int n1 = 0;
            for (int t = 1; t <= T1 + 4 * P; ++t) { g = step(g); if (g.near_edge(3)) { strip(g, t, gl, 14); if (g.near_edge(3)) return; } if (g.empty()) return;
                if (t < T1 || (t - T1) % P) continue; B a = g; std::vector<Gl> q; strip(a, t, q); int tot = gl.size() + q.size();
                if (t == T1) { if (!tot || a.empty()) return; ref = a; n1 = tot; } else if (!(a == ref) || tot < n1 + (t - T1) / P) return; }
            ++guns; std::vector<Gl> q; std::lock_guard<std::mutex> lk(mu); printf("%d %s %d %s\n", P, O.n.c_str(), (int)pick.size(), to_rle(g.cells()).c_str()); };
        std::function<void(int)> rec = [&](int from) { if (!pick.empty()) run(); if ((int)pick.size() == K) return; for (int i = from; i < n; ++i) { pick.push_back(i); rec(i + 1); pick.pop_back(); } };
        rec(0);
    });
    fprintf(stderr, "oscillators %zu (too big %ld) removals tried %ld guns %ld\n", pool.size(), big.load(), tried.load(), guns.load());
}
