// Check the bases and the two finite graphs in the interval lemma.
// clang++ -std=c++20 -O3 check_intervals.cpp -o /tmp/intervals
// /tmp/intervals

#include <algorithm>
#include <array>
#include <bit>
#include <compare>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using Edge = std::pair<int, int>;
using Word = std::array<int, 13>;
using Mask = std::uint64_t;

void check(bool condition) {
    if (!condition) throw std::logic_error("failed verification");
}

bool join(Word& a, int x, int y) {
    int u = a[x], v = a[y];
    if (u == v) return false;
    for (int& i : a)
        if (i == v) i = u;
    return true;
}

// The free lengths are n-1 down to low. Encode their positions in
// bases 2,3,...,n-low+1. Decreasing one digit decreases the code.
struct Graph {
    int n, low, count = 1;
    Word stride{};
    std::vector<int> parent, size, codes;

    Graph(int n, int low, Word word) : n(n), low(low) {
        for (int d = n - 1; d >= low; --d) {
            stride[d] = count;
            count *= n - d + 1;
        }
        parent.assign(count, -1);
        size.resize(count);
        generate(word, n - 1, 0);
        for (int code : codes) {
            for (int d = n - 1; d >= low; --d) {
                int x = digit(code, d);
                for (int p = 0; p < x; ++p) {
                    int y = code - stride[d] * (x - p);
                    if (parent[y] < 0) continue;
                    int u = root(code), v = root(y);
                    if (u == v) break;
                    if (size[u] < size[v]) std::swap(u, v);
                    parent[v] = u;
                    size[u] += size[v];
                    // All valid positions on this line form a clique.
                    // There may be more than one smaller position,
                    // but they were already joined to the least one.
                    break;
                }
            }
        }
    }

    void generate(Word a, int d, int code) {
        if (d < low) {
            parent[code] = code;
            size[code] = 1;
            codes.push_back(code);
            return;
        }
        for (int x = 0; x <= n - d; ++x) {
            Word b = a;
            if (join(b, x, x + d))
                generate(b, d - 1, code + stride[d] * x);
        }
    }

    int digit(int code, int d) const {
        return code / stride[d] % (n - d + 1);
    }

    int root(int code) {
        check(0 <= code && code < count && parent[code] >= 0);
        while (parent[code] != code) {
            parent[code] = parent[parent[code]];
            code = parent[code];
        }
        return code;
    }
};

// Check all pairwise intersections of the selected components in one
// pass through the position vectors. At most 55 chords in each graph.
struct Intersections {
    std::vector<Mask> cover;
    std::vector<Edge> chords;
    int trees = 0, selected = 0;

    void record(Edge h, Graph& g, int c) {
        if (cover.empty()) cover.resize(g.count);
        check(int(cover.size()) == g.count && chords.size() < 64);
        Mask bit = Mask{1} << chords.size();
        chords.push_back(h);
        trees += int(g.codes.size());
        for (int code : g.codes) {
            if (g.root(code) == c) {
                cover[code] |= bit;
                ++selected;
            }
        }
    }

    void verify(int n) {
        std::vector<Mask> together(chords.size());
        for (Mask x : cover)
            for (Mask s = x; s; s &= s - 1)
                together[std::countr_zero(s)] |= x;
        int exceptions = 0;
        for (int i = 0; i < int(chords.size()); ++i) {
            for (int j = i + 1; j < int(chords.size()); ++j) {
                bool meets = (together[i] >> j) & 1;
                bool special = chords[i] == Edge{0, n - 1} &&
                               chords[j] == Edge{1, n};
                check(meets != special);
                exceptions += special;
            }
        }
        check(exceptions == 1);
        std::cout << chords.size() << " chords, " << selected << " / "
                  << trees << " trees in selected components\n";
    }
};

// A common completion with a prescribed unit pair on the cycle through
// the two chords. Keep unordered endpoints and order the two chords.
struct Trial {
    Edge h, k;
    int unit;
    auto operator<=>(const Trial&) const = default;
};
using Trials = std::set<Trial>;
Trials seed;

bool contains(Edge h, int x) {
    return x == h.first || x == h.second;
}

bool triangle(Edge h, Edge k, int i) {
    Edge g{i, i + 1};
    if (h == k || h == g || k == g) return false;
    return !(contains(h, i) && contains(k, i)) &&
           !(contains(h, i + 1) && contains(k, i + 1));
}

void record_units(const Intersections& pairs) {
    constexpr int n = 8;
    for (int t = 0; t < int(pairs.cover.size()); ++t) {
        Mask chords = pairs.cover[t];
        if (std::popcount(chords) < 2) continue;
        Word a{};
        for (int v = 0; v <= n; ++v) a[v] = v;
        int code = t;
        for (int d = n - 1; d >= 2; --d) {
            int p = code % (n - d + 1);
            code /= n - d + 1;
            check(join(a, p, p + d));
        }
        int i = code;
        auto image = [&](Edge h) -> Edge {
            return std::minmax(a[h.first], a[h.second]);
        };
        Edge g = image({i, i + 1});
        for (Mask x = chords; x; x &= x - 1) {
            Edge h = pairs.chords[std::countr_zero(x)];
            for (Mask y = x & (x - 1); y; y &= y - 1) {
                Edge k = pairs.chords[std::countr_zero(y)];
                // Each chord together with g gives a tree on three
                // vertices. The images need only be distinct.
                if (image(h) == image(k)) continue;
                check(image(h) != g && image(k) != g && triangle(h, k, i));
                seed.insert({h, k, i});
            }
        }
    }
}

// Map a chord through an ordinary fold at the right endpoint,
// or through the two-edge fold {0,n-1}, {2,n}.
Edge fold(int n, Edge h, int steps) {
    auto image = [&](int x) {
        if (x == n) return steps;
        if (steps == 2 && x == n - 1) return 0;
        return x;
    };
    int x = image(h.first), y = image(h.second);
    return std::minmax(x, y);
}

void check_units() {
    Trials last, older;
    for (int n = 8; n <= 13; ++n) {
        Trials current;
        std::vector<Edge> edges;
        for (int i = 0; i <= n; ++i)
            for (int j = i + 1; j <= n; ++j)
                edges.emplace_back(i, j);
        auto mirror = [](int m, Edge h) -> Edge {
            return {m - h.second, m - h.first};
        };
        auto lift = [&](Edge h, Edge k, int i, bool left, int steps) {
            auto project = [&](Edge e) {
                if (left) e = mirror(n, e);
                e = fold(n, e, steps);
                return left ? mirror(n - steps, e) : e;
            };
            if (left) i -= steps;
            if (i < 0 || i >= n - steps) return false;
            h = project(h);
            k = project(k);
            if (k < h) std::swap(h, k);
            return (steps == 1 ? last : older).contains({h, k, i});
        };
        int required = 0;
        for (Edge h : edges) {
            for (Edge k : edges) {
                if (k <= h) continue;
                if (h == Edge{0, n - 1} && k == Edge{1, n}) continue;
                for (int i = 0; i < n; ++i) {
                    if (!triangle(h, k, i)) continue;
                    bool ok = n == 8 ? seed.contains({h, k, i}) :
                        lift(h, k, i, false, 1) || lift(h, k, i, true, 1) ||
                        lift(h, k, i, false, 2) || lift(h, k, i, true, 2);
                    if (ok) current.insert({h, k, i});
                    if (i >= 4 && i + 1 <= n - 4) {
                        check(ok);
                        ++required;
                    }
                }
            }
        }
        std::cout << "Unit test " << n << ": " << current.size()
                  << " certified, " << required << " required\n";
        older = std::move(last);
        last = std::move(current);
    }
}

using Representatives = std::map<Edge, Word>;

Representatives base(int n, const Representatives& previous) {
    Representatives result;
    Intersections pairs;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j <= n; ++j) {
            Word a{};
            for (int t = 0; t <= n; ++t) a[t] = t;
            check(join(a, i, j));
            Graph g(n, 1, a);
            int c = -1;
            auto require = [&](int code) {
                if (c < 0) c = g.root(code);
                check(c == g.root(code));
            };
            // At n=5 choose the largest component, breaking ties by
            // the least position code. Check all required leaf cases.
            if (n == 5) {
                int best = -1;
                for (int t = 0; t < g.count; ++t) {
                    if (g.parent[t] < 0) continue;
                    int u = g.root(t);
                    if (g.size[u] > best) {
                        best = g.size[u];
                        c = u;
                    }
                }
            }
            if (i == 0) {
                require(g.count - 1);  // star at n on [1,n]
            } else if (n > 5) {
                const Word& inner = previous.at({i - 1, j - 1});
                int code = 0;
                for (int d = 1; d < n - 1; ++d)
                    code += (inner[d] + 1) * g.stride[d];
                require(code);  // attach 0 by {0,n-1}
            }
            if (j == n) {
                require(0);  // star at 0 on [0,n-1]
            } else if (n > 5) {
                const Word& inner = previous.at({i, j});
                int code = 1;
                for (int d = 1; d < n - 1; ++d)
                    code += inner[d] * g.stride[d];
                require(code);  // attach n by {1,n}
            }
            pairs.record({i, j}, g, c);
            for (int d = 1; d < n; ++d) result[{i, j}][d] = g.digit(c, d);
        }
    }
    std::cout << "n=" << n << "  ";
    pairs.verify(n);
    if (n == 8) record_units(pairs);
    return result;
}

// For n>=11 only the first and last three positions are kept.
// Using n=12 here gives exactly the same endpoint pairs at every n.
void outer() {
    constexpr int n = 12;
    std::array labels{0, 1, 2, 3, n - 2, n - 1, n};
    Intersections pairs;
    for (int i : labels) {
        for (int j : labels) {
            // The pair (3,3) denotes a chord wholly inside the middle.
            bool middle = i == 3 && j == 3;
            if (i >= j && !middle) continue;
            Word a{};
            for (int t = 0; t <= n; ++t)
                a[t] = 3 <= t && t <= n - 3 ? 3 : t;
            if (!middle) check(join(a, i, j));
            Graph g(n, n - (middle ? 6 : 5), a);
            std::map<int, int> first;
            for (int mask = 0; mask < 64; ++mask) {
                if (std::popcount(unsigned(mask)) != 3) continue;
                int l = 0, r = n, d = n - 1, code = 0;
                bool chord = true;
                for (int k = 0; k < 6; ++k) {
                    bool right = (mask >> k) & 1;
                    int x = right ? r-- : l++;
                    if (chord && (x == i || x == j)) {
                        chord = false;
                        continue;
                    }
                    int lower = right ? x - d : x;
                    code += g.stride[d--] * lower;
                }
                check(d == g.low - 1 && chord == middle);
                first[g.root(code)] |= 1 << (mask & 1);
            }
            // The left and right families are each connected by
            // induction. A single path between them suffices.
            int c = -1;
            for (auto [t, sides] : first) {
                if (sides == 3) {
                    c = t;
                    break;
                }
            }
            check(c >= 0);
            if (middle) {
                std::cout << "Middle chord  " << g.size[c] << " / "
                          << g.codes.size() << " outer trees\n";
            } else {
                pairs.record({i, j}, g, c);
            }
        }
    }
    std::cout << "Outer chord  ";
    pairs.verify(n);
}

int main() {
    outer();
    Representatives previous;
    for (int n = 5; n <= 10; ++n) previous = base(n, previous);
    check_units();
}
