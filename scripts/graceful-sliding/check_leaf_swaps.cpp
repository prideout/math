// Test whether leaf swaps remove every obstruction to increasing the number of
// spokes {0,j}, j >= 2. A swap exchanges the unit edge at one leaf with the
// edge at another leaf, keeping both labels leaves of the remaining tree.
//
//   check_leaf_swaps all N [--no-swaps]      every tree on [0,N], N <= 12
//   check_leaf_swaps random SEED LOW HIGH MIN MAX SECONDS
//                            LOW <= N <= HIGH, with MIN to MAX lengths off 0
//
// A class is closed under all moves keeping the count and has none increasing
// it. We report the closed classes other than the star, and how many of them
// contain a tree with a unit leaf. For each class closed under swaps too, print
// a member and the fewest slides increasing the count from it if we allow one
// spoke fewer on the way.

#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

using Mask = std::uint64_t;
using Tree = std::string;  // Entry d is the lower endpoint for length d.

int N;

Mask bit(int x) { return Mask{1} << x; }

int score(const Tree& p) {
    int count = 0;
    for (int d = 2; d < N; ++d) count += p[d] == 0;
    return count;
}

// The labels joined to 0 after deleting the edge of length cut (if nonzero).
Mask side(const Tree& p, int cut) {
    Mask adjacent[64] = {};
    for (int d = 1; d <= N; ++d) {
        if (d == cut) continue;
        adjacent[int(p[d])] |= bit(p[d] + d);
        adjacent[p[d] + d] |= bit(p[d]);
    }
    Mask seen = 1, pending = 1;
    while (pending) {
        int x = std::countr_zero(pending);
        pending &= pending - 1;
        Mask next = adjacent[x] & ~seen;
        seen |= next;
        pending |= next;
    }
    return seen;
}

bool is_tree(const Tree& p) { return side(p, 0) == bit(N + 1) - 1; }

bool internal_leaf(const std::vector<int>& degree, int x) {
    return 0 < x && x < N && degree[x] == 1;
}

// Call visit on each tree one move away. Return whether p has a unit leaf.
template <class Visit>
bool moves(const Tree& p, bool swaps, Visit visit) {
    for (int d = 1; d < N; ++d) {
        Mask near = side(p, d);
        Mask crossing = (near ^ (near >> d)) & (bit(N - d + 1) - 1);
        for (; crossing; crossing &= crossing - 1) {
            int x = std::countr_zero(crossing);
            if (x == p[d]) continue;
            Tree q = p;
            q[d] = char(x);
            visit(q);
        }
    }
    std::vector<int> degree(N + 1);
    for (int d = 1; d <= N; ++d) {
        ++degree[int(p[d])];
        ++degree[p[d] + d];
    }
    bool leaf = false;
    for (int a : {int(p[1]), p[1] + 1}) {
        if (!internal_leaf(degree, a)) continue;
        leaf = true;
        if (!swaps) continue;
        for (int d = 2; d < N; ++d) {
            for (int b : {int(p[d]), p[d] + d}) {
                if (b == a || !internal_leaf(degree, b)) continue;
                if (std::abs(a - b) == 1 || std::abs(a - b) == d) continue;
                for (int unit : {b - 1, b}) {
                    for (int x : {a - d, a}) {
                        if (unit < 0 || unit + 1 > N || x < 0 || x + d > N)
                            continue;
                        Tree q = p;
                        q[1] = char(unit);
                        q[d] = char(x);
                        visit(q);
                    }
                }
            }
        }
    }
    return leaf;
}

void generate(int d, Tree& p, const Tree& component, std::vector<Tree>& out) {
    if (!d) {
        out.push_back(p);
        return;
    }
    for (int x = 0; x + d <= N; ++x) {
        char a = component[x], b = component[x + d];
        if (a == b) continue;
        Tree merged = component;
        std::replace(merged.begin(), merged.end(), b, a);
        p[d] = char(x);
        generate(d - 1, p, merged, out);
    }
}

int escape(const Tree& start) {
    int count = score(start);
    std::unordered_set<Tree> seen{start};
    std::vector<Tree> layer{start};
    for (int slides = 1; !layer.empty(); ++slides) {
        std::vector<Tree> next;
        bool increase = false;
        for (const Tree& p : layer) {
            moves(p, false, [&](const Tree& q) {
                increase |= score(q) > count;
                if (score(q) >= count - 1 && seen.insert(q).second)
                    next.push_back(q);
            });
        }
        if (increase) return slides;
        layer = std::move(next);
    }
    return -1;
}

void exhaustive(bool swaps) {
    Tree labels(N + 1, 0);
    std::iota(labels.begin(), labels.end(), 0);
    labels[N] = 0;
    std::vector<Tree> trees;
    Tree p(N + 1, 0);
    generate(N - 1, p, labels, trees);
    // A mixed radix code per tree keeps the lookups small.
    auto code = [](const Tree& t) {
        Mask value = 0;
        for (int d = 1; d < N; ++d) value = value * (N - d + 1) + t[d];
        return value;
    };
    std::vector<Mask> codes(trees.size());
    std::transform(trees.begin(), trees.end(), codes.begin(), code);
    std::vector<std::uint32_t> order(trees.size()), parent(trees.size());
    std::iota(order.begin(), order.end(), 0);
    std::iota(parent.begin(), parent.end(), 0);
    std::sort(order.begin(), order.end(),
              [&](auto a, auto b) { return codes[a] < codes[b]; });
    std::vector<Mask> sorted(trees.size());
    for (std::size_t i = 0; i < order.size(); ++i) sorted[i] = codes[order[i]];
    auto find = [&](std::uint32_t x) {
        while (parent[x] != x) x = parent[x] = parent[parent[x]];
        return x;
    };

    std::vector<bool> increases(trees.size()), leaf(trees.size());
    for (std::size_t i = 0; i < trees.size(); ++i) {
        int count = score(trees[i]);
        leaf[i] = moves(trees[i], swaps, [&](const Tree& q) {
            int other = score(q);
            if (other > count) increases[i] = true;
            if (other != count) return;
            auto at = std::lower_bound(sorted.begin(), sorted.end(), code(q));
            if (at == sorted.end() || *at != code(q)) std::abort();
            parent[find(i)] = find(order[at - sorted.begin()]);
        });
    }
    std::vector<bool> open(trees.size()), with_leaf(trees.size());
    for (std::size_t i = 0; i < trees.size(); ++i) {
        if (increases[i]) open[find(i)] = true;
        if (leaf[i]) with_leaf[find(i)] = true;
    }
    long closed = 0, closed_with_leaf = 0;
    for (std::size_t i = 0; i < trees.size(); ++i) {
        if (parent[i] != i || open[i] || score(trees[i]) == N - 2) continue;
        ++closed;
        closed_with_leaf += with_leaf[i];
        if (swaps) {
            for (int d = 1; d <= N; ++d) std::printf(" %d", trees[i][d]);
            std::printf("  escapes in %d slides\n", escape(trees[i]));
        }
    }
    std::printf("N=%d: %zu trees, %ld closed classes, %ld with a unit leaf\n",
                N, trees.size(), closed, closed_with_leaf);
}

enum Outcome { increased, closed_no_leaf, closed_leaf, undecided };

Outcome explore(const Tree& start) {
    constexpr std::size_t limit = 60000;
    int count = score(start);
    std::unordered_set<Tree> seen{start};
    std::vector<Tree> queue{start};
    bool leaf = false, increase = false;
    for (std::size_t i = 0; i < queue.size(); ++i) {
        Tree p = queue[i];
        leaf |= moves(p, true, [&](const Tree& q) {
            if (!is_tree(q)) std::abort();
            int other = score(q);
            increase |= other > count;
            if (other == count && seen.insert(q).second) queue.push_back(q);
        });
        if (increase) return increased;
        if (queue.size() > limit) return undecided;
    }
    return leaf ? closed_leaf : closed_no_leaf;
}

void sample(char** v) {
    std::mt19937 random(std::atoi(v[2]));
    int low = std::atoi(v[3]), high = std::atoi(v[4]);
    int least = std::atoi(v[5]), most = std::atoi(v[6]);
    double seconds = std::atof(v[7]);
    long counts[4] = {};
    using Clock = std::chrono::steady_clock;
    auto begin = Clock::now();
    while (std::chrono::duration<double>(Clock::now() - begin).count() <
           seconds) {
        N = low + int(random() % (high - low + 1));
        int size = least + int(random() % (most - least + 1));
        if (size > N - 2) continue;
        std::vector<int> lengths(N - 2);
        std::iota(lengths.begin(), lengths.end(), 2);
        std::shuffle(lengths.begin(), lengths.end(), random);
        lengths.resize(size);
        Tree p(N + 1, 0);
        for (int tries = 0; tries < 300; ++tries) {
            for (int d : lengths) p[d] = char(1 + random() % (N - d));
            p[1] = char(random() % N);
            if (!is_tree(p)) continue;
            Outcome outcome = explore(p);
            ++counts[outcome];
            if (outcome == closed_leaf) {
                std::printf("closed with a unit leaf, N=%d:", N);
                for (int d = 1; d <= N; ++d) std::printf(" %d", p[d]);
                std::puts("");
            }
            break;
        }
    }
    std::printf("%d<=N<=%d, %d to %d lengths off 0: %ld increased, closed %ld "
                "without and %ld with a unit leaf, %ld undecided\n",
                low, high, least, most, counts[increased],
                counts[closed_no_leaf], counts[closed_leaf], counts[undecided]);
}

int main(int c, char** v) {
    std::string_view mode = c > 1 ? v[1] : "";
    if (mode == "all" && c > 2) {
        N = std::atoi(v[2]);
        if (N < 3 || N > 13) return 1;
        exhaustive(c == 3);
    } else if (mode == "random" && c == 8 && std::atoi(v[4]) < 63) {
        sample(v);
    } else {
        std::fprintf(stderr, "See the comment at the top of this file.\n");
        return 1;
    }
}
