// Two finite checks for the width-three lemma in
// workbook/graceful-sliding/edge-intervals.md.
// clang++ -std=c++20 -O3 check_nested.cpp -o /tmp/nested
// /tmp/nested
// /tmp/nested --compact

#include "prefix_search.hpp"
#include <array>
#include <set>

void require(bool ok) {
    if (!ok) throw std::logic_error("failed width-three certificate");
}

// The leftmost and rightmost four labels together carry a partition
// into five blocks. All other labels are singletons.
using Ends = std::array<int, 8>;
Word expand(const Ends& a, int m) {
    Word w;
    for (int i = 0; i <= m + 3; ++i) w.s[i] = i;
    auto pos = [m](int i) { return i < 4 ? i : i + m - 4; };
    for (int i = 0; i < 8; ++i) {
        int j = 0;
        while (a[j] != a[i]) ++j;
        w.s[pos(i)] = pos(j);
    }
    return w;
}

bool covers(Word w, int l, int r, int count) {
    Mask seen = 0;
    for (int i = l; i <= r; ++i) seen |= bit(w.s[i]);
    return __builtin_popcount(seen) == count;
}

// The classifier used here allows all positions in the original window.
// Restrict its input to nested windows. When it becomes constant, add
// that value without testing for a nested suffix. This can only overcount.
void visit(Search& s, Word w, int d, int l, const Split* a,
           const std::vector<int>& values, std::set<int>& hits) {
    if (!a) {
        hits.insert(values.at(0));
        return;
    }
    Graph g;
    if (s.compact && d <= Cutoff) g.init(w, s.n, 0);
    for (int p = l; p <= l + 3; ++p) {
        if (!w.valid(p, d)) continue;
        int i = s.compact && d <= Cutoff ? g.pair(w, p, d) : p;
        int z = a->at[i];
        Word child = w.merge(p, d);
        for (int b = 0; b < 2; ++b) {
            if (!covers(child, l + b, l + b + d + 2, d)) continue;
            if (z < 0) {
                hits.insert(values.at(-z - 1));
                continue;
            }
            const auto& f = a->branches.at(z);
            std::vector<int> v;
            for (int j : f.to_parent) v.push_back(values.at(j));
            visit(s, child, d - 1, l + b, f.child.get(), v, hits);
        }
    }
}

// For every possible first position p and first deletion b, use bit
// 2p+b, with b=1 for deleting the left end. This is an upper bound on
// the set of possible starts of a nested completion.
Mask starts(Word w, int m) {
    Mask wanted = 0;
    for (int p = 0; p <= 3; ++p)
        if (w.valid(p, m))
            for (int b = 0; b < 2; ++b)
                if (covers(w.merge(p, m), b, b + m + 2, m))
                    wanted |= bit(2 * p + b);
    return wanted;
}

struct Outer {
    // The concrete model has m=11. Contract the middle [4,9],
    // a fixed star of lengths 1 through 5. Six rows remain.
    static constexpr int n = 14, m = 11, low = 6;
    static constexpr int count = 4 * 5 * 6 * 7 * 8 * 9;
    std::vector<int> nodes;
    std::vector<int> parent;
    std::vector<Mask> marks;
    int stride[m + 1]{};
    U64 trees = 0;
    Outer() : parent(count), marks(count) {
        int size = 1;
        for (int d = m; d >= low; --d) {
            stride[d] = size;
            size *= n - d + 1;
        }
        require(size == count);
    }
    int digit(int code, int d) const { return code / stride[d] % (n - d + 1); }
    int root(int i) {
        while (parent[i] != i) {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        return i;
    }
    void enumerate(Word w, int d, int code) {
        if (d < low) {
            nodes.push_back(code);
            parent[code] = code;
            marks[code] = 0;
            return;
        }
        for (int p = 0; p + d <= n; ++p)
            if (w.valid(p, d))
                enumerate(w.merge(p, d), d - 1, code + stride[d] * p);
    }
    // After the first deletion track the entire interval of possible
    // left endpoints. After the last deletion [l,l+8] must cover [4,9].
    Mask tags(int code) const {
        Mask result = 0;
        for (int b = 0; b < 2; ++b) {
            int l = b, r = b;
            for (int d = m - 1; d >= low; --d) {
                int p = digit(code, d);
                l = std::max(l, p - 3);
                r = std::min(r, p);
                if (l > r) break;
                ++r;
            }
            if (l <= r && l <= 4 && r >= 1)
                result |= bit(2 * digit(code, m) + b);
        }
        return result;
    }
    void check(Word w) {
        Mask target = starts(w, m);
        require(target != 0);
        for (int i = 1; i <= 5; i++) w = w.merge(4, i);
        nodes.clear();
        std::fill(parent.begin(), parent.end(), -1);
        enumerate(w, m, 0);
        trees += nodes.size();
        for (int z : nodes) {
            for (int d = m; d >= low; --d) {
                int p = digit(z, d);
                for (int j = 0; j < p; ++j) {
                    int q = z - (p - j) * stride[d];
                    if (parent[q] < 0) continue;
                    // One link to the least member per coordinate line.
                    parent[root(z)] = root(q);
                    break;
                }
            }
        }
        bool found = false;
        for (int z : nodes) {
            Mask a = tags(z);
            require(!(a & ~target));
            found |= (marks[root(z)] |= a) == target;
        }
        require(found);
    }
};

struct Check {
    Search base;
    Outer outer;
    int partitions = 0, split = 0;
    explicit Check(bool compact) : base(13, 17, compact) {}
    void generate(Ends a, int i, int parts) {
        if (i < 8) {
            for (int j = 0; j <= parts && j < 5; j++) {
                a[i] = j;
                generate(a, i + 1, std::max(j + 1, parts));
            }
            return;
        }
        if (parts != 5) return;
        ++partitions;
        Word w = expand(a, 10);
        Result result = base.solve(w, 10);
        if (result) {
            ++split;
            std::set<int> hits;
            std::vector<int> v(size(result));
            std::iota(v.begin(), v.end(), 0);
            visit(base, w, 10, 0, result.get(), v, hits);
            require(hits.size() <= 1);
        }
        outer.check(expand(a, 11));
    }
};

int main(int argc, char** argv) {
    bool compact = argc == 2 && std::string(argv[1]) == "--compact";
    if (argc != 1 && !compact) return 2;
    Check c(compact);
    c.generate({}, 0, 0);
    require(c.partitions == 1050);
    std::cout << c.partitions << " end partitions, " << c.split
              << " split in full base graph, all nested starts together\n"
              << c.outer.trees << " outer trees, all first choices joined\n";
}
