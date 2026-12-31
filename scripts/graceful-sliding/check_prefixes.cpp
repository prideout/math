// Exact prefix recursion for workbook/graceful-sliding/staircases.md.
// clang++ -std=c++20 -O3 -pthread check_prefixes.cpp -o /tmp/prefixes
// /tmp/prefixes 11 --audit
// /tmp/prefixes 15 --gates
// /tmp/prefixes 16 --stairs
// /tmp/prefixes 22 23 --parallel
// /tmp/prefixes 12 --audit --compact
// /tmp/prefixes 10 --compact --root-sets --audit
// /tmp/prefixes 17 --compact --root-sets
// /tmp/prefixes 19 --compact --root-prefixes
// /tmp/prefixes 10 --compact --internal --audit
// /tmp/prefixes 20 --compact --internal
// /tmp/prefixes 23 22 --compact --jobs 5

#include "prefix_search.hpp"

// Independent audit at small orders. For every distinct prefix word,
// enumerate every actual position vector and join those differing in
// one coordinate. Check the entire equivalence relation on completions.
struct Audit {
    Search& search;
    std::unordered_map<std::string, bool> visited;
    U64 split = 0, vectors = 0;

    int label(const Split* s, int m, U64 tree, Word w) {
        if (!s) return 0;
        int p = (tree >> (4 * (m - 1))) & 15;
        int i = p;
        if (search.compact && m <= 7) {
            Graph g;
            g.init(w, search.n, 0);
            i = g.pair(w, p, m);
        }
        int v = s->at[i];
        if (v < 0) return -1 - v;
        const auto& e = s->branches[v];
        return e.to_parent.at(label(e.child.get(), m - 1, tree, w.merge(p, m)));
    }

    void enumerate(Word w, int m, U64 tree, std::vector<U64>& trees) {
        if (!m) {
            trees.push_back(tree);
            return;
        }
        for (int p = search.lo(m); p <= search.hi(m); ++p)
            if (w.valid(p, m))
                enumerate(w.merge(p, m), m - 1,
                          tree | (U64(p) << (4 * (m - 1))), trees);
    }

    void visit(Word w, int m) {
        std::string key(w.s, w.s + search.n);
        if (!visited.emplace(key, true).second) return;
        Result result = search.solve(w, m);
        split += bool(result);
        std::vector<U64> trees;
        enumerate(w, m, 0, trees);
        vectors += trees.size();
        Classes c;
        c.add(trees.size());
        std::unordered_map<U64, int> first;
        for (int j = 0; j < m; ++j) {
            first.clear();
            U64 mask = ~(U64(15) << (4 * j));
            for (int i = 0; i < int(trees.size()); ++i) {
                auto [it, fresh] = first.emplace(trees[i] & mask, i);
                if (!fresh) c.join(i, it->second);
            }
        }
        if (c.count != size(result)) throw std::logic_error("wrong count");
        std::vector<int> matched(c.count, -1);
        for (int i = 0; i < int(trees.size()); ++i) {
            int& root = matched.at(label(result.get(), m, trees[i], w));
            if (root < 0) root = c.root(i);
            if (root != c.root(i)) throw std::logic_error("wrong partition");
        }
        if (m > 1)
            for (int p = search.lo(m); p <= search.hi(m); ++p)
                if (w.valid(p, m)) visit(w.merge(p, m), m - 1);
    }
};

// For a given component of the fibre, possible first labels in the
// root block on paths from the outside labels. 'inside' and 'pair'
// test the question about moving the largest free length.
struct Gates {
    struct Row {
        Mask entry[Limit]{};
        bool inside = false, pair = false;
    };
    using Rows = std::vector<Row>;
    Search& search;
    std::unordered_map<std::string, Rows> memo;
    U64 count = 0, bad_gates = 0, bad_pairs = 0;

    const Rows& test(Word w, int m) {
        int n = search.n;
        std::string key(w.s, w.s + n);
        auto [it, fresh] = memo.try_emplace(key);
        Rows& rows = it->second;
        if (!fresh) return rows;
        Result split = m ? search.solve(w, m) : nullptr;
        rows.resize(size(split));
        if (!m) return rows;
        count += rows.size();

        int l = 1, r = n - 1;
        while (!w.s[l]) ++l;
        while (!w.s[r]) --r;
        for (int p = 0; p + m <= n; ++p) {
            if (!w.valid(p, m)) continue;
            Word v = w.merge(p, m);
            const Rows& child = test(v, m - 1);
            int z = split ? split->at[p] : -1;
            int h = !w.s[p] ? p : !w.s[p + m] ? p + m : -1;
            Mask added = 0;
            if (h >= 0)
                for (int i = l; i <= r; ++i)
                    if (w.s[i] && !v.s[i]) added |= bit(i);

            bool inside = (p >= l && p + m <= r);
            for (int j = 0; j < int(child.size()); ++j) {
                int a = z < 0 ? -1 - z : split->branches.at(z).to_parent.at(j);
                auto& row = rows.at(a);
                row.inside |= inside;
                for (int u = l; u <= r; ++u) {
                    if (!w.s[u]) continue;
                    Mask e = child[j].entry[u];
                    row.entry[u] |= e & ~added;
                    // Every path entering the newly added block goes
                    // through h. Its vertices also enter the old root at h.
                    if (!v.s[u] || (e & added)) {
                        row.entry[u] |= bit(h);
                        if (!inside && (u - m >= l || u + m <= r))
                            row.pair = true;
                    }
                }
            }
        }

        for (const Row& row : rows) {
            bool bad = false;
            for (int u = l; u <= r; ++u) {
                if (!w.s[u]) continue;
                Mask e = row.entry[u];
                if (!e) throw std::logic_error("missing entry");
                if (u >= m)
                    bad |= !(e & (bit(r + 1) - bit(std::min(u - m, l))));
                if (u + m <= n)
                    bad |= !(e & (bit(std::max(u + m, r) + 1) - bit(l)));
            }
            bad_gates += bad;
            bad_pairs += row.pair && !row.inside;
        }
        return rows;
    }
};

// The first two targets of a nonnested position b are the two nested
// positions. Test each separately, then all closer positions together.
// A constant classifier on the target side joins every component with
// a common completion to the same extra index.
void stairs(Search& s) {
    int n = s.n;
    U64 total = 0, same = 0, opposite = 0, neither = 0, bad = 0;
    for (int m = n - 2; m >= 2; --m) {
        for (int a = 0; 2 * a <= n - m - 1; ++a) {
            Word w;
            for (int i = a + 1; i <= a + m; ++i) w.s[i] = i;
            for (int b = 0; b <= n - m; ++b) {
                if (!w.valid(b, m) || b == a || b == a + 1) continue;
                Result r = s.solve(w.merge(b, m), m - 1);
                int u = size(r);
                auto test = [&](int lo, int hi) {
                    Classes c;
                    c.add(u + 1);
                    std::vector<int> v(u + 1);
                    std::iota(v.begin(), v.end(), 0);
                    for (int p = lo; p <= hi; ++p) {
                        if (!w.valid(p, m)) continue;
                        s.meet(c, b, p, m, w, m - 1, {r.get(), v.data()},
                               {nullptr, v.data() + u});
                    }
                    std::vector<bool> found(u);
                    for (int j = 0; j < u; ++j)
                        found[j] = c.root(j) == c.root(u);
                    return found;
                };
                auto p = test(a, a);
                auto q = test(a + 1, a + 1);
                if (b > a) std::swap(p, q);
                auto closer = b < a ? test(b + 1, a - 1) : test(a + 2, b - 1);
                total += u;
                for (int j = 0; j < u; ++j) {
                    if (p[j] && q[j]) continue;
                    if (p[j])
                        ++same;
                    else if (q[j])
                        ++opposite;
                    else {
                        ++neither;
                        if (!closer[j]) ++bad;
                    }
                }
            }
        }
    }
    std::cout << n + 1 << " vertices, " << total << " classes, " << same
              << " same end only, " << opposite << " opposite end only, "
              << neither << " neither nested, " << bad << " no better move\n";
}

// Keep the longest edge and omit the position 0 for the specified
// lengths. All acyclic prefixes still extend, even if all positions 0
// are omitted for the shorter lengths. On [1,n] the step-m graph has
// m components, while the prefix has m+1. With both extremes banned
// at shorter lengths, e_(n-1) still meets [1,n-1], so this interval
// also represents every component when we need the same argument.
int root_tests(Search& s, Word w, bool all, bool audit) {
    s.saved_bans.resize(s.cache.size());
    U64 words = 0, vectors = 0;
    Mask count = all ? bit(s.n - 1) : Mask(s.n - int(s.both));
    for (Mask j = 0; j < count; ++j) {
        s.banned = all ? j << 1 : bit(j + 1) - 2;
        if (audit) {
            Audit a{s, {}};
            a.visit(w, s.n - 1);
            words += a.visited.size();
            vectors += a.vectors;
        }
        auto result = s.solve(w, s.n - 1);
        if (result) {
            std::cout << size(result) << " components with bans";
            for (int d = 1; d < s.n; ++d)
                if (s.lo(d)) std::cout << ' ' << d;
            std::cout << '\n';
            return 1;
        }
    }
    std::cout << s.n + 1 << " vertices, " << count
              << (all      ? " subsets"
                  : s.both ? " internal segments"
                           : " initial segments")
              << ", all connected";
    if (audit)
        std::cout << ", " << words << " words, " << vectors << " vectors";
    std::cout << '\n';
    return 0;
}

int main(int argc, char** argv) {
    int n = argc >= 2 ? std::stoi(argv[1]) - 1 : 0;
    bool audit = false, parallel = false, gates = false, staircase = false;
    bool compact = false, subsets = false, initial = false;
    bool both = false;
    int workers = 0;
    int bits = 20;
    for (int i = 2; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--jobs" && i + 1 < argc) {
            workers = std::stoi(argv[++i]);
            if (!workers) workers = -1;
        } else if (arg == "--compact")
            compact = true;
        else if (arg == "--audit")
            audit = true;
        else if (arg == "--root-sets")
            subsets = true;
        else if (arg == "--root-prefixes")
            initial = true;
        else if (arg == "--internal")
            both = true;
        else if (arg == "--parallel")
            parallel = true;
        else if (arg == "--gates")
            gates = true;
        else if (arg == "--stairs")
            staircase = true;
        else
            bits = std::stoi(arg);
    }
    if (n < 3 || n >= Limit || bits < (compact ? 2 : 0) ||
        bits > (compact ? 23 : 25) || (compact && gates) || workers < 0 ||
        workers > 12 || (workers && n < 12) ||
        ((audit || subsets || initial || both) + parallel + gates + staircase +
             (workers > 0) >
         1) ||
        (int(subsets) + int(initial) + int(both) > 1) || (audit && n >= 12) ||
        (parallel && n < 5)) {
        std::cerr << "usage: check_prefixes vertices [cache_bits]"
                  << " [--compact] [--audit] [--root-sets | --root-prefixes | "
                     "--internal]\n"
                  << "or use [--compact] [--parallel | --jobs n | --gates "
                     "| --stairs]\n"
                  << "vertices 4..24 (4..12 for audit, 6..24 for parallel),"
                  << " cache_bits 0..25\n"
                  << "compact needs 2..23 cache bits and excludes gates\n"
                  << "jobs needs 13..24 vertices and 1..12 workers\n";
        return 2;
    }
    Word w;
    for (int i = 0; i < n; ++i) w.s[i] = i;
    Search s(n, (parallel || workers) ? 10 : bits, compact);
    s.both = both;
    if (subsets || initial || both) return root_tests(s, w, subsets, audit);
    if (gates) {
        Gates g{s, {}};
        g.test(w, n - 1);
        std::cout << n + 1 << " vertices, " << g.memo.size() - 1 << " words, "
                  << g.count << " components, " << g.bad_gates
                  << " fail gates, " << g.bad_pairs << " fail pairs\n";
        return 0;
    }
    if (staircase) {
        stairs(s);
        return 0;
    }
    if (audit) {
        Audit a{s, {}};
        a.visit(w, n - 1);
        std::cout << n + 1 << " vertices, " << a.visited.size() << " words, "
                  << a.split << " split, " << a.vectors << " vectors\n";
        return 0;
    }
    Result answer = workers ? s.queue(w.merge(0, n - 1), bits, workers)
                            : s.check(w.merge(0, n - 1), parallel, bits);
    std::cout << n + 1 << " vertices, " << size(answer)
              << " component(s) with second-longest edge fixed, "
              << s.stats.solved << " cache misses, " << s.stats.split
              << " split, largest count " << s.stats.largest << '\n';
    return answer ? 1 : 0;
}
