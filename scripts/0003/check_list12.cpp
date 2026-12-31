// Check the 3-core calculation in workbook/list-1-2-3-extensions/three-core.md.
// Input consists of connected simple graphs in graph6 format, one per line.
// All coefficient computations use unsigned arithmetic modulo 2^64.
// With --show, print graph6, the matching bitmask in graph6 edge order,
// and the residue of the nonzero coefficient on each successful line.

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Mask = uint32_t;
using Value = uint64_t;

struct Edge {
    int u, v;
};

constexpr int limit = 30;
constexpr Mask bit(int i) { return Mask{1} << i; }
constexpr Mask first(Mask x) { return x & -x; }

// A column is the list of factors containing a variable, including signs.
struct Column {
    Mask pos, neg;
    Mask support() const { return pos | neg; }
};

struct Permanent {
    std::array<Column, limit> col;
    std::array<Mask, limit + 1> support;

    // A collision just evicts the old entry. Check both keys on lookup.
    struct Entry {
        Mask trial, rows;
        Value sum;
    };
    std::array<Entry, bit(18)> cache{};
    Mask trial = 0;

    // Permanent on the given rows and the first popcount(rows) columns.
    Value expand(Mask rows) {
        if (!rows) return 1;
        Entry &slot = cache[(rows * 2654435761U) >> 14];
        if (slot.trial == trial && slot.rows == rows) return slot.sum;
        int k = std::popcount(rows) - 1;

        // Any remaining row missing from the other columns must be
        // assigned to column k.
        Mask forced = rows & ~support[k];
        Mask choices = rows & col[k].support();
        if (forced) choices &= forced;
        Value sum = 0;
        if (std::popcount(forced) <= 1) {
            for (Mask a = choices; a; a ^= first(a)) {
                Value v = expand(rows ^ first(a));
                sum += (first(a) & col[k].pos) ? v : -v;
            }
        }
        slot = {trial, rows, sum};
        return sum;
    }

    Value compute(int m) {
        if (++trial == 0) throw std::overflow_error("trial counter");
        // Greedily process columns that add few new rows, then short ones.
        Mask touched = 0;
        for (int k = m - 1; k >= 0; --k) {
            int best = -1, score = 10000;
            for (int i = 0; i <= k; ++i) {
                Mask s = col[i].support();
                int x = 32 * std::popcount(s & ~touched) + std::popcount(s);
                if (x < score) { best = i; score = x; }
            }
            std::swap(col[best], col[k]);
            touched |= col[k].support();
        }
        support[0] = 0;
        for (int i = 0; i < m; ++i)
            support[i + 1] = support[i] | col[i].support();
        return expand(bit(m) - 1);
    }
};
Permanent permanent;

struct Graph {
    int n, m = 0;
    std::array<Edge, limit> edge;
    std::array<Column, limit> atVertex{}, atEdge{};
    Mask witness;
    Value coeff;

    explicit Graph(const std::string &s) {
        for (unsigned char c : s) {
            if (c < 63 || c > 126) throw std::invalid_argument("graph6 byte");
        }
        n = s.at(0) - 63;
        if (n < 1 || n > limit ||
            s.size() != std::size_t(1 + (n * (n - 1) + 11) / 12))
            throw std::invalid_argument("graph6 size");
        int k = 0;
        for (int v = 0; v < n; ++v) {
            for (int u = 0; u < v; ++u, ++k) {
                if (!((s[1 + k/6] - 63) & bit(5 - k%6))) continue;
                if (m >= limit) throw std::invalid_argument("too many edges");
                edge[m] = {u, v};
                atVertex[u].pos |= bit(m);
                atVertex[v].neg |= bit(m);
                ++m;
            }
        }
        // An edge variable occurs in the factors at its endpoints.
        // Its contributions to its own factor cancel.
        for (int i = 0; i < m; ++i) {
            auto [u, v] = edge[i];
            Column a = atVertex[u], b = atVertex[v];
            atEdge[i] = {(a.pos | b.pos) & ~bit(i), (a.neg | b.neg) & ~bit(i)};
        }
    }

    // Replace each matched edge variable by the variable at its
    // smaller endpoint. Unmatched edges retain their variables.
    bool verify(Mask matching) {
        for (int i = 0; i < m; ++i) {
            permanent.col[i] = (matching & bit(i))
                ? atVertex[edge[i].u] : atEdge[i];
        }
        witness = matching;
        coeff = permanent.compute(m);
        return coeff != 0;
    }

    bool search(int start, Mask used, Mask matching) {
        if (verify(matching)) return true;
        for (int i = start; i < m; ++i) {
            auto [u, v] = edge[i];
            Mask pair = bit(u) | bit(v);
            if (!(used & pair) && search(i + 1, used | pair, matching | bit(i)))
                return true;
        }
        return false;
    }

    bool good() {
        Mask used = 0, greedy = 0;
        for (int i = 0; i < m; ++i) {
            auto [u, v] = edge[i];
            Mask pair = bit(u) | bit(v);
            if (!(used & pair)) {
                greedy |= bit(i);
                used |= pair;
            }
        }
        return verify(greedy) || search(0, 0, 0);
    }
};

int main(int argc, char **argv) {
    if (argc > 2 || (argc == 2 && std::string(argv[1]) != "--show")) {
        std::cerr << "usage: check_list12 [--show] < graphs.g6\n";
        return 2;
    }
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string s;
    int total = 0, bad = 0;
    while (std::cin >> s) {
        Graph g(s);
        if (!g.good()) {
            std::cerr << "No matching found for " << s << '\n';
            ++bad;
        } else if (argc > 1) {
            std::cout << s << ' ' << g.witness << ' ' << g.coeff << '\n';
        }
        ++total;
    }
    std::cerr << total << " graphs, " << bad << " failures, "
              << permanent.trial << " coefficients\n";
    return bad != 0 || !total || std::cin.bad();
}
