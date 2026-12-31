// Search for transfer sets, as in "A sufficient condition using transfers"
// in workbook/list-1-2-3-extensions/transfers.md.
//
// Build:  clang++ -std=c++20 -O2 -o check_transfers check_transfers.cpp
// Usage:  geng -qc 5 | ./check_transfers K S TV TE
//
// Reads connected graphs in graph6 format, one per line. Candidates are the
// integer vectors r with |r_v| <= K and sum S. The threshold is TV/2 for
// every coordinate and TE/2 for every sum of adjacent coordinates. TV and TE
// must be odd, so no candidate lies on a threshold.
//
// The exact test of the workbook: for an edge uv, the candidates that agree
// off u, v lie on one line in the direction e_u - e_v. Delete all candidates
// left on such a line if they all give the same signs. Repeat until nothing
// changes. What remains is the largest transfer set among the candidates.
//
// Prints the size of that set for each graph, and exits with status 1 if it
// is empty for some graph.

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

namespace {

struct Graph {
    int n = 0;
    std::vector<std::pair<int, int>> edges;
    std::vector<std::vector<int>> nbrs;
};

Graph parse_graph6(const std::string& s) {
    Graph g;
    g.n = s[0] - 63;
    g.nbrs.assign(g.n, {});
    int k = 0;
    for (int j = 1; j < g.n; ++j)
        for (int i = 0; i < j; ++i, ++k)
            if ((s[1 + k / 6] - 63) >> (5 - k % 6) & 1) {
                g.edges.push_back({i, j});
                g.nbrs[i].push_back(j);
                g.nbrs[j].push_back(i);
            }
    return g;
}

struct Search {
    const Graph& g;
    int K, S, TV, TE, width;
    int64_t count = 1;  // candidates are indexed by their first n-1 entries

    Search(const Graph& graph, int k, int s, int tv, int te)
        : g(graph), K(k), S(s), TV(tv), TE(te), width(2 * k + 1) {
        for (int i = 0; i + 1 < g.n; ++i) count *= width;
    }

    void decode(int64_t idx, int* r) const {
        int sum = 0;
        for (int i = 0; i + 1 < g.n; ++i) {
            r[i] = int(idx % width) - K;
            idx /= width;
            sum += r[i];
        }
        r[g.n - 1] = S - sum;
    }

    int64_t encode(const int* r) const {
        int64_t idx = 0;
        for (int i = g.n - 2; i >= 0; --i) idx = idx * width + (r[i] + K);
        return idx;
    }

    bool in_box(const int* r) const { return r[g.n - 1] >= -K && r[g.n - 1] <= K; }

    // Signs of the forms that change along the line for the edge uv.
    uint32_t signs(const int* r, int u, int v) const {
        uint32_t cell = 0;
        int bit = 0;
        cell |= uint32_t(2 * r[u] > TV) << bit++;
        cell |= uint32_t(2 * r[v] > TV) << bit++;
        for (int x : g.nbrs[u])
            if (x != v) cell |= uint32_t(2 * (r[u] + r[x]) > TE) << bit++;
        for (int y : g.nbrs[v])
            if (y != u) cell |= uint32_t(2 * (r[v] + r[y]) > TE) << bit++;
        return cell;
    }

    // Index of the first candidate on the line through r for the edge uv.
    int64_t line_start(const int* r0, int u, int v) const {
        int r[32];
        for (int i = 0; i < g.n; ++i) r[i] = r0[i];
        int t = std::min(r[u] + K, K - r[v]);
        r[u] -= t;
        r[v] += t;
        return encode(r);
    }

    int64_t run() {
        const int m = int(g.edges.size());
        std::vector<uint8_t> alive(count, 0);
        std::vector<std::vector<uint8_t>> todo(m, std::vector<uint8_t>(count, 0));
        int64_t size = 0;
        int r[32];
        for (int64_t i = 0; i < count; ++i) {
            decode(i, r);
            if (!in_box(r)) continue;
            alive[i] = 1;
            ++size;
            for (int e = 0; e < m; ++e) {
                int u = g.edges[e].first, v = g.edges[e].second;
                if (r[u] == -K || r[v] == K) todo[e][i] = 1;
            }
        }
        std::vector<int64_t> line;
        for (bool changed = true; changed && size;) {
            changed = false;
            for (int e = 0; e < m; ++e) {
                int u = g.edges[e].first, v = g.edges[e].second;
                for (int64_t i = 0; i < count; ++i) {
                    if (!todo[e][i]) continue;
                    todo[e][i] = 0;
                    decode(i, r);
                    line.clear();
                    bool mixed = false;
                    uint32_t first = 0;
                    for (; r[u] <= K && r[v] >= -K; ++r[u], --r[v]) {
                        int64_t j = encode(r);
                        if (!alive[j]) continue;
                        uint32_t cell = signs(r, u, v);
                        if (line.empty()) first = cell;
                        if (cell != first) {
                            mixed = true;
                            break;
                        }
                        line.push_back(j);
                    }
                    if (mixed || line.empty()) continue;
                    changed = true;
                    for (int64_t j : line) {
                        alive[j] = 0;
                        --size;
                        int q[32];
                        decode(j, q);
                        for (int f = 0; f < m; ++f)
                            if (f != e)
                                todo[f][line_start(q, g.edges[f].first,
                                                   g.edges[f].second)] = 1;
                    }
                }
            }
        }
        return size;
    }
};

}  // namespace

int main(int argc, char** argv) {
    if (argc != 5) {
        std::fprintf(stderr, "usage: %s K S TV TE < graphs.g6\n", argv[0]);
        return 2;
    }
    int K = std::atoi(argv[1]), S = std::atoi(argv[2]);
    int TV = std::atoi(argv[3]), TE = std::atoi(argv[4]);
    if (TV % 2 == 0 || TE % 2 == 0) {
        std::fprintf(stderr, "TV and TE must be odd\n");
        return 2;
    }
    int status = 0;
    std::string line;
    while (std::getline(std::cin, line)) {
        if (line.empty()) continue;
        Graph g = parse_graph6(line);
        if (g.n < 2 || g.n > 32) continue;
        int64_t size = Search(g, K, S, TV, TE).run();
        std::printf("%s %s %lld\n", line.c_str(), size ? "found" : "none",
                    (long long)size);
        std::fflush(stdout);
        if (!size) status = 1;
    }
    return status;
}
