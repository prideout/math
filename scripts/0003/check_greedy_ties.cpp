// Check the experiments in "Ties among largest offers" in
// workbook/list-1-2-3-extensions/greedy.md.
//
// Build:  clang++ -std=c++20 -O2 -o check_greedy_ties check_greedy_ties.cpp
//
// ./check_greedy_ties example
//     The seven-vertex example. Prints one successful run, then checks that
//     every run following the rule of most missed levels gets stuck.
//
// ./check_greedy_ties random N MAXP MAXG COUNT SEED
//     COUNT random instances on N <= 8 vertices with integer offsets in
//     [0, MAXP] and integer gaps in [1, MAXG]. For each it searches for a
//     careful run: one in which no two adjacent unfinished vertices are ever
//     both pinned. It also tries one uniformly random run, to show how often
//     the choice matters.
//
// All data are integers, so every comparison is exact.

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>

namespace {

constexpr int kInf = 1 << 28;

struct Instance {
    int n = 0;
    int adj[8] = {};   // adjacency bitmasks
    int a[8][8] = {};  // edge gaps
    int b[8] = {};     // vertex gaps
    int p0[8] = {};    // totals with every label low
};

struct State {
    int unfinished = 0;
    int p[8] = {};  // current totals, own label and edges to unfinished low
    int h[8] = {};  // smallest total of a finished neighbor
    int missed[8] = {};
    int level = kInf;
    int offered = 0;  // vertices with an offer at the current level
};

struct Move {
    int v, high, raised, total;
};

// A pinned vertex can no longer raise its own label.
bool pinned(const Instance& g, const State& s, int v) {
    return s.p[v] + g.b[v] >= s.h[v];
}

// All offers equal to the largest offer. Returns that offer.
int largest_offers(const Instance& g, const State& s, std::vector<Move>& out) {
    int best = -kInf;
    out.clear();
    for (int v = 0; v < g.n; ++v) {
        if (!(s.unfinished >> v & 1)) continue;
        int nbrs = g.adj[v] & s.unfinished;
        for (int high = 0; high < 2; ++high) {
            for (int w = nbrs;; w = (w - 1) & nbrs) {
                int total = s.p[v] + high * g.b[v];
                bool ok = true;
                for (int x = 0; x < g.n; ++x)
                    if (w >> x & 1) total += g.a[v][x];
                if (total >= s.h[v] || total < best) ok = false;
                for (int x = 0; x < g.n && ok; ++x)
                    if (w >> x & 1)
                        if (s.p[x] + g.a[v][x] >= std::min(total, s.h[x]))
                            ok = false;
                if (ok) {
                    if (total > best) {
                        best = total;
                        out.clear();
                    }
                    out.push_back({v, high, w, total});
                }
                if (w == 0) break;
            }
        }
    }
    return best;
}

State finish(const Instance& g, const State& s, const Move& m) {
    State t = s;
    t.unfinished &= ~(1 << m.v);
    for (int x = 0; x < g.n; ++x) {
        if (!((g.adj[m.v] & t.unfinished) >> x & 1)) continue;
        if (m.raised >> x & 1) t.p[x] += g.a[m.v][x];
        t.h[x] = std::min(t.h[x], m.total);
    }
    return t;
}

// The moves allowed at the largest offer T. A vertex whose current total is T
// must be finished unchanged first, and no vertex may finish at T while an
// unfinished neighbor has total T. Returns false if two adjacent unfinished
// vertices both have total T, which is the only way to get stuck.
bool allowed_moves(const Instance& g, State& s, std::vector<Move>& moves) {
    std::vector<Move> all;
    int T = largest_offers(g, s, all);
    if (T != s.level) {  // a level ends: count a miss for each vertex left
        for (int v = 0; v < g.n; ++v)
            if ((s.offered & s.unfinished) >> v & 1) ++s.missed[v];
        s.level = T;
        s.offered = 0;
    }
    int at_t = 0;
    for (const Move& m : all) s.offered |= 1 << m.v;
    for (int v = 0; v < g.n; ++v)
        if ((s.unfinished >> v & 1) && s.p[v] == T) at_t |= 1 << v;
    for (int v = 0; v < g.n; ++v)
        if ((at_t >> v & 1) && (g.adj[v] & at_t)) return false;
    moves.clear();
    for (const Move& m : all) {
        if (at_t && !(at_t >> m.v & 1)) continue;
        if (g.adj[m.v] & at_t & s.unfinished) continue;
        moves.push_back(m);
    }
    return !moves.empty();
}

bool no_adjacent_pinned(const Instance& g, const State& s) {
    for (int v = 0; v < g.n; ++v) {
        if (!(s.unfinished >> v & 1) || !pinned(g, s, v)) continue;
        int others = g.adj[v] & s.unfinished;
        for (int x = 0; x < g.n; ++x)
            if ((others >> x & 1) && pinned(g, s, x)) return false;
    }
    return true;
}

enum class Rule { any, careful, most_missed };

// Restrict moves to vertices in some independent set of offering vertices,
// containing those at total T, with the largest total number of misses.
void most_missed_filter(const Instance& g, const State& s,
                        std::vector<Move>& moves) {
    int offering = 0, at_t = 0;
    for (const Move& m : moves) {
        offering |= 1 << m.v;
        if (s.p[m.v] == m.total) at_t |= 1 << m.v;
    }
    long best = -1;
    int allowed = 0;
    for (int set = offering; set; set = (set - 1) & offering) {
        if ((set & at_t) != at_t) continue;
        bool independent = true;
        long weight = 0;
        for (int v = 0; v < g.n && independent; ++v) {
            if (!(set >> v & 1)) continue;
            if (g.adj[v] & set) independent = false;
            weight += s.missed[v];
        }
        if (!independent) continue;
        if (weight > best) {
            best = weight;
            allowed = 0;
        }
        if (weight == best) allowed |= set;
    }
    std::vector<Move> kept;
    for (const Move& m : moves)
        if (allowed >> m.v & 1) kept.push_back(m);
    moves = kept;
}

bool search(const Instance& g, State s, Rule rule, std::vector<Move>* path) {
    if (!s.unfinished) return true;
    std::vector<Move> moves;
    if (!allowed_moves(g, s, moves)) return false;
    if (rule == Rule::most_missed) most_missed_filter(g, s, moves);
    for (const Move& m : moves) {
        State t = finish(g, s, m);
        if (rule == Rule::careful && !no_adjacent_pinned(g, t)) continue;
        if (search(g, t, rule, path)) {
            if (path) path->insert(path->begin(), m);
            return true;
        }
    }
    return false;
}

bool random_run(const Instance& g, State s, std::mt19937& rng) {
    std::vector<Move> moves;
    while (s.unfinished) {
        if (!allowed_moves(g, s, moves)) return false;
        s = finish(g, s, moves[rng() % moves.size()]);
    }
    return true;
}

State start(const Instance& g) {
    State s;
    s.unfinished = (1 << g.n) - 1;
    for (int v = 0; v < g.n; ++v) {
        s.p[v] = g.p0[v];
        s.h[v] = kInf;
    }
    return s;
}

void add_edge(Instance& g, int u, int v, int gap) {
    g.adj[u] |= 1 << v;
    g.adj[v] |= 1 << u;
    g.a[u][v] = g.a[v][u] = gap;
}

int example() {
    // K7 minus the edges 02, 25, 34. Edges 05, 12, 13, 24 have gap 1, all
    // other edges gap 2.
    Instance g;
    g.n = 7;
    int p0[] = {2, 1, 0, 2, 1, 2, 0}, b[] = {1, 2, 1, 1, 2, 1, 1};
    for (int v = 0; v < 7; ++v) {
        g.p0[v] = p0[v];
        g.b[v] = b[v];
    }
    for (int u = 0; u < 7; ++u)
        for (int v = u + 1; v < 7; ++v) {
            int key = 10 * u + v;
            if (key == 2 || key == 25 || key == 34) continue;
            bool one = key == 5 || key == 12 || key == 13 || key == 24;
            add_edge(g, u, v, one ? 1 : 2);
        }
    std::vector<Move> path;
    bool some = search(g, start(g), Rule::any, &path);
    std::printf("some run finishes: %s\n", some ? "yes" : "no");
    for (const Move& m : path) {
        std::printf("  finish %d at %d, vertex label %s, raise", m.v, m.total,
                    m.high ? "high" : "low");
        for (int x = 0; x < g.n; ++x)
            if (m.raised >> x & 1) std::printf(" %d%d", m.v, x);
        std::printf("\n");
    }
    bool rule = search(g, start(g), Rule::most_missed, nullptr);
    std::printf("some run with most missed levels finishes: %s\n",
                rule ? "yes" : "no");
    return some && !rule ? 0 : 1;
}

int random_check(int n, int maxp, int maxg, long count, unsigned seed) {
    std::mt19937 rng(seed);
    long random_failures = 0, failures = 0;
    for (long t = 0; t < count; ++t) {
        Instance g;
        g.n = n;
        int density = rng() % 3;  // keep each edge with prob. 1, 3/4 or 1/2
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (density == 0 || rng() % 4 >= unsigned(density))
                    add_edge(g, u, v, 1 + rng() % maxg);
        for (int v = 0; v < n; ++v) {
            g.p0[v] = rng() % (maxp + 1);
            g.b[v] = 1 + rng() % maxg;
        }
        State s = start(g);
        if (!random_run(g, s, rng)) ++random_failures;
        if (!search(g, s, Rule::careful, nullptr)) {
            ++failures;
            std::printf("no careful run:");
            for (int v = 0; v < n; ++v)
                std::printf(" p%d=%d b%d=%d", v, g.p0[v], v, g.b[v]);
            for (int u = 0; u < n; ++u)
                for (int v = u + 1; v < n; ++v)
                    if (g.adj[u] >> v & 1) std::printf(" %d%d:%d", u, v, g.a[u][v]);
            std::printf("\n");
        }
    }
    std::printf("n=%d offsets<=%d gaps<=%d: %ld instances, %ld random runs "
                "stuck, %ld without a careful run\n",
                n, maxp, maxg, count, random_failures, failures);
    return failures ? 1 : 0;
}

}  // namespace

int main(int argc, char** argv) {
    std::string mode = argc > 1 ? argv[1] : "";
    if (mode == "example") return example();
    if (mode == "random" && argc == 7)
        return random_check(std::atoi(argv[2]), std::atoi(argv[3]),
                            std::atoi(argv[4]), std::atol(argv[5]),
                            unsigned(std::atol(argv[6])));
    std::fprintf(stderr,
                 "usage: %s example\n       %s random N MAXP MAXG COUNT SEED\n",
                 argv[0], argv[0]);
    return 2;
}
