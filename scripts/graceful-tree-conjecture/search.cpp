// Exhaustive searches for workbook/graceful-tree-conjecture.md, started by check_graceful.py.
//
//   search bipartite   trees on stdin: excess of the smallest bipartite range, and a labeling
//   search gracious    trees on stdin: a gracious labeling, and the inner vertices that have
//                      label 0 in none, with one of range m + 1 that has label 0 there
//   search rooted      trees on stdin: inner vertices for which no graceful labeling with
//                      label 0 there was found, and whether a range of m + 1 is enough
//   search relaxed     graphs on stdin: graceful and vertex-relaxed graceful labelings
//   search comet K N   whether the K-comet has a bipartite labeling into [0, N]
//
// Trees are parent arrays from "gentreeg -p", and graphs are in graph6 format.

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <map>
#include <random>
#include <sstream>
#include <string>
#include <vector>

using Mask = uint64_t;
using std::string, std::vector;

constexpr Mask bit(int i) { return Mask{1} << i; }

struct Tree {
    int n = 0;
    string line;
    vector<vector<int>> adj;

    bool read() {
        if (!std::getline(std::cin, line)) return false;
        std::istringstream in(line);
        vector<int> parent;
        for (int p; in >> p;) parent.push_back(p - 1);
        n = parent.size();
        adj.assign(n, {});
        for (int v = 0; v < n; v++) {
            if (parent[v] < 0) continue;
            adj[v].push_back(parent[v]);
            adj[parent[v]].push_back(v);
        }
        return true;
    }

    // Isomorphism type of the branch at v away from p.
    string type(int v, int p) const {
        vector<string> parts;
        for (int u : adj[v]) if (u != p) parts.push_back(type(u, v));
        std::sort(parts.begin(), parts.end());
        string s = "(";
        for (auto& part : parts) s += part;
        return s + ")";
    }
};

// The vertices in the order of a search from the root, with larger branches first.
struct Walk {
    const Tree& t;
    vector<int> order, parent, side, twin, label;
    int size[2] = {0, 0};

    Walk(const Tree& t, int root)
        : t(t), parent(t.n, -1), side(t.n), twin(t.n, -1), label(t.n) { visit(root); }

    void visit(int v) {
        order.push_back(v);
        size[side[v]]++;
        vector<std::pair<string, int>> children;
        for (int u : t.adj[v]) if (u != parent[v]) children.push_back({t.type(u, v), u});
        std::sort(children.begin(), children.end(), [](auto& a, auto& b) {
            return a.first.size() != b.first.size() ? a.first.size() > b.first.size() : a < b;
        });
        for (size_t i = 0; i < children.size(); i++) {
            auto& [type, u] = children[i];
            parent[u] = v;
            side[u] = !side[v];
            // Isomorphic branches at the same vertex get increasing labels.
            if (i > 0 && type == children[i - 1].first) twin[u] = children[i - 1].second;
            visit(u);
        }
    }
};

string join(const vector<int>& labels) {
    string s;
    for (int l : labels) s += std::to_string(l) + " ";
    return s;
}

// A bipartite labeling into [0, N] is the same as labels in [0, p] on one class and in [0, q] on
// the other, p + q + 1 = N, for which the sums over the edges are distinct.
struct Bipartite : Walk {
    Mask used[2], range[2], sums;

    explicit Bipartite(const Tree& t) : Walk(t, busiest(t)) {}

    static int busiest(const Tree& t) {
        int root = 0;
        for (int v = 0; v < t.n; v++) if (t.adj[v].size() > t.adj[root].size()) root = v;
        return root;
    }

    bool place(int i) {
        if (i == t.n) return true;
        int v = order[i], s = side[v], p = label[parent[v]];
        Mask free = range[s] & ~used[s] & ~(sums >> p);
        if (twin[v] >= 0) free &= ~(bit(label[twin[v]] + 1) - 1);
        for (; free; free &= free - 1) {
            int l = label[v] = __builtin_ctzll(free);
            used[s] ^= bit(l), sums ^= bit(l + p);
            bool ok = place(i + 1);
            used[s] ^= bit(l), sums ^= bit(l + p);
            if (ok) return true;
        }
        return false;
    }

    bool fits(int N) {
        for (int p = size[0] - 1; p <= N - size[1]; p++) {
            int top[2] = {p, N - 1 - p}, root = order[0];
            range[0] = bit(top[0] + 1) - 1, range[1] = bit(top[1] + 1) - 1;
            for (int l = 0; l <= top[side[root]]; l++) {
                used[0] = used[1] = sums = 0;
                label[root] = l, used[side[root]] = bit(l);
                if (place(1)) return true;
            }
        }
        return false;
    }
};

void bipartite() {
    for (Tree t; t.read();) {
        Bipartite b(t);
        int N = t.n - 1;
        while (!b.fits(N)) N++;
        for (int v = 0; v < t.n; v++) if (b.side[v]) b.label[v] = N - b.label[v];
        std::cout << N - (t.n - 1) << " | " << join(b.label) << "| " << t.line << "\n";
    }
}

// Labelings into [0, N] with distinct lengths and 0 at the root, in which every vertex at even
// distance from the root is smaller than its neighbors.
struct Gracious : Walk {
    int N = 0;
    Mask used = 1, lengths = 1;

    using Walk::Walk;

    bool place(int i) {
        if (i == t.n) return true;
        int v = order[i], p = label[parent[v]];
        int low = side[v] ? p + 1 : 0, high = side[v] ? N : p - 1;
        if (twin[v] >= 0) low = std::max(low, label[twin[v]] + 1);
        for (int l = low; l <= high; l++) {
            int d = std::abs(l - p);
            if ((used >> l & 1) || (lengths >> d & 1)) continue;
            label[v] = l;
            used ^= bit(l), lengths ^= bit(d);
            bool ok = place(i + 1);
            used ^= bit(l), lengths ^= bit(d);
            if (ok) return true;
        }
        return false;
    }

    bool fits(int range) { return N = range, place(1); }
};

void gracious() {
    for (Tree t; t.read();) {
        std::map<string, int> orbits;
        for (int v = 0; v < t.n; v++) if (t.adj[v].size() > 1) orbits.emplace(t.type(v, -1), v);
        bool found = false;
        for (auto& [type, v] : orbits) {
            Gracious g(t, v);
            bool ok = g.fits(t.n - 1);
            if (ok && found) continue;
            found |= ok;
            string labels = ok || g.fits(t.n) ? join(g.label) : "";
            std::cout << (ok ? "found " : "exception ") << v << " | " << labels << "| " << t.line
                      << "\n";
        }
    }
}

// Search with random restarts. Inner vertices come first and leaves last.
struct Rooted {
    const Tree& t;
    int N = 0;
    long budget = 0;
    vector<int> order, parent, twin, label;
    Mask used = 0, lengths = 0;
    std::mt19937 rng{1};

    explicit Rooted(const Tree& t) : t(t), label(t.n) {}

    int place(int i) {
        if (i == t.n) return 1;
        if (--budget < 0) return -1;
        int v = order[i], p = label[parent[v]], count = 0, options[64];
        for (int l = twin[v] >= 0 ? label[twin[v]] + 1 : 1; l <= N; l++)
            if (!(used >> l & 1) && !(lengths >> std::abs(l - p) & 1)) options[count++] = l;
        for (int j = 0; j < count; j++) {
            int pick = j + rng() % (count - j);
            if (rng() % 2)
                for (int k = j; k < count; k++)
                    if (std::abs(options[k] - p) > std::abs(options[pick] - p)) pick = k;
            std::swap(options[j], options[pick]);
            int l = label[v] = options[j], d = std::abs(l - p);
            used ^= bit(l), lengths ^= bit(d);
            int result = place(i + 1);
            used ^= bit(l), lengths ^= bit(d);
            if (result) return result;
        }
        return 0;
    }

    void shuffle(int root) {
        order = {root};
        parent.assign(t.n, -1);
        twin.assign(t.n, -1);
        vector<int> leaves, stack = {root};
        while (!stack.empty()) {
            int j = rng() % stack.size(), v = stack[j], last = -1;
            stack.erase(stack.begin() + j);
            if (v != root) order.push_back(v);
            for (int u : t.adj[v]) {
                if (u == parent[v]) continue;
                parent[u] = v;
                if (t.adj[u].size() > 1) { stack.push_back(u); continue; }
                twin[u] = last, last = u;
                leaves.push_back(u);
            }
        }
        std::stable_sort(leaves.begin(), leaves.end(), [&](int a, int b) {
            size_t x = t.adj[parent[a]].size(), y = t.adj[parent[b]].size();
            return x != y ? x > y : parent[a] < parent[b];
        });
        order.insert(order.end(), leaves.begin(), leaves.end());
    }

    bool find(int root, int range, int rounds) {
        N = range;
        double limit = 200;
        for (int i = 0; i < rounds; i++) {
            if (i % 8 == 7 && limit < 1e6) limit *= 1.4;
            shuffle(root);
            label[root] = 0, used = lengths = 1, budget = limit;
            int result = place(1);
            if (result >= 0) return result;
        }
        return false;
    }
};

void rooted() {
    long roots = 0;
    for (Tree t; t.read();) {
        std::map<string, int> orbits;
        for (int v = 0; v < t.n; v++) if (t.adj[v].size() > 1) orbits.emplace(t.type(v, -1), v);
        Rooted search(t);
        for (auto& [type, v] : orbits) {
            roots++;
            bool ok = false;
            for (int i = 0; i < 4 && !ok; i++) ok = search.find(v, t.n - 1, 150);
            if (!ok) std::cout << v << " " << search.find(v, t.n, 300) << " | " << t.line << "\n";
        }
    }
    std::cout << "roots " << roots << "\n";
}

struct Graph {
    int n = 0, m = 0;
    bool adj[10][10], distinct;
    vector<int> order;
    int label[10];

    bool read() {
        string s;
        if (!std::getline(std::cin, s)) return false;
        n = s[0] - 63, m = 0;
        for (int j = 1, k = 0; j < n; j++)
            for (int i = 0; i < j; i++, k++)
                m += adj[i][j] = adj[j][i] = (s[1 + k / 6] - 63) >> (5 - k % 6) & 1;
        order.clear();
        while ((int)order.size() < n) {  // next, a vertex with the most placed neighbors
            int best = -1, score = -1;
            for (int v = 0; v < n; v++) {
                if (std::count(order.begin(), order.end(), v)) continue;
                int x = 0;
                for (int u = 0; u < n; u++) if (u != v) x += adj[u][v];
                for (int u : order) x += 100 * adj[u][v];
                if (x > score) best = v, score = x;
            }
            order.push_back(best);
        }
        return true;
    }

    bool place(int i, Mask lengths, Mask used) {
        if (i == n) return true;
        int v = order[i];
        for (int l = 0; l <= m; l++) {
            if (distinct && (used >> l & 1)) continue;
            Mask now = lengths;
            bool ok = true;
            for (int j = 0; j < i && ok; j++) {
                if (!adj[v][order[j]]) continue;
                int d = std::abs(l - label[order[j]]);
                ok = d && !(now >> d & 1);
                now |= bit(d);
            }
            label[v] = l;
            if (ok && place(i + 1, now, used | bit(l))) return true;
        }
        return false;
    }

    bool solve(bool d) { distinct = d; return place(0, 0, 0); }
};

void relaxed() {
    long total = 0, graceful = 0;
    for (Graph g; g.read();) {
        total++;
        if (g.solve(true)) { graceful++; continue; }
        if (!g.solve(false)) continue;
        std::cout << "counterexample";
        for (int i = 0; i < g.n; i++)
            for (int j = i + 1; j < g.n; j++) if (g.adj[i][j]) std::cout << " " << i << "-" << j;
        std::cout << "\n";
    }
    std::cout << "count " << total << " " << graceful << "\n";
}

// The center gets c. Each y in [0, q] is unused, or the label of a middle vertex matched to a leaf.
struct Comet {
    int k, p, q, c;
    bool place(int y, int placed, Mask leaves, Mask sums, Mask spokes) {
        if (placed + q + 1 - y < k) return false;
        if (y > q) return placed == k;
        if (!(sums >> (c + y) & 1)) {
            Mask next = spokes | bit(c + y);
            for (int l = 0; l <= p; l++) {
                if (l == c || (leaves >> l & 1) || ((sums | next) >> (l + y) & 1)) continue;
                if (place(y + 1, placed + 1, leaves | bit(l), sums | bit(l + y), next)) return true;
            }
        }
        return place(y + 1, placed, leaves, sums, spokes);
    }
};

bool comet(int k, int N) {
    for (int p = k; p <= N - k; p++)
        for (int c = 0; c <= p / 2; c++)
            if (Comet{k, p, N - 1 - p, c}.place(0, 0, 0, 0, 0)) return true;
    return false;
}

int main(int argc, char** argv) {
    string mode = argc > 1 ? argv[1] : "";
    if (mode == "bipartite") bipartite();
    else if (mode == "gracious") gracious();
    else if (mode == "rooted") rooted();
    else if (mode == "relaxed") relaxed();
    else if (mode == "comet" && argc == 4)
        std::cout << comet(std::atoi(argv[2]), std::atoi(argv[3])) << "\n";
    else return std::cerr << "see the top of search.cpp\n", 1;
}
