// Check the small cases of the reflection parity theorem and the first
// counterexample with pins. Compile with a C++20 compiler and assertions on.

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

using namespace std;
namespace {
using Edge = pair<int, int>;
using Choice = array<Edge, 2>;
using Part = array<int, 18>;
struct Counts {
    long long systems = 0, trees = 0, components = 0, unbalanced = 0;
    void show() const {
        cout << systems << " systems, " << trees << " trees, " << components
             << " components, " << unbalanced << " unbalanced\n";
    }
};

int get(const Part& part, int x) {
    while (part[x] != x) x = part[x];
    return x;
}

// A choice is a bit even if its two edges become identical after
// contracting pins. Test the forest condition on the original vertices.
class Test {
    Part part;
    vector<Choice> bits;
    vector<int> trees, component;
    array<bool, 1 << 13> seen{};
    int n;
    void visit(int i, int mask) {
        if (i == int(bits.size())) {
            seen[mask] = true;
            trees.push_back(mask);
            return;
        }
        for (int b = 0; b < 2; b++) {
            auto [x, y] = bits[i][b];
            int a = get(part, x), c = get(part, y);
            if (a == c) continue;
            part[a] = c;
            visit(i + 1, mask | (b << i));
            part[a] = a;
        }
    }

public:
    void start(int vertices) {
        n = vertices;
        assert(n <= int(part.size()));
        iota(part.begin(), part.end(), 0);
        bits.clear();
    }
    bool pin(Edge e) {
        int a = get(part, e.first), b = get(part, e.second);
        if (a == b) return false;
        part[a] = b;
        --n;
        return true;
    }
    void add(Edge a, Edge b) { bits.push_back({a, b}); }
    void check(Counts& num, bool print = false) {
        num.systems++;
        assert(n == int(bits.size()) + 1 && n <= 14);
        trees.clear();
        visit(0, 0);
        num.trees += trees.size();
        for (int t : trees)
            if (seen[t]) {
                ++num.components;
                component.clear();
                int delta = 0;
                component.push_back(t);
                seen[t] = false;
                for (size_t j = 0; j < component.size(); ++j) {
                    int x = component[j];
                    delta += 1 - 2 * (popcount(unsigned(x)) & 1);
                    for (int i = 0; i < n - 1; i++) {
                        int y = x ^ (1 << i);
                        if (seen[y]) {
                            seen[y] = false;
                            component.push_back(y);
                        }
                    }
                }
                num.unbalanced += (delta != 0);
                if (print && component.size() > 2)
                    cout << "  mask " << t << " size " << component.size()
                         << " even minus odd " << delta << '\n';
            }
    }
};

Test test;

// A minimal collection of 2q+1 free bits on q moving pairs, allowing
// arbitrary identifications caused by previously contracted edges.
class Small {
    Counts count;
    int q, f, k;
    vector<Edge> links;
    vector<int> singles;
    int v[8], a[10], degree[4], flags[3];

    void anchors(int j) {
        int r = 2 * q + 2 - f;
        if (j < int(singles.size())) {
            int first = j && singles[j] == singles[j - 1] ? a[j - 1] : 0;
            for (int x = first; x < 2 * q + 2; x++) {
                if (x >= r) flags[x - r]++;
                int need = 0;
                for (int i = 0; i < f; i++) need += max(0, 2 - flags[i]);
                if (need < int(singles.size()) - j) {
                    a[j] = x;
                    anchors(j + 1);
                }
                if (x >= r) flags[x - r]--;
            }
            return;
        }
        if (f == 2 &&
            all_of(a, a + singles.size(), [r](int x) { return x >= r; }))
            return;
        test.start(2 * q + 2);
        for (auto [i, h] : links) {
            test.add({v[2 * i], v[h]}, {v[2 * i + 1], v[h ^ 1]});
        }
        for (int i = 0; i < j; i++) {
            int x = 2 * singles[i];
            test.add({v[x], a[i]}, {v[x + 1], a[i]});
        }
        test.check(count);
    }

    // By exchanging names within pairs, make the signs positive on
    // one spanning tree of the direct links. A fixed occurrence still
    // ranges over every vertex, including images of moving labels.
    void signs(int i, Part part) {
        if (i < k) {
            auto [x, y] = links[i];
            y /= 2;
            int a = get(part, x), b = get(part, y);
            part[a] = b;
            signs(i + 1, part);
            if (a == b) {
                links[i].second++;
                signs(i + 1, part);
                links[i].second--;
            }
            return;
        }
        for (int j = 1; j < q; j++)
            if (get(part, j) != get(part, 0)) return;
        iota(v, v + 2 * q, 0);
        if (f == 2)
            anchors(0);
        else {
            assert(f == 3);
            // Exactly one identification, possibly within a pair.
            for (int a = 1; a < 2 * q; a++)
                for (int b = 0; b < a; b++) {
                    iota(v, v + 2 * q, 0);
                    v[2 * q - 1] = a;
                    v[a] = b;
                    anchors(0);
                }
        }
    }
    void singlesAt(int i, int left) {
        if (i == q) {
            if (!left) {
                Part part;
                iota(part.begin(), part.end(), 0);
                signs(0, part);
            }
            return;
        }
        for (int t = max(0, 3 - degree[i]); t <= min(2, left); t++) {
            singles.insert(singles.end(), t, i);
            singlesAt(i + 1, left - t);
            singles.resize(singles.size() - t);
        }
    }
    void direct(int first) {
        if (int(links.size()) == k) {
            singlesAt(0, 2 * q + 1 - k);
            return;
        }
        for (int j = first; j < q * q; j++) {
            int x = j / q, y = j % q;
            if (x >= y) continue;
            degree[x]++;
            degree[y]++;
            links.emplace_back(x, 2 * y);
            direct(j);
            links.pop_back();
            degree[x]--;
            degree[y]--;
        }
    }

public:
    void run(int pairs) {
        q = pairs;
        count = {};
        fill(degree, degree + 4, 0);
        fill(flags, flags + 3, 0);
        for (f = 2; f <= (q + 2) / 2; f++) {
            int cap = 2 * q + 1 - 2 * f - (f == 2);
            for (k = q - 1; k <= cap; k++) direct(0);
        }
        cout << "q=" << q << "  ";
        count.show();
        assert(!count.unbalanced);
    }
};

// For N<=15 the only remaining case has five moving pairs,
// three fixed vertices and a single noncentral pin. It must meet a
// moving pair, since identifying two fixed vertices preserves reflection.
class Interval {
    Counts count;
    int n, m, center;
    int pos[17], degree[9], single[9];
    int index(int x) const { return min(x, n - x); }
    bool fixed(int i) const { return 2 * i == n || (center >> i & 1); }
    void update(int d, int t) {
        int i = index(pos[d]), j = index(pos[d] + d);
        degree[i] += t;
        degree[j] += t;
        if (fixed(i)) single[j] += t;
        if (fixed(j)) single[i] += t;
    }
    bool candidate(int omit) const {
        int extra = 0;
        for (int i = 0; i <= m; i++) {
            if (fixed(i)) {
                if (i == index(pos[omit]) || i == index(pos[omit] + omit)) {
                    if (!degree[i]) return false;
                } else if (degree[i] < 2)
                    return false;
                extra += degree[i];
            } else if (degree[i] < 3 || single[i] > 2)
                return false;
        }
        return extra >= 5 && extra <= 7;
    }
    void inspect() {
        for (int i = 0; i <= m; i++)
            if (degree[i] < (fixed(i) ? 1 : 3)) return;
        for (int e = 1; e < n; e++)
            if (2 * pos[e] + e != n) {
                update(e, -1);
                if (candidate(e)) {
                    test.start(n + 1);
                    for (int d = 1; d <= n; d++) {
                        int x = pos[d], y = x + d;
                        if (d == e || x + y == n) {
                            bool ok = test.pin({x, y});
                            assert(ok);
                        } else
                            test.add({x, y}, {n - y, n - x});
                    }
                    test.check(count);
                }
                update(e, 1);
            }
    }

    void choose(int d) {
        if (!d) {
            inspect();
            return;
        }
        int w = n - d;
        if (w % 2 == 0 && (center >> (w / 2) & 1)) {
            pos[d] = w / 2;
            choose(d - 1);
        } else
            for (int x = 0; 2 * x < w; x++) {
                if (fixed(index(x)) && fixed(index(x + d))) continue;
                pos[d] = x;
                update(d, 1);
                choose(d - 1);
                update(d, -1);
            }
    }

public:
    void run(int order) {
        n = order;
        m = n / 2;
        count = {};
        fill(degree, degree + 9, 0);
        fill(single, single + 9, 0);
        for (center = 1; center < (1 << ((n + 1) / 2)); center += 2) {
            if ((n + 1) / 2 - popcount(unsigned(center)) == 5) choose(n);
        }
        cout << "N=" << n << "  ";
        count.show();
        assert(!count.unbalanced);
    }
};

void example() {
    int pos[] = {0, 6, 7, 8, 4, 5, 6, 7, 5, 3, 1, 2, 0, 2, 1, 0, 0};
    for (bool pinned : {true, false}) {
        test.start(17);
        for (int d = 1; d <= 16; d++) {
            int x = pos[d], y = x + d;
            if (x + y == 16 || (pinned && (d == 3 || d == 15))) {
                bool ok = test.pin({x, y});
                assert(ok);
            } else
                test.add({x, y}, {16 - y, 16 - x});
        }
        Counts count;
        cout << "N=16  " << (pinned ? "two pins" : "unrestricted") << '\n';
        test.check(count, true);
        count.show();
        assert(count.unbalanced == (pinned ? 2 : 0));
    }
}
} // namespace

int main() {
    Small small;
    small.run(3);
    small.run(4);
    Interval interval;
    interval.run(14);
    interval.run(15);
    example();
}
