// Test the terminal reflection classes in workbook/graceful-sliding/reflections.md.
// clang++ -std=c++20 -O3 check_reflections.cpp -o /tmp/reflections
// /tmp/reflections 3 18 --families
// /tmp/reflections 3 18 --spokes
// /tmp/reflections 3 18 --lex-spokes
// /tmp/reflections 3 18 --lex-fixed
// /tmp/reflections 8 18 --ends
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <string_view>
#include <unordered_set>
#include <type_traits>
#include <utility>
#include <vector>

namespace {
constexpr int limit = 26;
using Mask = uint32_t;
using Positions = std::array<int, limit + 1>;
// paths[i] ^ paths[j] is the set of lengths on the tree path i to j
// whenever the two labels belong to the same tree.
using Paths = std::array<Mask, limit + 1>;
using Orbit = std::vector<std::pair<Mask, Paths>>;

int n;
Positions pos;
int order[limit + 1][limit + 1];
struct Counts {
    long long candidates, classes, cubes, positive, steps[6];
    long long stationary, delayed, larger, noLeaf;
} totals;

Mask bit(int i) {
    return Mask(1) << i;
}
int depth(int d, int p) {
    return std::min(p, n - d - p);
}
void show() {
    for (int i = 1; i <= n; i++) std::printf(" %d", pos[i]);
    std::puts("");
}

// Labels separated by the old edge d are still separated by d.
// All other cuts change by binary elimination.
Paths pivot(Paths x, int d, Mask path) {
    assert(path & bit(d));
    for (int i = 0; i <= n; i++)
        if (x[i] & bit(d)) x[i] ^= path ^ bit(d);
    return x;
}

bool canImprove(const Paths& x) {
    for (int d = 1; d < n; d++)
        for (int i = depth(d, pos[d]) + 1; i < n - d - depth(d, pos[d]); i++)
            if ((x[i] ^ x[i + d]) & bit(d)) return true;
    return false;
}

// Can we increase total depth within this many ordinary slides?
// A shortest path from the class begins by losing depth. Test every
// member of the class, so there is no need for initial reflections.
bool escape(const Paths& x, const Positions& v, int left, int gain = 0,
            bool first = true) {
    for (int d = 1; d < n; d++) {
        int old = depth(d, v[d]);
        for (int p = 0; p <= n - d; p++) {
            if (v[d] == p) continue;
            int value = gain + depth(d, p) - old;
            if (first && value >= 0) continue;
            if (left == 1 && value <= 0) continue;
            Mask path = x[p] ^ x[p + d];
            if (!(path & bit(d))) continue;
            if (value > 0) return true;
            Positions w = v;
            w[d] = p;
            if (escape(pivot(x, d, path), w, left - 1, value, false))
                return true;
        }
    }
    return false;
}

int cost(const Orbit& orbit) {
    bool centered = true;
    for (int d = 1; d < n; d++)
        if (depth(d, pos[d]) != (n - d) / 2) centered = false;
    if (centered) return 0;
    for (int k = 2; k <= 4; k++) {
        for (const auto& [q, x] : orbit) {
            auto v = pos;
            for (int d = 1; d < n; d++)
                if (q & bit(d)) v[d] = n - d - pos[d];
            if (escape(x, v, k)) return k;
        }
    }
    return 5; // no improvement within four steps
}

bool families;

// After two blocked reflections d,e, the new coordinate of e is
// the old coordinate of d, and conversely. Eliminate them together.
bool immediate(const Orbit& orbit) {
    for (const auto& [q, x] : orbit) {
        Paths columns{};
        for (int d = 1; d < n; d++) {
            int v = (q & bit(d)) ? pos[d] : n - d - pos[d];
            Mask u = x[v] ^ x[v + d];
            if (u & bit(d)) continue;
            columns[d] = u;
            for (Mask a = u & (bit(d) - 1); a; a &= a - 1) {
                int e = std::countr_zero(a);
                if (!(columns[e] & bit(d))) continue;
                Paths y = x;
                for (int i = 0; i <= n; i++) {
                    if (x[i] & bit(d)) y[i] ^= columns[e] ^ bit(e);
                    if (x[i] & bit(e)) y[i] ^= u ^ bit(d);
                }
                if (canImprove(y)) return true;
            }
        }
    }
    return false;
}

// Rebuild every tree directly from its depths. This check uses
// neither the one-pin theorem nor connectivity under pair moves.
struct Family {
    std::unordered_set<Mask> directions;
    Mask spokes = 0;
    long long trees = 0;
    Paths leaves{};
    Mask blocked = 0;

    void record(const Paths& paths, Mask right) {
        Paths incident{};
        for (int d = 1; d <= n; d++) {
            int i = depth(d, pos[d]);
            if (right & bit(d)) i = n - d - i;
            incident[i] |= bit(d);
            incident[i + d] |= bit(d);
            int q = n - d - i;
            if (!((paths[q] ^ paths[q + d]) & bit(d))) blocked |= bit(d);
        }
        for (int i = 0; i <= n; i++)
            if (std::has_single_bit(incident[i])) leaves[i] |= incident[i];
    }

    // In one tree basis an index depends on the tree path for its
    // reflected option. Minimal closed sets in the remaining graph
    // give the successive groups. Central edges go first.
    void checkGroups(const Paths& paths) const {
        Paths reach{};
        Mask remaining = 0, fixed = 0;
        for (int d = 1; d <= n; d++) {
            int i = pos[d], j = n - d - i;
            if (i == j) {
                fixed |= bit(i) | bit(i + d);
                assert(leaves[i] & leaves[i + d] & bit(d));
            } else {
                reach[d] = (paths[j] ^ paths[j + d]) | bit(d);
                remaining |= bit(d);
            }
        }
        assert(n == 2 || std::popcount(fixed) > 2);
        assert(!(blocked & bit(n - 1)));
        for (int d = 1; d <= n; d++)
            for (int i = 1; i <= n; i++)
                if (reach[i] & bit(d)) reach[i] |= reach[d];

        while (remaining) {
            Mask group = remaining;
            for (Mask u = remaining; u; u &= u - 1) {
                Mask m = remaining & reach[std::countr_zero(u)];
                if (std::popcount(m) < std::popcount(group)) group = m;
            }
            if (group & bit(n - 1)) assert(group == bit(n - 1));
            Mask chosen = 0, reflected = 0;
            for (Mask u = group; u; u &= u - 1) {
                int d = std::countr_zero(u), r = n - d - depth(d, pos[d]);
                for (int x : {r, r + d}) {
                    if (2 * x == n || (fixed & bit(x))) continue;
                    chosen |= bit(x);
                    reflected |= bit(n - x);
                    assert(leaves[x] & leaves[n - x] & bit(d));
                }
            }
            assert(!(chosen & reflected));
            fixed |= chosen | reflected;
            remaining ^= group;
        }
        for (int i = 0; i <= n; i++)
            if (2 * i != n) assert(leaves[i]);
    }

    bool enumerate(int d, const Paths& parts, const Paths& paths, Mask right) {
        if (!d) {
            if (canImprove(paths)) return false;
            trees++;
            record(paths, right);
            directions.insert(right & spokes);
            return true;
        }
        int p = depth(d, pos[d]), r = n - d - p;
        for (int i : {p, r}) {
            int j = i + d;
            if (parts[i] != parts[j]) {
                Paths a = parts, b = paths;
                auto change = paths[i] ^ paths[j] ^ bit(d);
                for (int k = 0; k <= n; k++)
                    if (a[k] == parts[j]) {
                        a[k] = parts[i];
                        b[k] ^= change;
                    }
                if (!enumerate(d - 1, a, b, right | (i > p ? bit(d) : 0)))
                    return false;
            }
            if (p == r) break;
        }
        return true;
    }
    bool stationary(const Paths& basis) {
        Paths parts{};
        for (int i = 0; i <= n; i++) parts[i] = i;
        for (int d = 1; d < n; d++)
            if (depth(d, pos[d]) == 0) spokes |= bit(d);
        if (!enumerate(n, parts, {}, 0)) return false;
        assert(directions.size() == bit(std::popcount(spokes)));
        assert(trees >= bit(n / 2));
        checkGroups(basis);
        return true;
    }
};

std::set<Positions> stable;
void familyCheck(const Orbit& orbit, Mask right) {
    if (immediate(orbit)) return;
    Positions v{};
    for (int d = 1; d < n; d++) v[d] = depth(d, pos[d]);
    Family family;
    if (!stable.contains(v)) {
        if (!family.stationary(orbit.front().second)) {
            if (!totals.delayed) {
                std::printf("N=%d first delayed:", n);
                show();
            }
            totals.delayed++;
            return;
        }
        stable.insert(v);
        if (family.trees != bit(n / 2)) {
            if (!totals.larger) {
                std::printf("N=%d first larger family:", n);
                show();
            }
            totals.larger++;
        }
    }
    totals.stationary++;
    Mask spokes = 0;
    for (int d = 1; d < n; d++)
        if (!v[d]) spokes |= bit(d);
    for (const auto& [q, x] : orbit) {
        Mask r = (q ^ right) & spokes;
        if (r == 0 || r == spokes) return;
    }
    if (!totals.noLeaf) {
        std::printf("N=%d first class without extreme leaf:", n);
        show();
    }
    totals.noLeaf++;
}

bool reduceSpokes, fixSides, lexSpokes, ends;
int split, shortOrder[limit + 1];

// With D edges still to place (D+1 trees), choose the next length.
// Reverse the last eleven decisions in larger lexicographic searches.
// This brings the restrictive short lengths forward.
constexpr int turn = 11;
bool reverseShort() {
    return lexSpokes && n >= 16;
}
int nextLength(int D) {
    if (ends) return D <= split ? shortOrder[D] : D;
    return reverseShort() && D <= turn ? turn + 1 - D : D;
}

// If no spoke can move inside, a slide at d can enable a spoke h
// exactly when its new path contains h and d is on a path for an
// interior position of h. Compute the second condition once.
bool twoSlides(const Paths& x, const Positions& q, Mask spokes) {
    Paths row{};
    for (Mask z = spokes; z; z &= z - 1) {
        int h = std::countr_zero(z);
        Mask u = 0;
        for (int p = 1; p < n - h; p++) u |= x[p] ^ x[p + h];
        if (u & bit(h)) return true;
        for (; u; u &= u - 1) row[std::countr_zero(u)] |= bit(h);
    }
    for (int d = 1; d < n; d++) {
        if (!row[d]) continue;
        if (spokes & bit(d)) {
            if (fixSides) continue;
            int p = n - d - q[d];
            Mask u = x[p] ^ x[p + d];
            if ((u & bit(d)) && (u & row[d])) return true;
        } else {
            for (int p = 1; p < n - d; p++) {
                Mask u = x[p] ^ x[p + d];
                if ((u & bit(d)) && (u & row[d])) return true;
            }
        }
    }
    return false;
}

int sumDepths(const Positions& v) {
    int val = 0;
    for (int d = 1; d < n; d++) val += depth(d, v[d]);
    return val;
}

// Among all trees connected without changing the set of spoke
// lengths, prefer greater total depth, then the smaller right mask in
// binary order, then lexicographically earlier positions.
// In --lex-spokes compare one length at a time in search order.
// This lets the search impose constraints from earlier lengths
// even after a slide of a later one.
void checkSpokes(const Paths& paths, Mask right) {
    Mask spokes = 0;
    for (int d = 1; d < n; d++)
        if (!depth(d, pos[d])) spokes |= bit(d);
    if (spokes == bit(n - 1)) return;
    totals.candidates++;
    int best = sumDepths(pos);
    std::vector<std::pair<Positions, Paths>> queue{{pos, paths}};
    std::set<Positions> seen{pos};
    for (size_t j = 0; j < queue.size(); j++) {
        auto [q, x] = queue[j];
        if (twoSlides(x, q, spokes)) return;
        // Try the most central positions first.
        for (int d = 1; d < n; d++) {
            bool spoke = spokes & bit(d);
            if (spoke && fixSides) continue;
            int last = n - d;
            for (int h = spoke ? last - 1 : 0; h <= (spoke ? last : last - 2);
                 h++) {
                int p = order[d][h];
                if (p == q[d]) continue;
                Mask path = x[p] ^ x[p + d];
                if (!(path & bit(d))) continue;
                Positions v = q;
                v[d] = p;
                if (lexSpokes) {
                    for (int rank = n - 1; rank >= 1; rank--) {
                        int k = nextLength(rank);
                        if (pos[k] == v[k]) continue;
                        int before = depth(k, pos[k]), after = depth(k, v[k]);
                        if (after > before ||
                            (after == before && v[k] < pos[k]))
                            return;
                        break;
                    }
                } else {
                    int score = sumDepths(v);
                    if (score > best) return;
                    if (score == best) {
                        Mask r = 0;
                        for (int i = 1; i < n; i++)
                            if (2 * v[i] > n - i) r |= bit(i);
                        if (r < right || (r == right && v < pos)) return;
                    }
                }
                if (seen.insert(v).second)
                    queue.emplace_back(v, pivot(x, d, path));
            }
        }
    }
    totals.classes++;
    if (totals.classes == 1) {
        std::printf("N=%d first obstruction (%zu trees):", n, queue.size());
        show();
    }
}

void check(const Paths& paths, Mask right) {
    if (reduceSpokes) return checkSpokes(paths, right);
    totals.candidates++;
    int s = 1 - n % 2;
    for (int d = 1; d < n; d++) s += (2 * pos[d] == n - d);
    assert(std::popcount(right) + s == n / 2);
    Orbit orbit{{0, paths}};
    std::unordered_set<Mask> seen{0};
    bool positive = false;
    Mask variable = 0;
    for (size_t j = 0; j < orbit.size(); j++) {
        // Copy since orbit may grow in the loop below.
        auto [q, x] = orbit[j];
        // Only test the tree with the least mask of right edges.
        if ((q ^ right) < right || canImprove(x)) return;
        int weight[2] = {};
        for (int d = 1; d < n; d++) {
            int p = (q & bit(d)) ? n - d - pos[d] : pos[d];
            int r = n - d - p;
            if (p == r) continue;
            Mask path = x[r] ^ x[r + d];
            if (!(path & bit(d))) continue;
            variable |= bit(d);
            bool reverses = (x[p] ^ x[r]) & bit(d);
            if (!reverses) positive = true;
            weight[p > r] += reverses ? 1 : -1;
            if (seen.insert(q ^ bit(d)).second)
                orbit.emplace_back(q ^ bit(d), pivot(x, d, path));
        }
        int up = n / 2 - std::popcount(right ^ q);
        assert(weight[0] == up && weight[1] == s - up);
    }
    totals.classes++;
    assert(orbit.size() % bit(s) == 0);
    size_t factor = orbit.size() / bit(s);
    assert(!positive || factor >= 3);
    assert((factor == 1) == (std::popcount(variable) == s));
    totals.cubes += factor == 1;
    totals.positive += positive;
    if (families) familyCheck(orbit, right);
    int steps = cost(orbit);
    if (steps >= 4 && totals.steps[steps] == 0) {
        std::printf("N=%d first %s:", n, steps == 4 ? "four" : "over four");
        show();
    }
    totals.steps[steps]++;
    if (factor > 1 && totals.classes - totals.cubes == 1) {
        std::printf("N=%d factor=%zu:", n, factor);
        show();
    }
}

// Generate trees with no depth increase and no reflection to the
// left (except for fixed spokes). Select positions by decreasing
// depth, preferring the left position in a tie.
// A partial forest has D+1 trees. Give each tree i an unknown
// translation u_i of its path masks. For a length j already fixed,
// every earlier position must have bit j clear on its final path.
// Store the resulting constraints on u_i xor u_k, closed under
// transitivity for each bit separately.
struct Eq {
    Mask known;
    Mask value; // zero outside known
};
struct Node {
    Mask members[limit + 1];
    int tree[limit + 1];
    // Pad the rows to a power of two for faster lookups.
    Eq diff[limit + 1][32];
};
Node nodes[limit + 1];

// The last seven decisions have at most 128 possible cuts. Bit b encodes
// the cut given by the binary digits of b at trees 1,...,D. Tree 0 is
// on side zero. For trees i,j, sepArr[i][j] lists separating cuts.
using Cuts = __uint128_t;
constexpr Cuts both = 1 + (Cuts(1) << 64);
constexpr Cuts sides[] = {0,
                          0xaaaaaaaaaaaaaaaaULL * both,
                          0xccccccccccccccccULL * both,
                          0xf0f0f0f0f0f0f0f0ULL * both,
                          0xff00ff00ff00ff00ULL * both,
                          0xffff0000ffff0000ULL * both,
                          0xffffffff00000000ULL * both,
                          Cuts(0xffffffffffffffffULL) << 64};

template <int D> using CutSet = std::conditional_t<D == 7, Cuts, std::uint64_t>;

// Join trees i and j with u_i xor u_j = delta. Keep i and
// fill the gap at j with the last tree, if necessary.
// For D=1,...,7 the cuts at the new length d are explicit.
template <int D = 0>
void combine(const Node& cur, Node& next, int size, int i, int j, Mask delta,
             int d = 0, CutSet<D> cuts = 0) {
    int count = D ? D : size;
    // The links to the new tree determine all new constraints.
    // For each bit, the old two classes merge by adding their
    // neighbors to one list. The values agree on the overlap.
    Eq vec[limit + 1];
    for (int a = 0; a < count; a++) {
        int x = a == j ? count : a;
        auto l = cur.diff[i][x], r = cur.diff[j][x];
        vec[a] = {l.known | r.known, l.value | (r.value ^ (delta & r.known))};
    }
    vec[i] = {~Mask(0), 0};
    for (int a = 1; a < count; a++) {
        int x = a == j ? count : a;
        for (int b = 0; b < a; b++) {
            int y = b == j ? count : b;
            Eq eq = cur.diff[x][y];
            Mask k = vec[a].known & vec[b].known;
            eq.known |= k;
            eq.value |= k & (vec[a].value ^ vec[b].value);
            if constexpr (D) {
                // Cuts surviving this choice impose bit d too.
                CutSet<D> z = cuts & (sides[x] ^ sides[y]);
                eq.known |= (!z || z == cuts) ? bit(d) : 0;
                eq.value |= z == cuts ? bit(d) : 0;
            }
            next.diff[a][b] = next.diff[b][a] = eq;
        }
    }
    std::copy_n(cur.tree, n + 1, next.tree);
    std::copy_n(cur.members, count, next.members);
    next.members[i] |= cur.members[j];
    for (Mask z = cur.members[j]; z; z &= z - 1)
        next.tree[std::countr_zero(z)] = i;
    if (j < count) {
        next.members[j] = cur.members[count];
        for (Mask z = cur.members[count]; z; z &= z - 1)
            next.tree[std::countr_zero(z)] = j;
    }
}

template <int D, bool Ends = false> void small(const Paths& paths, Mask right) {
    // Precompute all cuts separating a pair.
    static constexpr auto sepArr = []() {
        std::array<std::array<CutSet<D>, 8>, 8> a{};
        for (int i = 0; i <= D; i++)
            for (int j = 0; j <= D; ++j) a[i][j] = sides[i] ^ sides[j];
        return a;
    }();
    const auto& cur = nodes[D];
    int d = Ends ? shortOrder[D] : turn + 1 - D;
    using Bits = CutSet<D>;
    Bits excluded = 0;
    for (int x = 1; x < n - d; x++) {
        int y = x + d, i = cur.tree[x], j = cur.tree[y];
        auto eq = cur.diff[i][j];
        Bits m = -Bits(((paths[x] ^ paths[y]) & eq.known) != eq.value);
        excluded |= m & Bits(sepArr[i][j]);
    }
    Bits avail = (~Cuts(0) >> (128 - (1 << D))) & ~(excluded | 1);
    for (int h = 0; avail && h <= n - d - (Ends ? 2 : 0); h++) {
        int x = order[d][h], y = x + d;
        int i = cur.tree[x], j = cur.tree[y];
        Bits sep = sepArr[i][j];
        Bits cuts = avail & sep;
        if (!cuts) continue;
        if (!fixSides || x) avail &= ~sep;
        Mask delta = paths[x] ^ paths[y] ^ bit(d);
        auto eq = cur.diff[i][j];
        if ((delta & eq.known) != eq.value) continue;
        pos[d] = x;
        if (i > j) std::swap(i, j);
        auto& next = nodes[D - 1];
        if constexpr (D > 1) {
            combine<D>(cur, next, D, i, j, delta, d, cuts);
        }
        Paths v = paths;
        for (Mask z = cur.members[j]; z; z &= z - 1)
            v[std::countr_zero(z)] ^= delta;
        Mask R = right | (2 * x > n - d ? bit(d) : 0);
        if constexpr (D > 1)
            small<D - 1, Ends>(v, R);
        else
            check(v, R);
    }
}

// Impose a single cut equality. The old classes of i and j were
// disjoint for this bit. Fill in both directions between them.
bool requireSame(Node& node, int D, const Paths& paths, int x, int y, int d) {
    int i = node.tree[x], j = node.tree[y];
    Mask b = bit(d), value = (paths[x] ^ paths[y]) & b;
    if (i == j) return !value;
    auto eq = node.diff[i][j];
    if (eq.known & b) return (eq.value & b) == value;

    Mask left = bit(i), right = bit(j);
    for (int a = 0; a <= D; a++) {
        if (node.diff[i][a].known & b) left |= bit(a);
        if (node.diff[j][a].known & b) right |= bit(a);
    }
    for (Mask u = left; u; u &= u - 1) {
        int a = std::countr_zero(u);
        for (Mask v = right; v; v &= v - 1) {
            int c = std::countr_zero(v);
            Mask val = (node.diff[i][a].value ^ node.diff[j][c].value) & b;
            auto& r = node.diff[a][c];
            r.known |= b;
            r.value |= val ^ value;
            node.diff[c][a] = r;
        }
    }
    return true;
}

void search(int D, const Paths& paths, Mask right);

// Below the long prefix, decide the remaining spoke lengths in
// decreasing order, then the interior lengths in increasing order.
// The list of lengths in the comparison is fixed throughout a class.
// The two masks left and right exclude the longest edge n.
void addSpokes(int D, Mask unplaced, int top, const Paths& paths, Mask left,
               Mask right) {
    auto& cur = nodes[D];
    // The unit edge cannot be a spoke in a class with no decrease.
    for (Mask u = unplaced & (bit(top + 1) - 1) & ~bit(1); u; u &= u - 1) {
        int d = std::countr_zero(u);
        for (int x : {0, n - d}) {
            int y = x ? n - d : d;
            int j = cur.tree[y];
            if (j == 0) continue;
            Mask delta = paths[x] ^ paths[x + d] ^ bit(d);
            auto eq = cur.diff[0][j];
            if ((delta & eq.known) != eq.value) continue;
            auto& next = nodes[D - 1];
            combine(cur, next, D, 0, j, delta);
            Paths v = paths;
            for (Mask z = cur.members[j]; z; z &= z - 1)
                v[std::countr_zero(z)] ^= delta;
            // A right spoke cannot switch left without improving the
            // representative. No spoke can move inside.
            if (x && !requireSame(next, D - 1, v, 0, d, d)) continue;
            bool valid = true;
            for (int a = 1; a < n - d && valid; a++)
                valid = requireSame(next, D - 1, v, a, a + d, d);
            if (!valid) continue;
            pos[d] = x;
            shortOrder[D] = d;
            addSpokes(D - 1, unplaced ^ bit(d), d - 1, v,
                      left | (x ? 0 : bit(d)), right | (x ? bit(d) : 0));
        }
    }

    // No leaf at either extreme, even after arbitrary spoke switches.
    // With two spokes a switch or an immediate decrease suffices.
    if (!right || std::popcount(left | right) < 3) return;
    Mask forcedLeft = left;
    for (Mask u = left; u; u &= u - 1) {
        int d = std::countr_zero(u);
        if (!cur.tree[n - d] && (paths[n - d] & bit(d))) forcedLeft ^= bit(d);
    }
    if (!forcedLeft) return;
    // If a length n-2 interior edge joins 1 to n-1, length n-1
    // is switchable throughout. When there is just one other left
    // spoke it must stay blocked in all trees with this prefix.
    Mask required = pos[n - 2] == 1 ? left & ~bit(n - 1) : left;
    if (std::has_single_bit(required)) {
        int d = std::countr_zero(required);
        if (!requireSame(cur, D, paths, n - d, 0, d)) return;
    }
    int rank = D;
    for (Mask u = unplaced; u; u &= u - 1)
        shortOrder[rank--] = std::countr_zero(u);
    search(D, paths, right);
}

void finishPrefix(int D, const Paths& paths) {
    Mask left = bit(n - 1), right = 0;
    for (int d = D + 1; d < n - 1; d++) {
        if (!pos[d]) left |= bit(d);
        if (pos[d] == n - d) right |= bit(d);
    }
    addSpokes(D, bit(D + 1) - 2, D, paths, left, right);
}

// When the central edge at n-2 is present, reverse all labels and
// restore the second-longest edge by a slide. In the second test
// length n-3 can then be restored by sliding across the central pairs.
bool rightOfMirror(int d, int x) {
    if (d > n - 3 || x * 2 <= n - d) return false;
    return pos[n - 2] == 1 &&
           (d == n - 3 || (d == n - 5 && pos[n - 3] == 1 && pos[n - 4] == 2));
}

// Distribute the prefixes of eight edges (up to ten with --ends).
// This only changes the partition of the spoke test among processes.
int part = 0, parts = 1, prefix;

void search(int D, const Paths& paths, Mask right) {
    int level = ends ? std::max(split + 1, n - 10) : std::max(0, n - 8);
    if (parts > 1 && D == level && prefix++ % parts != part) return;
    if (!D) {
        check(paths, right);
        return;
    }
    if (ends && D == 7 && split >= 7) return small<7, true>(paths, right);
    if (!ends && reverseShort() && D == 6) return small<6>(paths, right);
    int d = nextLength(D);
    auto& cur = nodes[D];
    // Earlier choices of d are required to have bit d zero.
    // Their endpoints form equality groups among the current trees.
    Mask group[limit + 1];
    for (int i = 0; i <= D; i++) group[i] = bit(i);
    // In lexicographic order the earlier equations hold throughout
    // the class as long as those earlier edges are in place. Every
    // incompatible interior candidate must therefore miss the cut.
    if (lexSpokes) {
        for (int x = 1; x < n - d; x++) {
            int y = x + d, i = cur.tree[x], j = cur.tree[y];
            if (group[i] == group[j]) continue;
            Eq eq = cur.diff[i][j];
            if (((paths[x] ^ paths[y]) & eq.known) == eq.value) continue;
            Mask a = group[i] | group[j];
            if (a == bit(D + 1) - 1) return;
            for (Mask z = a; z; z &= z - 1) group[std::countr_zero(z)] = a;
        }
        for (int r = 1; r <= D; r++)
            for (Mask z = group[r] & (bit(r) - 1); z; z &= z - 1) {
                int s = std::countr_zero(z);
                cur.diff[r][s].known |= bit(d);
                cur.diff[s][r].known |= bit(d);
            }
    }
    int last = n - d - (ends && D <= split ? 2 : 0);
    for (int h = 0; h <= last; h++) {
        int x = order[d][h], y = x + d;
        // In lexicographic order the first length with any choice
        // is n-1. A class with no decrease has a reflected class
        // with the same property, so we can demand the left side.
        if ((fixSides || lexSpokes) && d == n - 1 && x == 1) continue;
        if (ends && D > split && rightOfMirror(d, x)) continue;
        int i = cur.tree[x], j = cur.tree[y];
        if (group[i] == group[j]) continue;
        if (i > j) std::swap(i, j);
        Mask delta = paths[x] ^ paths[y] ^ bit(d);
        Eq eq = cur.diff[i][j];
        if ((delta & eq.known) == eq.value) {
            pos[d] = x;
            auto& next = nodes[D - 1];
            combine(cur, next, D, i, j, delta);
            Paths v = paths;
            for (Mask z = cur.members[j]; z; z &= z - 1)
                v[std::countr_zero(z)] ^= delta;
            // If n-1 could switch, reflection after the switch would
            // put both n-1 and n-2 on the left.
            if (ends && d == n - 2 && x == 2 &&
                !requireSame(next, D - 1, v, 1, 0, n - 1))
                continue;
            if (ends && D == split + 1)
                finishPrefix(D - 1, v);
            else
                search(D - 1, v, right | (2 * x > n - d ? bit(d) : 0));
        }
        // This position will be preferred to every later one.
        if (fixSides && !x) continue;
        Mask a = group[i], b = group[j];
        if ((a | b) == bit(D + 1) - 1) break;
        for (Mask z = a; z; z &= z - 1) {
            int r = std::countr_zero(z);
            for (Mask t = b; t; t &= t - 1) {
                int s = std::countr_zero(t);
                cur.diff[r][s].known |= bit(d);
                cur.diff[s][r].known |= bit(d);
            }
        }
        for (Mask z = a | b; z; z &= z - 1) group[std::countr_zero(z)] = a | b;
    }
}
} // namespace

int main(int argc, char** argv) {
    if (argc == 7 && std::string_view(argv[4]) == "--part") {
        part = std::atoi(argv[5]);
        parts = std::atoi(argv[6]);
        argc = 4;
    }
    ends = argc == 4 && std::string_view(argv[3]) == "--ends";
    families = argc == 4 && std::string_view(argv[3]) == "--families";
    bool lexFixed = argc == 4 && std::string_view(argv[3]) == "--lex-fixed";
    fixSides =
        lexFixed || (argc == 4 && std::string_view(argv[3]) == "--fixed-sides");
    lexSpokes = ends || lexFixed ||
                (argc == 4 && std::string_view(argv[3]) == "--lex-spokes");
    reduceSpokes = fixSides || lexSpokes ||
                   (argc == 4 && std::string_view(argv[3]) == "--spokes");
    if ((ends && std::atoi(argv[1]) < 8) || part < 0 || part >= parts ||
        (parts > 1 && !reduceSpokes) ||
        (argc != 3 && !families && !reduceSpokes) || std::atoi(argv[1]) < 2 ||
        std::atoi(argv[2]) > limit || std::atoi(argv[1]) > std::atoi(argv[2])) {
        std::fprintf(stderr,
                     "usage: %s first_N last_N "
                     "[--families|--spokes|--ends|--lex-spokes|"
                     "--fixed-sides|--lex-fixed] (2..%d)\n"
                     "--ends needs N >= 8\n"
                     "spoke modes accept --part i k for 0 <= i < k\n",
                     argv[0], limit);
        return 2;
    }
    for (n = std::atoi(argv[1]); n <= std::atoi(argv[2]); n++) {
        prefix = 0;
        split = std::min(n - 6, 12);
        stable.clear();
        totals = {};
        nodes[n] = {};
        for (int i = 0; i <= n; i++) {
            nodes[n].members[i] = bit(i);
            nodes[n].tree[i] = i;
        }
        for (int d = 1; d <= n; d++)
            for (int p = 0; p <= n - d; p++)
                order[d][n - d - 2 * depth(d, p) - (2 * p < n - d)] = p;
        search(n, {}, 0);
        const auto& t = totals;
        if (reduceSpokes) {
            if (parts > 1) std::printf("part=%d/%d ", part, parts);
            std::printf("N=%d candidates=%lld obstructions=%lld\n", n,
                        t.candidates, t.classes);
            std::fflush(stdout);
            continue;
        }
        std::printf(
            "N=%d candidates=%lld terminal=%lld cubes=%lld positive=%lld "
            "centered=%lld two=%lld three=%lld four=%lld longer=%lld\n",
            n, t.candidates, t.classes, t.cubes, t.positive, t.steps[0],
            t.steps[2], t.steps[3], t.steps[4], t.steps[5]);
        if (families)
            std::printf("N=%d families=%zu larger=%lld classes=%lld"
                        " without_leaf=%lld delayed=%lld\n",
                        n, stable.size(), t.larger, t.stationary, t.noLeaf,
                        t.delayed);
        assert(t.steps[0] == 1);
        std::fflush(stdout);
    }
}
