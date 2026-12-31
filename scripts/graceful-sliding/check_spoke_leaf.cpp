// Carry out the construction of a unit leaf without extra spokes, checking
// every claim of the proof along the way.
//
//   check_spoke_leaf all N                        every tree on [0,N]
//   check_spoke_leaf random SEED LOW HIGH TRIALS  random trees, HIGH <= 62
//
// A spoke is an edge of length below N meeting 0 or N. From each start we make
// slides that never increase the number of spokes until it drops or the unit
// edge has a leaf and misses 0 and N.

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <string_view>
#include <vector>

using Mask = std::uint64_t;
using Positions = std::array<int, 64>;

int N, n;  // n = N - 1 is the largest internal label.
Positions p, start;
int slides, first_count;
bool dropped;

#define CHECK(claim) \
    do { \
        if (!(claim)) fail(__LINE__, #claim); \
    } while (false)

[[noreturn]] void fail(int line, const char* claim) {
    std::printf("line %d: %s fails from", line, claim);
    for (int d = 1; d <= N; ++d) std::printf(" %d", start[d]);
    std::puts("");
    std::exit(1);
}

Mask bit(int x) { return Mask{1} << x; }
bool in(Mask s, int x) { return s >> x & 1; }
Mask labels() { return bit(N + 1) - 1; }
bool internal(int x) { return 1 <= x && x <= n; }
bool spoke(int d) { return p[d] == 0 || p[d] + d == N; }

int spokes() {
    int count = 0;
    for (int d = 1; d < N; ++d) count += spoke(d);
    return count;
}

// The component of x on the labels in allowed, without the edge of length cut.
Mask component(int x, Mask allowed, int cut) {
    Mask adjacent[64] = {};
    for (int d = 1; d <= N; ++d) {
        int y = p[d];
        if (d == cut || !in(allowed, y) || !in(allowed, y + d)) continue;
        adjacent[y] |= bit(y + d);
        adjacent[y + d] |= bit(y);
    }
    Mask seen = bit(x), pending = seen;
    while (pending) {
        Mask next = adjacent[std::countr_zero(pending)] & ~seen;
        pending &= pending - 1;
        seen |= next;
        pending |= next;
    }
    return seen;
}

// The side of the unit cut away from 0 and N.
Mask unit_side() { return labels() & ~component(0, labels(), 1); }

void slide(int d, int x, int y) {
    int low = std::min(x, y);
    CHECK(d < N && std::abs(x - y) == d && low >= 0 && low + d <= N);
    if (p[d] == low) return;
    int before = spokes();
    p[d] = low;
    ++slides;
    CHECK(component(0, labels(), 0) == labels());
    CHECK(spokes() <= before);
    dropped = spokes() < first_count;
}

void reflect() {
    for (int d = 1; d <= N; ++d) p[d] = N - d - p[d];
}

// The length of the first edge on the path from x to y inside K.
int first_edge(int x, int y, Mask K) {
    for (int d = 1; d <= N; ++d) {
        int other = p[d] == x ? x + d : p[d] + d == x ? p[d] : -1;
        if (other >= 0 && in(K, other) && !in(component(x, K, d), y)) return d;
    }
    CHECK(false);
}

// Cut the set U away from the unit edge at an internal edge if possible.
bool shrink(Mask U) {
    for (int h = 2; h < N; ++h) {
        if (!in(U, p[h]) || !in(U, p[h] + h)) continue;
        Mask part = component(p[h], U, h);
        for (Mask P : {part, U & ~part}) {
            Mask Q = U & ~P;
            int unit = 0, moved = 0, unit_end = 0, moved_end = 0;
            for (int x = 1; x <= n; ++x) {
                for (int y : {x - 1, x + 1})
                    if (in(P, x) && internal(y) && !in(U, y))
                        unit = x, unit_end = y;
                for (int y : {x - h, x + h})
                    if (in(Q, x) && internal(y) && !in(U, y))
                        moved = x, moved_end = y;
            }
            if (!unit || !moved) continue;
            slide(1, unit, unit_end);
            slide(h, moved, moved_end);
            CHECK(!dropped && unit_side() == P);
            return true;
        }
    }
    return false;
}

// Cut the edge bc of length h in U, using the edge of length g outside U.
bool exchange(int g, int b, int c, int h, Mask K) {
    Mask X = component(p[g], K, g);
    for (auto [x, y] : {std::pair{b, c}, std::pair{c, b}}) {
        for (int target : {y - g, y + g}) {
            if (!internal(target)) continue;
            CHECK(in(K, target));
            for (int next : {x - 1, x + 1}) {
                CHECK(internal(next) && in(K, next));
                if (in(X, next) == in(X, target)) continue;
                int shift = 0;
                for (int e : {-1, 1})
                    if (in(X, b + e) != in(X, c + e)) shift = e;
                if (!spoke(g) && !shift) continue;
                slide(1, x, next);
                slide(g, y, target);
                if (!dropped) slide(h, b + shift, c + shift);
                return true;
            }
        }
    }
    return false;
}

// U is a residue class containing 1. Compare the labels 2 and z + 1.
void cut_first_class(Mask U, int z) {
    int h = z - 1;
    Mask K = labels() & ~U;
    Mask with_one = component(1, U, h), with_z = U & ~with_one;
    int g = first_edge(z + 1, 2, K);
    if (g == n) {
        CHECK(z == n - 1 && p[n] == 0 && p[n - 1] == 2);
        slide(1, z, n);
        slide(n, 1, N);
        CHECK(!in(unit_side(), 1) && !in(unit_side(), 2));
        return;
    }
    Mask near = component(z + 1, K, g);
    bool z_far = !in(near, 0);
    Mask Z = z_far ? near : K & ~near;
    int target = 1 + g;
    CHECK(internal(target) && in(K, target));
    // Put the unit edge on Z, or on the other side of the cut.
    auto unit = [&](bool on_Z) {
        if (on_Z == z_far) slide(1, z, z + 1);
        else slide(1, 1, 2);
    };
    if (spoke(g)) {
        CHECK(z_far);
        unit(!in(Z, target));
        slide(g, 1, target);
        CHECK(dropped);
    } else if (!in(Z, target)) {
        unit(true);
        slide(g, 1, target);
        CHECK(unit_side() == Z);
    } else if (!z_far) {
        unit(false);
        slide(g, 1, target);
        slide(h, 2, z + 1);
        CHECK(unit_side() == with_z);
    } else {
        int other = z + g <= n ? z + g : z - g;
        CHECK(internal(other) && in(K, other));
        if (!in(Z, other)) {
            unit(true);
            slide(g, z, other);
            CHECK(unit_side() == Z);
        } else {
            unit(false);
            slide(g, z, other);
            slide(h, 2, z + 1);
            CHECK(unit_side() == with_one);
        }
    }
}

void construct() {
    start = p;
    n = N - 1;
    slides = 0;
    dropped = false;
    first_count = spokes();
    if (spoke(1)) {
        Mask U = unit_side();
        int x = 1;
        while (x < n && in(U, x) == in(U, x + 1)) ++x;
        CHECK(x < n);
        slide(1, x, x + 1);
        CHECK(dropped);
    }
    while (!dropped && std::popcount(unit_side()) > 1) {
        CHECK(!spoke(1) && slides <= 9 * N);
        if (in(unit_side(), n)) reflect();
        Mask U = unit_side();
        CHECK(!in(U, 0) && !in(U, n) && !in(U, N));
        if (shrink(U)) continue;

        int a = std::countr_zero(U), z = 63 - std::countl_zero(U), h = z - a;
        int gap = std::countr_zero(U & (U - 1)) - a;
        CHECK(gap >= 2 && p[h] == a);
        for (int x = 1; x <= n; ++x) CHECK(in(U, x) == ((x - a) % gap == 0));
        if (a == 1) {
            cut_first_class(U, z);
            continue;
        }
        auto reach = [](int x) { return std::max(x - 1, n - x); };
        int b = reach(a) <= reach(z) ? a : z, c = a + z - b;
        int e = b == a ? 1 : -1, w = b + e;
        Mask K = labels() & ~U;
        for (int d = 2; d <= N; ++d)
            if (p[d] == w || p[d] + d == w) CHECK(d <= reach(b));
        CHECK(exchange(first_edge(w, c + e, K), b, c, h, K) ||
              exchange(first_edge(w, b - e, K), b, c, h, K));
        CHECK(dropped || ((unit_side() & ~U) == 0 && unit_side() != U));
    }
    CHECK(dropped || !spoke(1));
}

long trees;
int longest;

void test() {
    Positions saved = p;
    construct();
    ++trees;
    longest = std::max(longest, slides);
    p = saved;
}

void merge(Positions& symbol, int d) {
    int from = symbol[p[d] + d], to = symbol[p[d]];
    for (int x = 0; x <= N; ++x)
        if (symbol[x] == from) symbol[x] = to;
}

void generate(int d, const Positions& symbol) {
    if (!d) return test();
    for (int x = 0; x + d <= N; ++x) {
        if (symbol[x] == symbol[x + d]) continue;
        p[d] = x;
        Positions merged = symbol;
        merge(merged, d);
        generate(d - 1, merged);
    }
}

Positions first_symbols() {
    Positions symbol{};
    std::iota(symbol.begin(), symbol.end(), 0);
    symbol[N] = 0;
    p[N] = 0;
    return symbol;
}

int main(int c, char** v) {
    std::string_view mode = c > 1 ? v[1] : "";
    if (mode == "all" && c == 3) {
        N = std::atoi(v[2]);
        generate(N - 1, first_symbols());
    } else if (mode == "random" && c == 6 && std::atoi(v[4]) <= 62) {
        std::mt19937 random(std::atoi(v[2]));
        int low = std::atoi(v[3]), high = std::atoi(v[4]);
        for (long trials = std::atol(v[5]); trials; --trials) {
            N = low + int(random() % (high - low + 1));
            Positions symbol = first_symbols();
            for (int d = N - 1; d; --d) {
                std::vector<int> choices;
                for (int x = 0; x + d <= N; ++x)
                    if (symbol[x] != symbol[x + d]) choices.push_back(x);
                // Prefer the ends sometimes, for more spokes.
                p[d] = random() % 3 ? choices[random() % choices.size()]
                     : random() % 2 ? choices.front() : choices.back();
                merge(symbol, d);
            }
            test();
        }
    } else {
        std::fprintf(stderr, "See the comment at the top of this file.\n");
        return 1;
    }
    std::printf("%ld trees, at most %d slides\n", trees, longest);
}
