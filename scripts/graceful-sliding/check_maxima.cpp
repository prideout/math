// Test maxima in the section "A maximum of the non-unit positions".
// clang++ -std=c++20 -O3 check_maxima.cpp -o /tmp/maxima
// /tmp/maxima 2 16

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>

namespace {
using Mask = std::uint32_t;
constexpr int limit = 26;
using Row = std::array<Mask, limit + 1>;

Mask bit(int i) {
    return Mask(1) << i;
}

int n, freeLengths;
int position[limit + 1];
long long candidates, maxima, sizes[limit + 1];

// Within one tree, path[x] ^ path[y] records the lengths on the path
// from x to y. Joining two trees keeps every old path unchanged.
struct Forest {
    Row tree{}, path{};

    bool add(int x, int d) {
        int y = x + d;
        Mask a = tree[x], b = tree[y];
        if (a == b) return false;
        Mask shift = path[x] ^ path[y] ^ bit(d);
        for (Mask m = b; m; m &= m - 1) path[std::countr_zero(m)] ^= shift;
        for (Mask m = a | b; m; m &= m - 1) tree[std::countr_zero(m)] = a | b;
        return true;
    }

    // An improvement visible now persists in every completion.
    bool improvement(int last) const {
        for (int d = std::max(last, freeLengths + 1); d < n; ++d)
            for (int x = position[d] + 1; x + d <= n; ++x)
                if (tree[x] == tree[x + d] &&
                    ((path[x] ^ path[x + d]) & bit(d)))
                    return true;
        return false;
    }

    // A higher position already within one tree can never become
    // available later if its path missed the edge at the first test.
    bool resolved() const {
        for (int d = freeLengths + 1; d < n; ++d)
            for (int x = position[d] + 1; x + d <= n; ++x)
                if (tree[x] != tree[x + d]) return false;
        return true;
    }

    bool canImprove(int d) const {
        if (d == 0 || resolved()) return false;
        for (int x = n - d; x >= 0; --x) {
            if (tree[x] == tree[x + d]) continue;
            Forest next = *this;
            next.add(x, d);
            if (next.improvement(d) || next.canImprove(d - 1)) return true;
        }
        return false;
    }

    void report(const char* problem) const {
        std::printf("%s at N=%d r=%d:", problem, n, freeLengths);
        for (int i = freeLengths + 1; i <= n; ++i)
            std::printf(" %d", position[i]);
        std::puts("");
        throw std::logic_error(problem);
    }

    void test() const {
        ++candidates;
        if (canImprove(freeLengths)) return;
        ++maxima;
        Mask spokes = 0;
        for (int d = freeLengths + 1; d <= n; ++d)
            if (position[d] + d == n) spokes |= bit(position[d]);

        Mask other = (bit(n + 1) - 1) ^ tree[n];
        ++sizes[std::popcount(other)];
        while (other) {
            int z = std::bit_width(other) - 1;
            Mask b = tree[z];
            other ^= b;
            Mask used = 0, gaps = 0;
            for (int d = freeLengths + 1; d <= n; ++d)
                if (b & bit(position[d])) used |= bit(d);
            int previous = -n - 1;
            for (Mask m = b; m; m &= m - 1) {
                int i = std::countr_zero(m);
                if (i < z) gaps |= bit(z - i);
                if (previous >= 0 && i - previous <= n - z + freeLengths)
                    report("spacing");
                previous = i;
                for (int j = std::max(0, i - freeLengths); j < i; ++j)
                    if ((tree[n] & bit(j)) && !(spokes & bit(j)))
                        report("missing spoke");
            }
            if (used != gaps) report("length set");
        }
    }

    void enumerate(int d) const {
        if (d == freeLengths) {
            test();
            return;
        }
        for (int x = n - d; x >= 0; --x) {
            if (tree[x] == tree[x + d]) continue;
            Forest next = *this;
            position[d] = x;
            next.add(x, d);
            if (!next.improvement(d)) next.enumerate(d - 1);
        }
    }
};
} // namespace

int main(int argc, char** argv) {
    if (argc != 3 && argc != 5) {
        std::fprintf(stderr, "usage: maxima minN maxN [minFree maxFree]\n");
        return 2;
    }
    int from = std::atoi(argv[1]), to = std::atoi(argv[2]);
    int low = argc == 5 ? std::atoi(argv[3]) : 1;
    int high = argc == 5 ? std::atoi(argv[4]) : to - 1;
    if (from < 2 || to > limit || from > to || low < 1 || high < low ||
        high >= to)
        return 2;
    for (n = from; n <= to; ++n) {
        Forest initial{};
        for (int i = 0; i <= n; ++i) initial.tree[i] = bit(i);
        for (freeLengths = low; freeLengths <= std::min(n - 1, high);
             ++freeLengths) {
            candidates = maxima = 0;
            std::fill_n(sizes, limit + 1, 0);
            initial.enumerate(n);
            std::printf("N=%d r=%d candidates=%lld maxima=%lld sizes", n,
                        freeLengths, candidates, maxima);
            for (int i = 1; i <= n; i++)
                if (sizes[i]) std::printf(" %d:%lld", i, sizes[i]);
            std::puts("");
            std::fflush(stdout);
        }
    }
}
