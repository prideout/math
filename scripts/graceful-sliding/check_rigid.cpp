// Exhaust the rigid trees and one-slide exits in C55.
// Use the reflected labels from the workbook. Vertex 1 is the missing label
// and is identified with 0 for every cut test. There are m + 2 vertices in
// the original problem, with m = N - 1.

#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

namespace {
using Mask = std::uint32_t;
constexpr int limit = 23;
using Row = std::array<Mask, limit + 1>;

constexpr Mask bit(int i) {
    return Mask{1} << i;
}
constexpr Mask below(int i) {
    return bit(i) - 1;
}

// The class of a vertex is stored at each of its members.
struct Partition {
    Row group;

    void join(int x, int y) {
        Mask s = group[x] | group[y];
        if (s == group[x]) return;
        for (Mask t = s; t; t &= t - 1) group[std::countr_zero(t)] = s;
    }
};

// Entry zero is the forest itself. The other entries, for chosen lengths d,
// omit d but identify both ends of every lower position and of (1, 1+d).
using State = std::array<Partition, limit + 1>;

struct Search {
    int m;
    std::array<int, limit + 1> order{}, pos{};
    long long minima = 0, rigid = 0, failures = 0;

    void inspect(const State& state) {
        ++minima;
        Row far{};
        for (int d = 1; d < m; ++d) {
            const auto& g = state[d].group;
            assert(g[pos[d]] != g[pos[d] + d]);
            far[d] = below(m + 1) ^ g[0];
            assert(!(far[d] & bit(d + 1)));
        }
        int b = std::countr_zero(far[1]);
        assert(b == pos[1] + 1);

        bool exit = false;
        for (int d = 1; d < m; ++d) {
            Mask side = far[d];
            Mask slides = (side ^ (side >> d)) & below(m + 1 - d);
            assert(std::countr_zero(slides) == pos[d]);
            slides ^= bit(pos[d]);
            for (; slides; slides &= slides - 1) {
                int x = std::countr_zero(slides);
                Mask pair = bit(x) | bit(x + d);
                auto crosses = [&](int h) {
                    return std::popcount(pair & far[h]) == 1;
                };

                // A crossed cut h != d changes by symmetric difference
                // with far[d]. Test the unit minimum, then all keys in it.
                if (d != 1 && crosses(1) && (side & below(b))) return;
                for (Mask t = side; t; t &= t - 1) {
                    int h = std::countr_zero(t) - 1;
                    if (crosses(h)) exit = true;
                }
            }
        }
        ++rigid;
        if (!exit) {
            if (++failures <= 3) {
                std::printf("  m=%d witness", m);
                for (int d = 1; d < m; ++d) std::printf(" %d", pos[d]);
                std::puts("");
            }
        }
    }

    void visit(int step, const State& state) {
        int d = order[step];
        if (!d) {
            inspect(state);
            return;
        }

        Partition cut = state[0];
        cut.join(0, d + 1);
        for (int x = 0; x + d <= m; ++x) {
            int y = x + d;
            if (cut.group[x] == cut.group[y]) continue;

            State child;
            bool possible = true;
            for (int k = 1; k < step; ++k) {
                int h = order[k];
                child[h] = state[h];
                child[h].join(x, y);
                const auto& g = child[h].group;
                if (g[pos[h]] == g[pos[h] + h]) {
                    possible = false;
                    break;
                }
            }
            if (possible) {
                pos[d] = x;
                child[d] = cut;
                child[0] = state[0];
                child[0].join(x, y);
                visit(step + 1, child);
            }
            // All later choices of d must forbid this position.
            cut.join(x, y);
        }
    }

    void run() {
        State state{};
        for (int i = 0; i <= m; ++i) state[0].group[i] = bit(i);
        state[0].join(0, 1);
        order[1] = 1;
        for (int i = 2; i < m; ++i) order[i] = m + 1 - i;
        visit(1, state);
        std::printf("vertices=%d minima=%lld rigid=%lld failures=%lld\n", m + 2,
                    minima, rigid, failures);
        std::fflush(stdout);
    }
};
} // namespace

int main(int argc, char** argv) {
    int first = argc > 1 ? std::atoi(argv[1]) : 5;
    int last = argc > 2 ? std::atoi(argv[2]) : 19;
    if (argc > 3 || first < 5 || last < first || last > limit + 2) return 1;
    for (int n = first; n <= last; ++n) Search{n - 2}.run();
}
