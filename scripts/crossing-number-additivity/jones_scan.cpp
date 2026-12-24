// For each shadow, evaluate every assignment of crossings up to mirroring.
// Input: c, the number of shadows and targets, then (residue, adequacy flags)
// pairs and dart maps. Flags 1 and 2 allow adequate and nonadequate diagrams.
// Output: (shadow index, crossing mask) for each matching residue.

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

namespace {
constexpr int modulus = 1'000'000'007;
constexpr int a = 2;
constexpr int inverse_a = (modulus + 1) / 2;
constexpr int max_crossings = 13;
using Darts = std::array<int, 4 * max_crossings>;
using Target = std::pair<int, int>;

int mod(std::int64_t value) {
    value %= modulus;
    return static_cast<int>(value < 0 ? value + modulus : value);
}

// Turning on a smoothing joins two neighboring ends, either closing a loop
// or splicing their two partners together.
struct Splice {
    int x, y, first, second;

    Splice(Darts& mates, int first, int second)
        : x(mates[first]), y(mates[second]), first(first), second(second) {
        if (x != second) {
            mates[x] = y;
            mates[y] = x;
        }
    }

    int circles() const { return x == second; }

    void undo(Darts& mates) const {
        mates[x] = first;
        mates[y] = second;
    }
};

void state_weights(Darts& mates, int crossing, int c, int state, int circles,
                   const std::vector<int>& loop_weight, std::vector<int>& weights,
                   std::vector<unsigned char>& state_circles) {
    if (crossing == c) {
        weights[state] = loop_weight.at(circles - 1);
        state_circles[state] = static_cast<unsigned char>(circles);
        return;
    }
    const int d = 4 * crossing;
    for (int turn : {0, 1}) {
        Splice first(mates, d + turn, d + turn + 1);
        Splice second(mates, d + turn + 2, d + ((turn + 3) & 3));
        state_weights(mates, crossing + 1, c, state | (turn << crossing),
                      circles + first.circles() + second.circles(), loop_weight, weights,
                      state_circles);
        second.undo(mates);
        first.undo(mates);
    }
}

int base_writhe(const Darts& mates, int c, std::array<int, max_crossings>& signs) {
    Darts incoming{};
    int d = 0;
    for (int i = 0; i < 2 * c; ++i) {
        incoming[d] = 1;
        d = mates[d ^ 2];
    }
    int writhe = 0;
    for (int crossing = 0; crossing < c; ++crossing) {
        const int start = 4 * crossing;
        const int over = incoming[start] ? 0 : 2;
        const int under = incoming[start + 1] ? 1 : 3;
        signs[crossing] = ((under - over + 4) % 4 == 3) ? 1 : -1;
        writhe += signs[crossing];
    }
    return writhe;
}

bool adequate(int state, int c, const std::vector<unsigned char>& circles) {
    const int dual = state ^ ((1 << c) - 1);
    for (int bit = 0; bit < c; ++bit) {
        if (circles[state ^ (1 << bit)] >= circles[state] ||
            circles[dual ^ (1 << bit)] >= circles[dual]) {
            return false;
        }
    }
    return true;
}

void scan(Darts& mates, int c, int index, const std::vector<Target>& targets,
          const std::vector<int>& loop_weight, const std::vector<int>& normalization,
          std::vector<int>& weights, std::vector<int>& writhes,
          std::vector<unsigned char>& state_circles) {
    const int states = 1 << c;
    std::array<int, max_crossings> signs{};
    writhes[0] = base_writhe(mates, c, signs);
    state_weights(mates, 0, c, 0, 0, loop_weight, weights, state_circles);
    for (int bit = 0; bit < c; ++bit) {
        const int half = 1 << bit;
        for (int lo = 0; lo < states; lo += 2 * half) {
            for (int i = lo; i < lo + half; ++i) {
                const int x = weights[i], y = weights[i + half];
                weights[i] = mod(a * std::int64_t{x} + inverse_a * std::int64_t{y});
                weights[i + half] = mod(inverse_a * std::int64_t{x} + a * std::int64_t{y});
            }
        }
        for (int i = 0; i < half; ++i) {
            writhes[i + half] = writhes[i] - 2 * signs[bit];
        }
    }
    for (int mask = 0; mask < states; mask += 2) {
        const int value = mod(std::int64_t{weights[mask]} * normalization[writhes[mask] + c]);
        const auto target = std::lower_bound(targets.begin(), targets.end(), Target{value, 0});
        if (target != targets.end() && target->first == value &&
            (target->second & (adequate(mask, c, state_circles) ? 1 : 2))) {
            std::cout << index << ' ' << mask << '\n';
        }
    }
}
}  // namespace

int main() {
    std::ios::sync_with_stdio(false);
    int c, count, target_count;
    if (!(std::cin >> c >> count >> target_count) || c < 1 || c > max_crossings ||
        count < 0 || target_count < 0) {
        return 1;
    }
    std::vector<Target> targets(target_count);
    for (auto& [residue, flags] : targets) {
        if (!(std::cin >> residue >> flags)) return 1;
    }
    std::sort(targets.begin(), targets.end());
    std::vector<int> loop_weight(c + 1, 1);
    const int delta = mod(-a * a - std::int64_t{inverse_a} * inverse_a);
    for (int i = 1; i <= c; ++i) {
        loop_weight[i] = mod(std::int64_t{delta} * loop_weight[i - 1]);
    }
    // (-A)^(-3w), indexed by c + w, starting with w = -c.
    std::vector<int> normalization(2 * c + 1, 1);
    for (int i = 0; i < c; ++i) {
        normalization[0] = mod(-8 * std::int64_t{normalization[0]});
    }
    const int step = mod(-std::int64_t{inverse_a} * inverse_a % modulus * inverse_a);
    for (int i = 1; i <= 2 * c; ++i) {
        normalization[i] = mod(std::int64_t{step} * normalization[i - 1]);
    }
    std::vector<int> weights(1 << c), writhes(1 << c);
    std::vector<unsigned char> state_circles(1 << c);
    Darts mates{};
    for (int index = 0; index < count; ++index) {
        for (int d = 0; d < 4 * c; ++d) {
            if (!(std::cin >> mates[d]) || mates[d] < 0 || mates[d] >= 4 * c) return 1;
        }
        scan(mates, c, index, targets, loop_weight, normalization,
             weights, writhes, state_circles);
    }
}
