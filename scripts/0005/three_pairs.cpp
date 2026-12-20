// Finite searches for the Jones unknot workbook. Run check_three_pairs.py,
// which supplies certified sines, rotation axes and discriminant bounds.
// All phases are in units of pi / D. Quaternion entries are in units of 1 / S.

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Int = std::int64_t;
using Word = std::array<int, 6>;
constexpr Int S = 1 << 26;
constexpr int depth = 11;
constexpr int D = 8 * 3 * (1 << depth);
constexpr int cutoff = 2000;
constexpr int last_grid = 8192;

struct Axis {
    Int x, y;
};

struct Sample {
    int phase;
    Axis axis;
    Int low, high;
};

std::array<Int, 2 * D> sine;

// Trace of a product of six unit quaternions, multiplied by (-1)^(k+1).
// The L axis is i. The R axis is x*i + y*j. Each integer division
// truncates towards zero. The largest intermediate is below 16*S*S.
Int trace(int k, const Word& phases, Axis axis) {
    Int a = S, b = 0, c = 0, d = 0;
    for (int i = 0; i < 6; ++i) {
        int j = phases[i] % (2 * D);
        if (j < 0) j += 2 * D;
        Int r = sine[(j + D / 2) % (2 * D)], s = sine[j];
        Int x = i % 2 ? s * axis.x / S : s;
        Int y = i % 2 ? s * axis.y / S : 0;
        Int A = a * r - b * x - c * y;
        Int B = a * x + b * r - d * y;
        Int C = a * y + c * r + d * x;
        Int E = b * y - c * x + d * r;
        a = A / S;
        b = B / S;
        c = C / S;
        d = E / S;
    }
    return (k == 2 ? -2 : 2) * a;
}

using Grid = std::vector<Sample>;

Grid read_grid() {
    int size;
    std::cin >> size;
    Grid grid(size);
    for (auto& t : grid)
        std::cin >> t.phase >> t.axis.x >> t.axis.y >> t.low >> t.high;
    assert(std::cin);
    return grid;
}

bool passes(int k, const Word& powers, const Grid& grid) {
    for (const auto& t : grid) {
        Word phases;
        for (int i = 0; i < 6; ++i) phases[i] = powers[i] * t.phase;
        Int m = trace(k, phases, t.axis);
        if (m < t.low || m > t.high) return false;
    }
    return true;
}

// Includes zeros. Interchanging the two L powers, or the two R powers,
// preserves the trace by the two-pair formula.
void check_shortened(int k, const Grid& grid) {
    int count = 0;
    for (int p = 0; p < 400; ++p) {
        int q = p + 6 * k - 5;
        if (k == 2 && p + q >= 400) continue;
        for (int a = 0; 2 * a <= p; ++a) {
            for (int b = 0; 2 * b <= q; ++b) {
                if (k == 3 && std::max(p - a, q - b) >= 200) continue;
                Word w{a, b, p - a, q - b, 0, 0};
                assert(!passes(k, w, grid));
                ++count;
            }
        }
    }
    std::cerr << "k = " << k << ": excluded " << count
              << " short two-pair words.\n";
}

// A triangle is the part of the probability simplex in a cube of side
// 1/n with lower corner v/n. The fractional coordinates sum to s (1 or 2).
struct Triangle {
    std::array<int, 3> v{};
    int s = 1;

    Triangle child(int i) const {
        Triangle t;
        for (int j = 0; j < 3; ++j)
            t.v[j] = 2 * v[j] + (s == 1 ? j == i : j != i);
        t.s = i == 3 ? 3 - s : s;
        return t;
    }
};

// A pair of opposite positions, or the other four, can be shortened
// together. Check the lower corners, so this holds for the entire cell.
bool can_shorten(const Word& v, int n) {
    for (int i = 0; i < 3; ++i) {
        if (16 * std::min(v[i], v[i + 3]) >= 15 * n) return true;
        int m = n;
        for (int j = 0; j < 6; ++j)
            if (j % 3 != i) m = std::min(m, v[j]);
        if (64 * m >= 31 * n) return true;
    }
    return false;
}

struct Probe {
    int base, step;
    Axis axis;
    Int low, high;
};

struct Cover {
    int k, excess;
    std::array<std::vector<Probe>, depth + 1> probes;
    Int shortened = 0, excluded = 0;

    Cover(int k, Axis at_quarter, Axis at_eighths) : k(k), excess(6 * k - 5) {
        for (int level = 0; level <= depth; ++level) {
            int n = 1 << level;
            auto add = [&](int base, int step, Axis axis, int slope) {
                // 2 * |h| * (4(2+excess/4000)/(3n) + excess/4000
                //            + slope/2000), h = step*pi/8. Use pi < 22/7.
                Int num = 4 * (8000 + excess) + 3 * n * (excess + 2 * slope);
                Int den = 28 * 3 * n * 4000;
                Int err = 22 * S * std::abs(step) * num / den + S / 1000 + 2;
                Int lo = base == 3 ? S - err : -3 * S;
                Int hi = base == 2 ? 3 * S / 5 + err : 3 * S;
                if (lo > -2 * S || hi < 2 * S)
                    probes[level].push_back({base, step, axis, lo, hi});
            };
            for (int i = 1; i <= 440; ++i) {
                if (i <= 240) add(3, -i, at_eighths, 2);
                if (i <= 36) add(3, i, at_eighths, 2);
                add(2, i, at_quarter, 6);
            }
        }
    }

    void check(const Word& w, int level = 0, Triangle l = {}, Triangle r = {}) {
        Word v;
        for (int i = 0; i < 3; ++i) {
            v[2 * i] = l.v[i];
            v[2 * i + 1] = r.v[i];
        }
        if (can_shorten(v, 1 << level)) {
            ++shortened;
            return;
        }
        // Center of each triangle in units of 8/D.
        for (int i = 0; i < 6; ++i)
            v[i] = (3 * v[i] + (i % 2 ? r.s : l.s)) << (depth - level);
        for (const auto& t : probes[level]) {
            Word phases;
            for (int i = 0; i < 6; ++i) {
                int shift = t.step * v[i];
                if (i % 2) shift += shift * excess / 4000;
                phases[i] = w[i] * t.base * (D / 8) + shift;
            }
            Int m = trace(k, phases, t.axis);
            if (m < t.low || m > t.high) {
                ++excluded;
                return;
            }
        }
        assert(level < depth);
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                check(w, level + 1, l.child(i), r.child(j));
    }
};

bool canonical(const Word& w) {
    for (int i : {0, 2, 4}) {
        for (int s : {-1, 1}) {
            Word v;
            for (int j = 0; j < 6; ++j) v[j] = w[(i + s * j + 6) % 6];
            if (v < w) return false;
        }
    }
    return true;
}

void search(int k, const Grid& shortened, const std::vector<Grid>& grids,
            Axis quarter, Axis eighths) {
    check_shortened(k, shortened);
    Cover cover(k, quarter, eighths);
    int excess = 6 * k - 5;
    std::vector<Word> words;
    for (int code = 0; code < (1 << 15); ++code) {
        Word w{};
        for (int i = 0; i < 5; ++i) w[i] = (code >> (3 * i)) & 7;
        int f = w[0] - w[1] + w[2] - w[3] + w[4] + excess;
        w[5] = (f + 16) % 8;
        if (!canonical(w)) continue;
        w[5] = f;  // use the exact writhe, including for negative f
        if (!passes(k, w, grids[0])) continue;
        cover.check(w);
        words.push_back(w);
    }
    std::cerr << words.size() << " residue classes mod 8: "
              << cover.excluded << " cells excluded, " << cover.shortened
              << " cells shortened.\n";

    // p < 2000. At each doubling only the first five residues are free.
    int M = 8;
    for (size_t level = 1; level < grids.size(); ++level) {
        M *= 2;
        std::vector<Word> next;
        for (auto w : words) {
            for (int mask = 0; mask < 32; ++mask) {
                Word v = w;
                for (int i = 0; i < 5; ++i)
                    if (mask & (1 << i)) v[i] += M / 2;
                int p = v[0] + v[2] + v[4];
                v[5] = p + excess - v[1] - v[3];
                int f = (v[5] + 2 * M) % M;
                int q = v[1] + v[3] + f;
                // A zero residue costs at least M in a positive word.
                p += M * ((v[0] == 0) + (v[2] == 0) + (v[4] == 0));
                q += M * ((v[1] == 0) + (v[3] == 0) + (f == 0));
                if (p >= cutoff || q >= cutoff + excess) continue;
                if (passes(k, v, grids[level])) next.push_back(v);
            }
        }
        words.swap(next);
        std::cerr << M << ": " << words.size() << "  ";
    }
    std::cerr << '\n';
    assert(M == last_grid);
    for (auto w : words) {
        assert(*std::min_element(w.begin(), w.end()) > 0);
        assert(w[0] + w[2] + w[4] < cutoff);
        std::cout << k;
        for (int a : w) std::cout << " " << a;
        std::cout << '\n';
    }
}

int main() {
    std::ios::sync_with_stdio(false);
    int scale, denominator;
    std::cin >> scale >> denominator;
    assert(scale == S && denominator == D);
    for (auto& v : sine) std::cin >> v;
    Axis quarter, eighths;
    std::cin >> quarter.x >> quarter.y >> eighths.x >> eighths.y;
    Grid shortened = read_grid();
    std::vector<Grid> grids;
    for (int m = 8; m <= last_grid; m *= 2) grids.push_back(read_grid());
    for (int k : {2, 3}) search(k, shortened, grids, quarter, eighths);
}
