// Optional accelerator. Lift parity classes, prune with linear equations
// and optionally branch. Python verifies each retained identity exactly.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using std::cin;
using std::cout;
using Integer = std::int64_t;
constexpr int maxDim = 9, maxMod = 32;
constexpr Integer limit = Integer(1) << 28;
using Row = std::array<Integer, maxDim + 1>;
using Point = std::array<int, maxDim>;

struct Term {
    Row exponent;
    Integer coefficient;
    int mask;
};

#include "twist_search.hpp"

struct System {
    int n, modulus;
    std::vector<Term> terms;
    std::vector<Row> excluded;
    BranchSearch* search = nullptr;

    Integer value(const Row& a, const Point& v) const {
        Integer e = a[n];
        for (int j = 0; j < n; ++j) e += a[j] * v[j];
        return e;
    }

    // Only false rules out a class. All row entries start at most 2^28
    // in absolute value. A single elimination thus stays within 2^57.
    // If the new entries exceed 2^28, leave the class for Python.
    bool viable(const Point& v, int m) const {
        Row rows[maxMod]{}, pivot[maxDim]{};
        for (const auto& t : terms) {
            Row& r = rows[value(t.exponent, v) & (m - 1)];
            for (int i = 0; i <= n; ++i)
                r[i] += t.coefficient * t.exponent[i];
        }
        for (int k = 0; k < m + int(excluded.size()); ++k) {
            Row r = k < m ? rows[k] : excluded[k - m];
            int j = 0;
            for (; j < n; ++j) {
                if (!r[j]) continue;
                const Row& p = pivot[j];
                if (!p[j]) break;
                Integer g = std::gcd(r[j], p[j]);
                Integer a = p[j] / g, b = r[j] / g;
                for (int i = j; i <= n; ++i) {
                    r[i] = a * r[i] - b * p[i];
                    if (std::abs(r[i]) > limit) return true;
                }
            }
            if (k >= m) {
                // The moment equations imply this excluded equation.
                if (j == n && !r[n]) return false;
                continue;
            }
            if (j == n) {
                if (r[n]) return false;
                continue;
            }
            Integer g = 0;
            for (int i = j; i < n; ++i) g = std::gcd(g, r[i]);
            if (value(r, v) % (m * g)) return false;
            for (int i = j; i <= n; ++i) pivot[j][i] = r[i] / g;
        }
        return true;
    }

    void lift(Point v, int m) const {
        if (m >= 8 && !viable(v, m)) return;
        if (m == modulus) {
            if (search) {
                search->run(v);
                return;
            }
            for (int i = 0; i < n; ++i) cout << v[i] << ' ';
            cout << '\n';
            return;
        }

        // Test the polynomial modulo q^m + 1 on all binary lifts.
        const int size = 1 << n;
        Integer table[maxMod / 2][1 << maxDim];
        for (int j = 0; j < m; ++j) std::fill_n(table[j], size, 0);
        for (const auto& t : terms) {
            Integer e = value(t.exponent, v);
            table[e & (m - 1)][t.mask] +=
                (e & m) ? -t.coefficient : t.coefficient;
        }
        int bits[1 << maxDim], count = size;
        std::iota(bits, bits + size, 0);
        for (int j = 0; j < m && count; ++j) {
            auto& x = table[j];
            for (int b = 1; b < size; b *= 2) {
                for (int start = 0; start < size; start += 2 * b) {
                    for (int i = start; i < start + b; ++i) {
                        Integer a = x[i], d = x[i + b];
                        x[i] = a + d;
                        x[i + b] = a - d;
                    }
                }
            }
            int used = 0;
            for (int i = 0; i < count; ++i)
                if (!x[bits[i]]) bits[used++] = bits[i];
            count = used;
        }
        for (int i = 0; i < count; ++i) {
            Point w = v;
            for (int j = 0; j < n; ++j) w[j] += m * ((bits[i] >> j) & 1);
            lift(w, 2 * m);
        }
    }

    void run(bool branch) {
        int numTerms, numExcluded, numClasses;
        cin >> n >> modulus >> numTerms >> numExcluded >> numClasses;
        assert(cin && n >= 1 && n <= maxDim);
        assert(modulus >= 2 && modulus <= maxMod && !(modulus & (modulus-1)));
        terms.resize(numTerms);
        excluded.resize(numExcluded);
        Integer total = 0;
        for (auto& t : terms) {
            t.mask = 0;
            Integer height = 1;
            for (int i = 0; i <= n; ++i) {
                cin >> t.exponent[i];
                assert(t.exponent[i] >= -limit && t.exponent[i] <= limit);
                height = std::max(height, std::abs(t.exponent[i]));
                if (i < n) t.mask |= (t.exponent[i] & 1) << i;
            }
            cin >> t.coefficient;
            assert(t.coefficient >= -limit && t.coefficient <= limit);
            total += height * std::abs(t.coefficient);
            assert(total <= limit);
        }
        for (auto& r : excluded) {
            for (int i = 0; i <= n; ++i) {
                cin >> r[i];
                assert(r[i] >= -limit && r[i] <= limit);
            }
        }
        BranchSearch solver{n, modulus, terms, excluded, {}, {}};
        if (branch) search = &solver;
        for (int k = 0; k < numClasses; ++k) {
            Point v{};
            for (int i = 0; i < n; ++i) {
                cin >> v[i];
                assert(v[i] == 0 || v[i] == 1);
            }
            assert(cin);
            lift(v, 2);
        }
        cout << "!\n";
    }
};

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int count;
    cin >> count;
    bool branch = argc == 2 && std::string(argv[1]) == "--branch";
    for (int i = 0; i < count; ++i) System{}.run(branch);
}
