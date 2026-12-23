// Optional exact branching for twist_residues.cpp. All successful affine
// systems are checked again in Python. Throwing Fallback sends the entire
// starting residue to Python for unrestricted integer arithmetic.
#pragma once

#include <unordered_map>

struct Fallback {};
using Matrix = std::array<Row, maxDim>;

struct MatrixHash {
    std::size_t operator()(const Matrix& a) const {
        std::size_t result = 0;
        for (auto& row : a)
            for (auto x : row) result = 239 * result + std::size_t(x);
        return result;
    }
};

// Combine two rows, cancelling entry j. Before this step the absolute
// values are at most 2^28, so the intermediate bound is 2^57.
template<class Vector>
bool cancel(Vector& r, const Vector& p, int j, int start, int end) {
    if (!r[j]) return true;
    Integer g = std::gcd(r[j], p[j]), a = p[j] / g, b = r[j] / g;
    bool large = false;
    for (int k = start; k < end; ++k) {
        r[k] = a*r[k] - b*p[k];
        large |= std::abs(r[k]) > limit;
    }
    if (large) {
        g = 0;
        for (int k = start; k < end; ++k) g = std::gcd(g, r[k]);
        for (int k = start; k < end; ++k) {
            r[k] /= g;
            if (std::abs(r[k]) > limit) return false;
        }
    }
    return true;
}

struct BranchSearch {
    struct Node {
        // A representative original term index and a combined coefficient.
        std::vector<std::pair<int, Integer>> support;
        std::uint64_t visited = 0;
        bool dead = false;
    };

    int n, modulus;
    const std::vector<Term>& terms;
    const std::vector<Row>& excluded;
    std::unordered_map<Matrix, Node, MatrixHash> memo;
    std::vector<int> bucket;
    std::uint64_t stamp = 0;
    int steps = 0;

    void subtract(Row& r, const Row& p, int j) const {
        if (!cancel(r, p, j, 0, n+1)) throw Fallback{};
    }

    // The equation must hold at some v + modulus*z.
    bool normalize(Row& r, const Point& v) const {
        Integer g = 0, value = r[n];
        for (int i = 0; i < n; ++i) {
            g = std::gcd(g, r[i]);
            value += r[i]*v[i];
        }
        if (!g) return !r[n];
        if (value % (g*modulus)) return false;
        if (g > 1)
            for (int i = 0; i <= n; ++i) r[i] /= g;
        return true;
    }

    bool append(Matrix& a, Row r, const Point& v) const {
        for (int i = 0; i < n; ++i)
            if (a[i][i]) subtract(r, a[i], i);
        if (!normalize(r, v)) return false;
        int j = 0;
        while (j < n && !r[j]) ++j;
        if (j == n) return true;
        if (r[j] < 0)
            for (int i = 0; i <= n; ++i) r[i] = -r[i];
        for (int i = 0; i < j; ++i) {
            if (!a[i][j]) continue;
            subtract(a[i], r, j);
            if (!normalize(a[i], v)) return false;
        }
        a[j] = r;
        return true;
    }

    void build(Node& node, const Matrix& a, const Node* parent) {
        for (Row r : excluded) {
            for (int j = 0; j < n; ++j)
                if (a[j][j]) subtract(r, a[j], j);
            if (r == Row{}) {
                node.dead = true;
                return;
            }
        }

        // Substitute the pivots, clearing a common denominator. It is
        // bounded by 2^15 before each lcm. Projection involves at most
        // nine products of entries bounded by 2^10, 2^15 and 2^28.
        Integer d = 1;
        int rank = 0;
        for (int j = 0; j < n; ++j) {
            if (!a[j][j]) continue;
            d = std::lcm(d, a[j][j]);
            if (d > (1 << 15)) throw Fallback{};
            ++rank;
        }
        Matrix basis{};
        for (int i = 0; i < n; ++i)
            if (a[i][i])
                for (int j = 0; j <= n; ++j)
                    basis[i][j] = d / a[i][i] * a[i][j];

        int size = int(parent ? parent->support.size() : terms.size());
        auto index = [&](int i) { return parent ? parent->support[i].first : i; };
        std::vector<std::pair<Row, int>> sorted;
        sorted.reserve(size);
        for (int k = 0; k < size; ++k) {
            const Row& r = terms[index(k)].exponent;
            Row w{};
            for (int j = 0; j <= n; ++j) w[j] = d*r[j];
            for (int i = 0; i < n; ++i)
                if (r[i] && basis[i][i])
                    for (int j = 0; j <= n; ++j) w[j] -= r[i]*basis[i][j];
            sorted.emplace_back(w, k);
        }
        std::sort(sorted.begin(), sorted.end());
        for (int i = 0; i < size;) {
            int j = i;
            Integer c = 0;
            while (j < size && sorted[j].first == sorted[i].first) {
                int k = sorted[j++].second;
                c += parent ? parent->support[k].second : terms[k].coefficient;
            }
            if (c) node.support.emplace_back(index(sorted[i].second), c);
            i = j;
        }
        if (node.support.empty()) {
            cout << "= " << rank << ' ';
            for (int i = 0; i < n; ++i)
                if (a[i][i])
                    for (int j = 0; j <= n; ++j) cout << a[i][j] << ' ';
            cout << '\n';
        }
        if (rank == n) node.dead = true;
    }

    // An optional second-moment test. Reject only when the quadratic
    // equations force a nonzero constant or a product of excluded forms
    // to vanish. The coordinates are the free variables followed by one.
    bool impossible(const Matrix& a, const Point& v, const Node& node) const {
        int count = 0, free[maxDim+1]{};
        for (int i = 0; i < n; ++i) {
            if (!a[i][i]) free[count++] = i;
            if (a[i][i] > 1) return false;
        }
        free[count++] = n;
        auto project = [&](const Row& r, Row& w) {
            for (int j = 0; j < count; ++j) {
                Integer x = r[free[j]];
                for (int i = 0; i < n; ++i) x -= r[i]*a[i][free[j]];
                if (std::abs(x) > 256) return false;
                w[j] = x;
            }
            return true;
        };

        constexpr int width = (maxDim+1)*(maxDim+2)/2;
        using Quadratic = std::array<Integer, width>;
        int size = count*(count+1)/2;
        Quadratic rows[maxMod]{};
        Row w{};
        for (auto [index, c] : node.support) {
            if (!project(terms[index].exponent, w)) return false;
            Quadratic& r = rows[bucket[index]];
            // Sum of absolute coefficients <= 2^28, so sums <= 2^44.
            int k = 0;
            for (int i = 0; i < count; ++i)
                for (int j = i; j < count; ++j) r[k++] += c*w[i]*w[j];
        }
        int pivot[width];
        std::fill_n(pivot, size, -1);
        auto reduce = [&](Quadratic& r) {
            for (int k = 0; k < size; ++k) {
                if (!r[k]) continue;
                if (pivot[k] < 0) return k;
                if (!cancel(r, rows[pivot[k]], k, k, size)) return -1;
            }
            return size;
        };
        for (int j = 0; j < modulus; ++j) {
            for (int k = 0; k < size; ++k)
                if (std::abs(rows[j][k]) > limit) return false;
            int k = reduce(rows[j]);
            if (k < 0) return false;
            if (k == size-1) return true;
            if (k < size) pivot[k] = j;
        }

        std::vector<Row> test;
        for (const Row& r : excluded) {
            Integer x = r[n];
            for (int i = 0; i < n; ++i) x += r[i]*v[i];
            if (x % modulus || !project(r, w)) continue;
            test.push_back(w);
            for (const Row& t : test) {
                Quadratic row{};
                int k = 0;
                for (int i = 0; i < count; ++i)
                    for (int j = i; j < count; ++j)
                        row[k++] = w[i]*t[j] + w[j]*t[i];
                if (reduce(row) == size) return true;
            }
        }
        return false;
    }

    void descend(const Matrix& a, const Point& v, const Node* parent = nullptr) {
        if (++steps > 30000) throw Fallback{};
        auto it = memo.find(a);
        if (it == memo.end()) {
            Node data;
            build(data, a, parent);
            it = memo.emplace(a, std::move(data)).first;
        }
        Node& node = it->second;
        if (node.visited == stamp || node.dead || node.support.empty()) return;
        node.visited = stamp;
        if (!parent && node.support.size() > 60 && impossible(a, v, node))
            return;

        // Terms merged on this space agree modulo the modulus at any
        // compatible v. We may use any original representative per term.
        int counts[maxMod][2]{};
        for (auto [k, c] : node.support) ++counts[bucket[k]][c > 0];
        int low = int(node.support.size())+1, first = -1;
        bool positive = false;
        for (auto [k, c] : node.support) {
            int choices = counts[bucket[k]][c < 0];
            if (!choices) return;
            if (choices < low) {
                low = choices;
                first = k;
                positive = c > 0;
            }
        }
        for (auto [k, c] : node.support) {
            if (bucket[k] != bucket[first] || (c > 0) == positive) continue;
            Row row{};
            for (int i = 0; i <= n; ++i)
                row[i] = terms[first].exponent[i] - terms[k].exponent[i];
            Matrix b = a;
            if (append(b, row, v)) {
                assert(b != a);
                descend(b, v, &node);
            }
        }
    }

    void run(const Point& v) {
        if (memo.size() > 40000) memo.clear();
        steps = 0;
        ++stamp;
        bucket.clear();
        Row rows[maxMod]{};
        try {
            for (auto& t : terms) {
                Integer value = t.exponent[n];
                for (int i = 0; i <= n; ++i) {
                    if (std::abs(t.exponent[i]) > 1024) throw Fallback{};
                    if (i < n) value += t.exponent[i]*v[i];
                }
                int k = int(value & (modulus-1));
                bucket.push_back(k);
                for (int i = 0; i <= n; ++i)
                    rows[k][i] += t.coefficient*t.exponent[i];
            }
            Matrix a{};
            for (int k = 0; k < modulus; ++k)
                if (!append(a, rows[k], v)) return;
            descend(a, v);
        } catch (Fallback) {
            for (int i = 0; i < n; ++i) cout << v[i] << ' ';
            cout << '\n';
        }
    }
};
