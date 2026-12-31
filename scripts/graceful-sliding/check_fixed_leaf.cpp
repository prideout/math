// Check the fixed leaf reduction of workbook/graceful-sliding/unit-edge.md.
// clang++ -O3 -std=c++20 check_fixed_leaf.cpp -o /tmp/leaf
// /tmp/leaf 12

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Key = std::uint64_t;
using Index = std::uint32_t;
using Mask = std::uint16_t;
using Word = std::array<Mask, 16>;

Mask bit(int i) { return Mask(1u << i); }

struct Classes {
    std::vector<Index> parent;
    Index count = 0;

    Index add() {
        Index i = parent.size();
        parent.push_back(i);
        ++count;
        return i;
    }

    Index root(Index i) {
        while (parent[i] != i) {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        return i;
    }

    void join(Index i, Index j) {
        i = root(i);
        j = root(j);
        if (i == j) return;
        parent[std::max(i, j)] = std::min(i, j);
        --count;
    }
};

// The index of a forest is its zero-based rank in a bit vector.
// Insert in increasing order, so that no prior rank changes.
struct Dictionary {
    std::vector<Key> bits;
    std::vector<Index> offset;

    void init(Index size) {
        bits.resize((size + 63) / 64);
        offset.resize(bits.size());
    }

    void insert(Index code, Index i) {
        Index j = code / 64;
        if (!bits[j]) offset[j] = i;
        bits[j] |= Key(1) << (code % 64);
    }

    // Return index plus one, or zero when absent.
    Index get(Index code) const {
        Index j = code / 64;
        Key x = Key(1) << (code % 64);
        if (!(bits[j] & x)) return 0;
        return offset[j] + std::popcount(bits[j] & (x - 1)) + 1;
    }
};

struct Results {
    Key trees = 0;
    Key groups = 0;
    Key indirect = 0;
    int depth = 0;
};

struct Check {
    int n, b;
    Word initial{};
    Mask allowed;
    std::vector<int> starts[16];
    Index stride[16]{};
    Index digit[16][16]{};
    Classes classes;
    Dictionary dict;
    std::vector<Mask> choices;
    Key trees = 0;

    Check(int high, int leaf) : n(high), b(leaf) {
        Index size = 1;
        for (int i = 0; i <= n; ++i) initial[i] = bit(i);
        allowed = Mask((1u << (n + 1)) - 1) ^ bit(b);
        for (int d = 2; d <= n; ++d) {
            stride[d] = size;
            for (int x = 0; x + d <= n; ++x) {
                if (x == b || x + d == b) continue;
                digit[d][x] = starts[d].size();
                starts[d].push_back(x);
            }
            if (d > 2) size *= starts[d].size();
        }
        dict.init(size);
    }

    static void merge(Word& w, int i, int j) {
        Mask both = w[i] | w[j];
        for (Mask t = both; t; t &= t - 1) w[std::countr_zero(t)] = both;
    }

    Mask crossing(Mask side, int d) const {
        return (side ^ (side >> d)) & allowed & (allowed >> d);
    }

    // Enumerate forests avoiding b in descending length order. In layer
    // 1 all completions by length 2 form a clique. Join two cliques if
    // their forests differ in one edge and have a common completion.
    void visit(Word w, int d, Index code, Word digits) {
        if (d > 2) {
            for (Index j = 0; j < starts[d].size(); ++j) {
                int x = starts[d][j];
                if (w[x] == w[x + d]) continue;
                Word next = w;
                merge(next, x, x + d);
                digits[d] = j;
                visit(next, d - 1, code + j * stride[d], digits);
            }
            return;
        }
        Mask positions = crossing(w[0], 2);
        if (!positions) return;
        Index i = classes.add();
        dict.insert(code, i);
        choices.push_back(positions);
        trees += std::popcount(positions);
        for (int k = 3; k < n; ++k) {
            // For each completing position join all alternatives to
            // the first one, which is enough to connect the clique.
            Mask left = positions;
            Index start = code - digits[k] * stride[k];
            for (Index x = start; x < code && left; x += stride[k]) {
                Index j = dict.get(x);
                if (j && (choices[j - 1] & left)) {
                    classes.join(i, j - 1);
                    left &= ~choices[j - 1];
                }
            }
        }
    }

    // For short trips through layer k, record each position as a
    // four-bit field. Omitted positions are fixed within a search.
    static Key field(int d, int p) { return Key(p) << (4 * (d - 1)); }

    Key unpack(Index code) const {
        Key key = 0;
        for (int d = n; d > 2; --d) {
            key |= field(d, starts[d][code / stride[d]]);
            code %= stride[d];
        }
        return key;
    }

    Index index(Key tree) const {
        Index code = 0;
        for (int d = n; d > 2; --d)
            code += stride[d] * digit[d][(tree >> (4 * (d - 1))) & 15];
        Index i = dict.get(code);
        if (!i || !(choices[i - 1] & bit((tree >> 4) & 15)))
            throw std::logic_error("unit-leaf tree not found");
        return i - 1;
    }

    // A nonzero return value is the side of 0 in the forest missing
    // 1 and k. Return zero if these positions would form a cycle.
    Mask cut(Key key, int k) const {
        Word w = initial;
        for (int d = n; d >= 2; --d) {
            if (d == k) continue;
            int x = (key >> (4 * (d - 1))) & 15;
            if (w[x] == w[x + d]) return 0;
            merge(w, x, x + d);
        }
        return w[0];
    }

    bool open(Mask side, int k) const {
        Mask ports = 0;
        for (int x : {b - 1, b + 1, b - k, b + k})
            if (0 <= x && x <= n) ports |= bit(x);
        return (ports & side) && (ports & ~side);
    }

    // One vertex of the search is a forest missing lengths 1 and k,
    // together with the mask of all unit completions avoiding b.
    // Its unit completions form a clique. An exchange to or from layer
    // 1 requires the ports at b to meet both sides of the forest.
    bool connect(Index group, const std::vector<Key>& starts_here,
                 int k, int depth) {
        std::unordered_set<Key> seen;
        std::vector<std::pair<Key, Mask>> todo;
        for (Key tree : starts_here) {
            Key key = tree & ~field(k, 15);
            Mask side = cut(key, k);
            if (open(side, k) && seen.insert(key).second)
                todo.emplace_back(key, crossing(side, 1));
        }
        while (!todo.empty() && depth-- > 0) {
            std::vector<std::pair<Key, Mask>> next;
            for (auto [key, units] : todo) {
                for (int d = 2; d < n; ++d) {
                    if (d == k) continue;
                    Key base = key & ~field(d, 15);
                    for (int p : starts[d]) {
                        Key child = base | field(d, p);
                        if (seen.count(child)) continue;
                        Mask side = cut(child, k);
                        Mask mask = crossing(side, 1);
                        if (!(mask & units)) continue;
                        seen.insert(child);
                        Mask options = crossing(side, k);
                        if (options && open(side, k)) {
                            Key t = child | field(k, std::countr_zero(options));
                            Index j = index(t);
                            if (classes.root(j) != classes.root(group)) {
                                classes.join(j, group);
                                return true;
                            }
                        }
                        if (depth) next.emplace_back(child, mask);
                    }
                }
            }
            todo.swap(next);
        }
        return false;
    }

    void run(Results& out) {
        visit(initial, n, 0, {});
        int copies = 2 * b == n ? 1 : 2;
        out.groups += copies * classes.count;
        out.trees += copies * 2 * trees;
        if (classes.count == 1) return;
        if (!classes.count) throw std::logic_error("empty layer");

        // Every connection has an endpoint outside the largest initial
        // component unless both ends are in that same component.
        std::map<Index, Key> sizes;
        for (Index i = 0; i < choices.size(); ++i)
            sizes[classes.root(i)] += std::popcount(choices[i]);
        Index main = 0;
        for (auto [i, x] : sizes) if (x > sizes.at(main)) main = i;
        std::map<Index, std::vector<Key>> seeds;
        Index i = 0;
        for (Index j = 0; j < dict.bits.size(); ++j) {
            for (Key t = dict.bits[j]; t; t &= t - 1, ++i) {
                Index g = classes.root(i);
                if (g == main) continue;
                Key key = unpack(64 * j + std::countr_zero(t));
                for (Mask a = choices[i]; a; a &= a - 1)
                    seeds[g].push_back(key | field(2, std::countr_zero(a)));
            }
        }
        if (i != choices.size()) throw std::logic_error("bad dictionary");

        for (int h = 1; h <= 2 && classes.count > 1; ++h) {
            for (const auto& [g, starts_here] : seeds) {
                for (int k = 2; k <= n - b && classes.count > 1; ++k) {
                    while (classes.count > 1 && connect(g, starts_here, k, h)) {
                        out.depth = std::max(out.depth, h);
                        if (h > 1) out.indirect += copies;
                    }
                }
            }
        }
        if (classes.count != 1) {
            std::cerr << "N=" << n << " b=" << b
                      << " remaining=" << classes.count << '\n';
            throw std::logic_error("fixed leaf check failed");
        }
    }
};

int main(int argc, char** argv) {
    int limit = argc == 2 ? std::stoi(argv[1]) : 12;
    if (argc > 2 || limit < 4 || limit > 16) {
        std::cerr << "usage: check_fixed_leaf [max_vertices in 4..16]\n";
        return 2;
    }
    std::cout << "vertices unit_leaf_trees initial_components indirect depth\n";
    for (int vertices = 4; vertices <= limit; ++vertices) {
        Results counts;
        int n = vertices - 1;
        for (int b = 1; 2 * b <= n; ++b) {
            Check(n, b).run(counts);
        }
        std::cout << vertices << ' ' << counts.trees << ' ' << counts.groups
                  << ' ' << counts.indirect << ' ' << counts.depth << std::endl;
    }
}
