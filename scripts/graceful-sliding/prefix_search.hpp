// Classify slide components of all completions of a word on m+1 names.
// Each name represents a connected component of the fixed forest.
// A Search object handles one fixed label interval [0,n] throughout.
#pragma once

#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <future>
#include <iostream>
#include <limits>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>

using U64 = std::uint64_t;
using Mask = std::uint32_t;
constexpr int Limit = 24;
constexpr Mask bit(int x) {
    return Mask(1) << x;
}

struct Word {
    // Each component is named by its least label. Unused bytes are zero.
    unsigned char s[Limit]{};

    bool valid(int p, int m) const { return s[p] != s[p + m]; }
    Mask pair(int p, int m) const { return bit(s[p]) | bit(s[p + m]); }

    Word merge(int p, int m) const {
        int x = s[p], y = s[p + m];
        if (x > y) std::swap(x, y);
        Word next;
        for (int i = 0; i < Limit; ++i) next.s[i] = s[i] == y ? x : s[i];
        return next;
    }

    // Only the cache address. Every hit compares the whole word.
    U64 hash() const {
        U64 a[3];
        static_assert(sizeof(a) == sizeof(s));
        std::memcpy(a, s, sizeof(a));
        U64 h = a[0] * 0x9e3779b97f4a7c15ULL + a[1] * 0x94d049bb133111ebULL +
                a[2] * 0x517cc1b727220a95ULL;
        h = (h ^ (h >> 30)) * 0xbf58476d1ce4e5b9ULL;
        return h ^ (h >> 32);
    }

    bool operator==(const Word& w) const {
        return std::memcmp(s, w.s, Limit) == 0;
    }
};

struct Classes {
    std::vector<int> parent;
    int count = 0;

    int add(int n) {
        int start = parent.size();
        if (n > std::numeric_limits<int>::max() - start)
            throw std::length_error("too many classes");
        parent.resize(start + n);
        std::iota(parent.begin() + start, parent.end(), start);
        count += n;
        return start;
    }

    int root(int x) {
        while (x != parent[x]) {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        return x;
    }

    void join(int a, int b) {
        a = root(a);
        b = root(b);
        if (a != b) {
            --count;
            parent[a] = b;
        }
    }
};

// A null pointer is the constant classifier, with one component. A split
// word needs to classify any valid completion supplied by its parent.
struct Split;
using Result = std::shared_ptr<const Split>;
struct Branch {
    Result child;
    std::vector<int> to_parent;
};
struct Split {
    int count;
    // A negative value encodes a constant answer i as -1-i. Otherwise
    // use the indicated branch, reading the next lower length.
    // Indexed by physical position, or by a pair of vertices on at most
    // eight vertices in the compact calculation.
    int at[28]{};
    std::vector<Branch> branches;
};

int size(const Result& r) {
    return r ? r->count : 1;
}

// One side of a common-completion search. 'image' maps component numbers
// here to the union-find indices in the word where this search began.
struct Side {
    const Split* split;
    const int* image;
    int count() const { return split ? split->count : 1; }

    bool all_in(Classes& c, int r) const {
        for (int i = 0; i < count(); ++i)
            if (c.root(image[i]) != r) return false;
        return true;
    }

    Side follow(int p, std::vector<int>& scratch) const {
        if (!split) return *this;
        int i = split->at[p];
        if (i < 0) return {nullptr, image + (-1 - i)};
        const auto& b = split->branches[i];
        if (scratch.size() < b.to_parent.size())
            scratch.resize(b.to_parent.size());
        for (int j = 0; j < int(b.to_parent.size()); ++j)
            scratch[j] = image[b.to_parent[j]];
        return {b.child.get(), scratch.data()};
    }
};

struct Stats {
    U64 solved = 0, split = 0;
    int largest = 1;

    void include(Stats other) {
        solved += other.solved;
        split += other.split;
        largest = std::max(largest, other.largest);
    }
};

// Abstract graphs on at most eight vertices. Number ij, i<j, by
// j*(j-1)/2 + i. Loops are discarded. The vertices are ordered by
// the least original label in each block.
constexpr int Cutoff = 7;
constexpr int Pairs = (Cutoff + 1) * Cutoff / 2;
using Byte = unsigned char;

int first(Mask x) {
    return __builtin_ctz(x);
}
struct Index {
    int id[Limit][Limit]{}, end[Pairs][2]{};
    // image[e][f] is the index of f after contracting e, for f != e.
    // The table takes unions of images in groups of 11 bits.
    int image[Pairs][Pairs]{};
    static constexpr int Width = 11;
    Mask table[Pairs][3][1 << Width]{};
    // At two lengths there are three vertices on either side. The
    // only split has the same two available joins at both lengths.
    // Its two components are indexed by the smaller and larger join
    // at length two. Otherwise either index names the one component.
    // Bit 2i+j records a common completion with indices i and j.
    Byte meet2[6][6][64][64]{};

    Index() {
        int p = 0;
        for (int j = 1; j <= Cutoff; ++j)
            for (int i = 0; i < j; ++i) {
                end[p][0] = i;
                end[p][1] = j;
                id[i][j] = id[j][i] = p++;
            }
        for (int e = 0; e < Pairs; ++e) {
            auto rename = [&](int a) {
                return a == end[e][1] ? end[e][0] : a - int(a > end[e][1]);
            };
            for (int f = 0; f < Pairs; ++f)
                image[e][f] = id[rename(end[f][0])][rename(end[f][1])];
            for (int h = 0; h < 3; ++h) {
                for (Mask z = 1; z < bit(Width); ++z) {
                    int f = h * Width + first(z);
                    table[e][h][z] = table[e][h][z & (z - 1)];
                    if (f != e && f < Pairs) table[e][h][z] |= bit(image[e][f]);
                }
            }
        }
        for (int e = 0; e < 6; ++e)
            for (int f = 0; f < 6; ++f)
                for (Mask r = 0; r < 64; ++r)
                    for (Mask s = 0; s < 64; ++s) {
                        if (e == f) continue;
                        // r holds the choices of length 1 and s those
                        // of length 2. After contracting g of length 2
                        // choose a nonloop unit join avoiding both e,f.
                        for (Mask z = s & ~(bit(e) | bit(f)); z; z &= z - 1) {
                            int g = first(z);
                            Mask avoid = bit(image[g][e]) | bit(image[g][f]);
                            if (table[g][0][r] & ~avoid) {
                                // A split side has two components with
                                // indices given by its two length-2 joins.
                                int i = first(table[e][0][s]) != image[e][g];
                                int j = first(table[f][0][s]) != image[f][g];
                                meet2[e][f][r][s] |= bit(2 * i + j);
                            }
                        }
                    }
    }
    template <int M> Mask collapse(int e, Mask z) const {
        const auto& t = table[e];
        Mask out = t[0][z & (bit(Width) - 1)];
        if constexpr (M >= 5) out |= t[1][(z >> Width) & (bit(Width) - 1)];
        if constexpr (M >= 7) out |= t[2][z >> (2 * Width)];
        return out;
    }
};
const Index ix;

// Rows are bit sets of joins, one per remaining length. Position
// multiplicities disappear exactly as in the word recursion.
struct Graph {
    Mask rows[Cutoff]{};
    int ids[Limit]{};
    void init(Word w, int n, int k, Mask banned = 0, bool both = false) {
        int j = 0;
        for (int i = 0; i <= n; ++i)
            if (w.s[i] == i) ids[i] = j++;
        for (int d = 1; d <= k; ++d) {
            Mask z = 0;
            for (int i = (banned >> d) & 1;
                 i + d <= n - (both && (banned & bit(d))); ++i) {
                int a = w.s[i], b = w.s[i + d];
                if (a != b) z |= bit(ix.id[ids[a]][ids[b]]);
            }
            rows[d - 1] = z;
        }
    }
    int pair(Word w, int p, int m) const {
        return ix.id[ids[w.s[p]]][ids[w.s[p + m]]];
    }
};
template <int M> struct Layer {
    struct Entry {
        Mask graph[M]{};
        Result result;
    };
    std::vector<Entry> cache;
    explicit Layer(int bits) : cache(U64(1) << bits) {}
    Entry& locate(const Mask* v) {
        if constexpr (M == 2) return cache[v[0] | (v[1] << 3)];
        if constexpr (M == 3) return cache[v[0] | (v[1] << 6) | (v[2] << 12)];
        U64 h = 0;
        constexpr U64 mix[] = {
            0x9e3779b97f4a7c15ULL, 0x94d049bb133111ebULL, 0x517cc1b727220a95ULL,
            0xd3953e5474428657ULL, 0x5851f42d4c957f2dULL, 0x6a09e667f3bcc909ULL,
            0xa4093822299f31d1ULL,
        };
        for (int i = 0; i < M; i++) h += mix[i] * v[i];
        h = (h ^ (h >> 30)) * 0xbf58476d1ce4e5b9ULL;
        return cache[(h ^ (h >> 32)) & (cache.size() - 1)];
    }
};

struct Search {
    int n; // Labels run from 0 through n.
    struct Entry {
        Word word;
        Result result;
    };
    std::vector<Entry> cache;
    // Banned lengths must have positive lower endpoint. Only the bans
    // on remaining lengths matter. Small graphs encode them in the rows.
    // In the two-ended test the same lengths also avoid n. This flag
    // is fixed for the entire lifetime of a search.
    bool both = false;
    Mask banned = 0;
    std::vector<Mask> saved_bans;
    int lo(int d) const { return (banned >> d) & 1; }
    int hi(int d) const { return n - d - (both && lo(d)); }
    Stats stats;
    U64 last_report = 0;
    int job = 0;
    Classes work[Limit];
    std::vector<int> identity, left[Limit], right[Limit];

    std::tuple<Layer<2>, Layer<3>, Layer<4>, Layer<5>, Layer<6>, Layer<7>>
        layers;

    bool compact;
    Search(int n, int bits, bool compact)
        : n(n), cache(U64(1) << bits),
          layers(compact ? 6 : 0, compact ? 18 : 0, compact ? bits : 0,
                 compact ? bits : 0, compact ? bits - 1 : 0,
                 compact ? bits - 2 : 0),
          compact(compact) {}

    // Common completions with D shorter lengths unassigned. At D=3
    // inline the two-position lookup, avoiding temporary images.
    template <int D>
    void joint(Classes& c, int p, int q, const Mask* w, Side a, Side b) {
        int r = c.root(a.image[0]);
        if (a.all_in(c, r) && b.all_in(c, r)) return;
        if (p == q) {
            if (a.split && b.split && a.count() != b.count())
                throw std::logic_error("component count mismatch");
            for (int i = 0; i < std::max(a.count(), b.count()); ++i)
                c.join(a.image[a.split ? i : 0], b.image[b.split ? i : 0]);
            return;
        }
        if constexpr (D == 1) {
            if (w[0] & ~(bit(p) | bit(q))) c.join(a.image[0], b.image[0]);
        } else if constexpr (D == 2) {
            Mask edges = ix.meet2[p][q][w[0]][w[1]];
            for (; edges; edges &= edges - 1) {
                int i = first(edges);
                c.join(a.image[a.split ? i >> 1 : 0],
                       b.image[b.split ? i & 1 : 0]);
            }
        } else if constexpr (D == 3) {
            auto get = [](Side s, int i, int second) {
                if (!s.split) return s.image[0];
                int id = s.split->at[i];
                if (id < 0) return s.image[-1 - id];
                auto& branch = s.split->branches[id];
                return s.image[branch.to_parent[second]];
            };
            for (Mask z = w[2] & ~(bit(p) | bit(q)); z; z &= z - 1) {
                int i = first(z);
                int e = ix.image[i][p], f = ix.image[i][q];
                int x = ix.image[p][i], y = ix.image[q][i];
                Mask R = ix.collapse<4>(i, w[0]), S = ix.collapse<4>(i, w[1]);
                // In the parallel case the two sides have identical
                // projected graphs, hence equal component numbers.
                Mask pairs = e == f ? 9u : ix.meet2[e][f][R][S];
                if (!pairs) continue;
                do {
                    int t = first(pairs);
                    c.join(get(a, x, t >> 1), get(b, y, t & 1));
                    pairs &= pairs - 1;
                } while (pairs);
                r = c.root(a.image[0]);
                if (a.all_in(c, r) && b.all_in(c, r)) break;
            }
        } else {
            for (Mask z = w[D - 1] & ~(bit(p) | bit(q)); z; z &= z - 1) {
                int i = first(z);
                Mask next[D - 1];
                for (int j = 0; j < D - 1; ++j)
                    next[j] = ix.collapse<D + 1>(i, w[j]);
                joint<D - 1>(c, ix.image[i][p], ix.image[i][q], next,
                             a.follow(ix.image[p][i], left[D]),
                             b.follow(ix.image[q][i], right[D]));
                r = c.root(a.image[0]);
                if (a.all_in(c, r) && b.all_in(c, r)) break;
            }
        }
    }

    template <int M> Result mini(const Mask* w) {
        if constexpr (M == 1)
            return {};
        else {
            // Recursion always decreases M, so no call below can
            // evict a result at this level while it is being built.
            auto& grid = std::get<Layer<M>>(layers);
            auto& cell = grid.locate(w);
            if (!std::memcmp(w, cell.graph, sizeof(cell.graph)))
                return cell.result;
            std::memcpy(cell.graph, w, sizeof(cell.graph));
            ++stats.solved;
            constexpr int kMax = M * (M + 1) / 2;
            int pos[kMax], k = 0;
            // A spanning forest in edge order followed by the rest.
            Mask basis = 0;
            int part[M + 1];
            for (int i = 0; i <= M; ++i) part[i] = i;
            for (Mask z = w[M - 1]; z; z &= z - 1) {
                int i = first(z);
                int x = part[ix.end[i][0]], y = part[ix.end[i][1]];
                if (x == y) continue;
                for (int j = 0; j <= M; ++j)
                    if (part[j] == y) part[j] = x;
                basis |= bit(i);
            }
            for (Mask z = basis; z; z &= z - 1) pos[k++] = first(z);
            int t = k;
            for (Mask z = w[M - 1] & ~basis; z; z &= z - 1) pos[t++] = first(z);
            if (!k) throw std::logic_error("no completion");
            auto& c = work[M];
            c.count = 0;
            c.parent.clear();
            int base[kMax];
            Result kids[kMax];
            for (int i = 0; i < t; ++i) {
                int p = pos[i];
                Mask next[M - 1];
                for (int j = 0; j < M - 1; ++j)
                    next[j] = ix.collapse<M>(p, w[j]);
                kids[i] = mini<M - 1>(next);
                base[i] = c.add(size(kids[i]));
                if (identity.size() < c.parent.size()) {
                    identity.resize(c.parent.size());
                    std::iota(identity.begin(), identity.end(), 0);
                }
                Side a{kids[i].get(), identity.data() + base[i]};
                for (int j = 0; j < i && c.count > 1; ++j) {
                    Side b{kids[j].get(), identity.data() + base[j]};
                    joint<M - 1>(c, p, pos[j], w, a, b);
                }
                if (i + 1 >= k && c.count == 1) {
                    cell.result.reset();
                    return {};
                }
            }
            ++stats.split;
            stats.largest = std::max(stats.largest, c.count);
            auto s = std::make_shared<Split>();
            std::vector<int> name(c.parent.size(), -1);
            int id = 0;
            for (int i = 0; i < t; ++i) {
                int x = 0;
                bool constant = true;
                for (int j = 0; j < size(kids[i]); ++j) {
                    int& v = name[c.root(base[i] + j)];
                    if (v < 0) v = id++;
                    if (!j)
                        x = v;
                    else
                        constant &= x == v;
                }
                if (constant)
                    s->at[pos[i]] = -1 - x;
                else {
                    s->at[pos[i]] = s->branches.size();
                    std::vector<int> v(size(kids[i]));
                    for (int j = 0; j < size(kids[i]); ++j)
                        v[j] = name[c.root(base[i] + j)];
                    s->branches.push_back({std::move(kids[i]), std::move(v)});
                }
            }
            if (id != c.count) throw std::logic_error("lost a class");
            s->count = id;
            return cell.result = s;
        }
    }
    Result small(Word w, int m) {
        Graph g;
        g.init(w, n, m, banned, both);
        switch (m) {
        case 2:
            return mini<2>(g.rows);
        case 3:
            return mini<3>(g.rows);
        case 4:
            return mini<4>(g.rows);
        case 5:
            return mini<5>(g.rows);
        case 6:
            return mini<6>(g.rows);
        case 7:
            return mini<7>(g.rows);
        default:
            throw std::logic_error("bad rank");
        }
    }

    // Try positions p and q of length m with identical shorter edges.
    // w includes the shorter edges already chosen but neither p nor q.
    // A position at length d must be valid on both sides.
    void meet(Classes& c, int p, int q, int m, Word w, int d, Side a, Side b) {
        int r = c.root(a.image[0]);
        if (a.all_in(c, r) && b.all_in(c, r)) return;
        Mask e = w.pair(p, m), f = w.pair(q, m);
        if (e == f) {
            // The words after merging are identical. Either classifier
            // may have been collapsed if its image is constant.
            if (a.split && b.split && a.count() != b.count())
                throw std::logic_error("different counts for identical words");
            for (int i = 0; i < std::max(a.count(), b.count()); ++i)
                c.join(a.image[a.split ? i : 0], b.image[b.split ? i : 0]);
            return;
        }
        if (compact && d <= 6) {
            Graph g;
            g.init(w, n, d, banned, both);
            int x = g.pair(w, p, m), y = g.pair(w, q, m);
            switch (d) {
            case 1:
                joint<1>(c, x, y, g.rows, a, b);
                break;
            case 2:
                joint<2>(c, x, y, g.rows, a, b);
                break;
            case 3:
                joint<3>(c, x, y, g.rows, a, b);
                break;
            case 4:
                joint<4>(c, x, y, g.rows, a, b);
                break;
            case 5:
                joint<5>(c, x, y, g.rows, a, b);
                break;
            case 6:
                joint<6>(c, x, y, g.rows, a, b);
                break;
            default:
                throw std::logic_error("bad depth");
            }
            return;
        }
        if (d == 1) {
            // On three symbols the unit must join the two unshared ends.
            for (int i = lo(1); i <= hi(1); ++i) {
                if (w.pair(i, 1) == (e ^ f)) {
                    c.join(a.image[0], b.image[0]);
                    return;
                }
            }
            return;
        }
        Graph g1, g2;
        Word w1, w2;
        // At the transition to the small graphs the two contracted
        // words can give the same position different pair numbers.
        if (compact && d == 7) {
            w1 = w.merge(p, m);
            w2 = w.merge(q, m);
            g1.init(w1, n, 0);
            g2.init(w2, n, 0);
        }
        Mask seen[Limit]{};
        for (int i = lo(d); i <= hi(d); ++i) {
            int x = w.s[i], y = w.s[i + d];
            if (x == y || (seen[x] & bit(y))) continue;
            Mask edge = bit(x) | bit(y);
            if (edge == e || edge == f) continue;
            seen[x] |= bit(y);
            seen[y] |= bit(x);
            meet(c, p, q, m, w.merge(i, d), d - 1,
                 a.follow(compact && d == 7 ? g1.pair(w1, i, d) : i, left[d]),
                 b.follow(compact && d == 7 ? g2.pair(w2, i, d) : i, right[d]));
            r = c.root(a.image[0]);
            if (a.all_in(c, r) && b.all_in(c, r)) return;
        }
    }

    // The same word always gets the same numbering. Use the first
    // occurrence in branch order, then in child component order.
    Result classify(Word w, int m, Classes& c, int k, const int* positions,
                    const int* base, Result* child) {
        ++stats.split;
        stats.largest = std::max(stats.largest, c.count);
        auto s = std::make_shared<Split>();
        std::vector<int> name(c.parent.size(), -1);
        int next = 0;
        for (int i = 0; i < k; ++i) {
            std::vector<int> map;
            bool constant = true;
            for (int j = 0; j < size(child[i]); ++j) {
                int& id = name[c.root(base[i] + j)];
                if (id < 0) id = next++;
                map.push_back(id);
                if (id != map[0]) constant = false;
            }
            int value = -1 - map[0];
            if (!constant) {
                value = s->branches.size();
                s->branches.push_back({std::move(child[i]), std::move(map)});
            }
            Mask edge = w.pair(positions[i], m);
            for (int p = lo(m); p <= hi(m); ++p)
                if (w.pair(p, m) == edge) s->at[p] = value;
        }
        if (next != c.count) throw std::logic_error("missed a component");
        s->count = next;
        return s;
    }

    // Try a spanning forest of the length-m joins first. Every completion
    // can move its m-edge to this forest, across the same cut. If the
    // chosen branches do not connect, include every remaining join.
    Result compute(Word w, int m, const Result* supplied = nullptr) {
        Mask seen[Limit]{};
        int positions[Limit], extra[Limit], k = 0, t = 0;
        Word forest = w;
        for (int pass = 0; pass < 2; ++pass) {
            for (int p = lo(m); p <= hi(m); ++p) {
                int x = w.s[p], y = w.s[p + m];
                if (x == y || (seen[x] & bit(y))) continue;
                if (int(x != 0 && y != 0) != pass) continue;
                seen[x] |= bit(y);
                seen[y] |= bit(x);
                if (forest.valid(p, m)) {
                    positions[k++] = p;
                    forest = forest.merge(p, m);
                } else
                    extra[t++] = p;
            }
        }
        if (!k) throw std::logic_error("no choice of longest free edge");
        std::copy_n(extra, t, positions + k);

        Result child[Limit];
        int base[Limit];
        Classes& c = work[m];
        c.count = 0;
        c.parent.clear();
        for (int i = 0; i < k + t; ++i) {
            int p = positions[i];
            child[i] = supplied ? supplied[p] : solve(w.merge(p, m), m - 1);
            base[i] = c.add(size(child[i]));
            if (identity.size() < c.parent.size()) {
                identity.resize(c.parent.size());
                std::iota(identity.begin(), identity.end(), 0);
            }
            Side a{child[i].get(), identity.data() + base[i]};
            for (int j = 0; j < i && c.count > 1; ++j) {
                Side b{child[j].get(), identity.data() + base[j]};
                meet(c, p, positions[j], m, w, m - 1, a, b);
            }
            if (i + 1 >= k && c.count == 1) return nullptr;
        }
        return classify(w, m, c, k + t, positions, base, child);
    }

    Result solve(Word w, int m) {
        if (m == 1) return nullptr;
        if (compact && m <= 7) return small(w, m);
        Mask key = banned & (bit(m + 1) - 1);
        auto i = (w.hash() ^ (key * 0x9e3779b9u)) & (cache.size() - 1);
        auto& entry = cache[i];
        if (w == entry.word && (saved_bans.empty() || saved_bans[i] == key))
            return entry.result;
        ++stats.solved;
        if ((stats.solved >> 26) != last_report) {
            last_report = stats.solved >> 26;
            std::fprintf(
                stderr, "job %d, %llu million cache misses\n", job,
                static_cast<unsigned long long>(stats.solved / 1'000'000));
        }
        Result answer = compute(w, m);
        entry = {w, answer};
        if (!saved_bans.empty()) saved_bans[i] = key;
        return answer;
    }

    // Compute unique words two levels below this one in batches.
    Result queue(Word w, int bits, int workers) {
        int m = n - 2;
        std::vector<Word> words;
        int slot[3][4]{};
        for (int i = 0; i < 3; ++i) {
            if (!w.valid(i, m)) throw std::logic_error("loop in first layer");
            Word v = w.merge(i, m);
            for (int j = 0; j < 4; ++j)
                if (v.valid(j, m - 1)) {
                    Word u = v.merge(j, m - 1);
                    auto it = std::find(words.begin(), words.end(), u);
                    slot[i][j] = int(it - words.begin());
                    if (it == words.end()) words.push_back(u);
                }
        }
        std::vector<Result> solved(words.size());
        std::vector<Stats> reports(words.size());
        std::atomic<unsigned> next{};
        std::vector<std::future<void>> jobs;
        for (int i = 0; i < workers; ++i)
            jobs.push_back(std::async(std::launch::async, [&] {
                while (true) {
                    unsigned j = next.fetch_add(1);
                    if (j >= words.size()) return;
                    Search s(n, bits, compact);
                    s.job = j;
                    std::fprintf(stderr, "job %u starting (%u in total)\n", j,
                                 unsigned(words.size()));
                    solved[j] = s.solve(words[j], m - 2);
                    reports[j] = s.stats;
                    std::fprintf(
                        stderr,
                        "job %u finished, %d component(s), %llu misses, "
                        "%llu split, largest %d\n",
                        j, size(solved[j]),
                        static_cast<unsigned long long>(s.stats.solved),
                        static_cast<unsigned long long>(s.stats.split),
                        s.stats.largest);
                }
            }));
        for (auto& job : jobs) job.get();
        for (auto& counts : reports) stats.include(counts);
        Result top[3];
        for (int i = 0; i < 3; ++i) {
            Result children[4];
            Word v = w.merge(i, m);
            for (int j = 0; j < 4; ++j)
                if (v.valid(j, m - 1)) children[j] = solved[slot[i][j]];
            ++stats.solved;
            top[i] = compute(v, m - 1, children);
        }
        ++stats.solved;
        return compute(w, m, top);
    }

    // Hold e_(n-1) at 0. The three choices of e_(n-2) can be processed
    // independently. Combining them still uses all m-edge slides.
    Result check(Word w, bool parallel, int bits) {
        if (!parallel) return solve(w, n - 2);
        int m = n - 2;
        using Task = std::pair<Result, Stats>;
        std::future<Task> tasks[3];
        for (int i = 0; i < 3; ++i) {
            if (!w.valid(i, m)) throw std::logic_error("unexpected loop");
            tasks[i] = std::async(std::launch::async, [=, this] {
                Search sub(n, bits, compact);
                sub.job = i;
                Result r = sub.solve(w.merge(i, m), m - 1);
                return Task{r, sub.stats};
            });
        }
        Result child[3];
        for (int i = 0; i < 3; ++i) {
            auto [r, counts] = tasks[i].get();
            child[i] = r;
            stats.include(counts);
        }
        ++stats.solved;
        return compute(w, m, child);
    }
};
