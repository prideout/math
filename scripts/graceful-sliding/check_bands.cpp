// Finite tests for paths staying in a band of edge midpoints.
// clang++ -O3 -std=c++20 check_bands.cpp -o /tmp/bands
// for h in 3 4 5; do /tmp/bands $h; done
#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <utility>
#include <vector>
#include <unordered_set>
#include <queue>

using Word = std::string;
using Mask = unsigned;
using State = std::pair<int, Word>;

int lo(int i, int width) {
    return std::max(0, (i - width + 1) / 2);
}

int hi(int i, int width) {
    return i - lo(i, width);
}

Word canonical(Word w) {
    int next = 0;
    int name[64] = {};
    for (char& c : w) {
        int& k = name[int(c)];
        if (!k) k = ++next;
        c = char(k - 1);
    }
    return w;
}

Mask symbols(const Word& w, int first) {
    Mask s = 0;
    for (int j = first; j < int(w.size()); ++j) s |= 1u << w[j];
    return s;
}

struct Frontier {
    int h, H, width;
    std::vector<State> list;
    std::vector<Mask> marks;
    std::vector<std::array<size_t, 32>> to;

    // The two letters at depth x stand for x and N-x.
    explicit Frontier(int input) : h(input), H(h + 1), width(h == 5 ? 7 : H) {
        std::map<State, size_t> index;
        auto add = [&](int i, Word w) {
            State s{i, canonical(w)};
            auto [it, inserted] = index.emplace(s, list.size());
            if (inserted) list.push_back(s);
            return it->second;
        };
        add(0, Word{0, 1});
        for (size_t j = 0; j < list.size(); ++j) {
            auto [i, w] = list[j];
            int b = lo(i, H), e = hi(i, H);
            Mask mask = 0;
            to.emplace_back();
            for (int p = lo(i, h); p <= hi(i, h); ++p) {
                char x = w[2 * (p - b)], y = w[2 * (i - p - b) + 1];
                if (x == y) continue;
                Word v = w;
                std::replace(v.begin(), v.end(), x, y);
                int f = 2 * (lo(i + 1, h) - b);
                if (symbols(v, 0) != symbols(v, f)) continue;
                mask |= 1u << p;
                if (hi(i + 1, H) > e) v += Word{60, 61};
                v.erase(0, 2 * (lo(i + 1, H) - b));
                to[j][p] = add(i == H + 1 ? H : i + 1, v);
            }
            marks.push_back(mask);
        }
        // Reject positions that cannot even accommodate the next edge.
        auto initial = marks;
        for (size_t j = 0; j < list.size(); ++j) {
            for (Mask m = initial[j]; m; m &= m - 1) {
                int p = std::countr_zero(m);
                if (!initial[to[j][p]]) marks[j] ^= 1u << p;
            }
        }
    }
};

// Store positions giving the same unordered pair together. In a
// bridge, the first row records all their input positions as bits.
// In a base test we only need one bit, for membership in the input.
constexpr int Limit = 16;
// A digit is an offset in the widest interval for the row.
using Key = uint64_t;
struct Edge {
    int x, y;
    Mask input;
    Key pos = 0;
};
struct Row {
    std::array<Edge, Limit> edge{};
    int size = 0;
    void add(int x, int y, Mask input, Key z) {
        if (x == y) return;
        if (x > y) std::swap(x, y);
        for (int i = 0; i < size; ++i) {
            if (edge[i].x == x && edge[i].y == y) {
                edge[i].input |= input;
                if (input) edge[i].pos = z;
                return;
            }
        }
        assert(size < Limit);
        edge[size++] = Edge{x, y, input, z};
    }
};

struct Test {
    int d;
    std::array<Row, Limit> row{};
    bool bridge;
    Mask need;
    std::vector<Key> cover;
    // raw lists every position, with loops as placeholders for
    // positions using a forgotten vertex. Rows in 'row' may instead
    // be permuted and contracted and use only the narrower band H.
    std::array<Row, Limit> raw{};

    Test(const Frontier& f, int j, int length, bool restrict)
        : d(length), bridge(restrict), need(f.marks[j]) {
        auto [i, w] = f.list[j];
        int n = i + d, b = lo(i, f.H), e = hi(i, f.H);
        assert(n > 2 * e && d < Limit);
        if (restrict) assert(n % 2 == 0);
        // Labels outside [b,n-b] have already been forgotten.
        Word a(n - 2 * b + 1, 0);
        for (int x = b; x <= e; ++x) {
            a[x - b] = w[2 * (x - b)];
            a[n - x - b] = w[2 * (x - b) + 1];
        }
        for (int x = e + 1; x < n - e; ++x) a[x - b] = char(32 + x);
        a = canonical(a);
        assert(*std::max_element(a.begin(), a.end()) == d);
        for (int r = 0; r < d; ++r) {
            int l = i + r;
            int width = f.width;
            for (int p = lo(l, width); p <= hi(l, width); ++p) {
                if (std::min(p, l - p) < b) {
                    raw[r].size++;
                    continue;
                }
                Key x = Key(p - lo(l, width)) << (3 * r);
                bool input = lo(l, f.h) <= p && p <= hi(l, f.h);
                raw[r].edge[raw[r].size++] = {a[p - b], a[n - l + p - b],
                                              input ? 1u : 0u, x};
                if (p < lo(l, f.H) || p > hi(l, f.H)) continue;
                if (restrict && std::max(p, l - p) > n / 2) continue;
                Mask mark = bridge && !r ? 1u << p : 1u;
                row[r].add(a[p - b], a[n - l + p - b], input ? mark : 0, x);
            }
        }
    }

    // After all but two rows the forest has three components.
    // An edge between two of them has type equal to the xor of
    // their names. The three possible nonzero types are distinct.
    // Valid endings are pairs of nonloops with distinct types.
    using Parts = std::array<unsigned char, Limit>;
    using Bits = uint64_t;
    struct Entry {
        Bits ends;
        int parent;
        Mask marks;
        Key pos = 0;
    };
    std::vector<Entry> nodes;
    std::array<int, Limit> stride{}, digit{};
    int k, top;
    Bits inputEnds;

    int find(int u) {
        while (nodes[u].parent != u) {
            nodes[u].parent = nodes[nodes[u].parent].parent;
            u = nodes[u].parent;
        }
        return u;
    }

    // Join every previously processed neighbour with a common
    // two-row ending. The code gives the other positions in mixed
    // radix. Each code has at most two nodes.
    bool insert(int code, int slot, Mask marks, Bits ends) {
        int id = 2 * code + slot;
        nodes[id] = {ends, id, (ends & inputEnds) ? marks : 0};
        if (!bridge && nodes[id].marks) {
            int t = std::countr_zero(ends & inputEnds);
            for (int i = 0; i < k; ++i)
                nodes[id].pos |= row[i].edge[digit[i]].pos;
            if (k < d)
                nodes[id].pos |=
                    row[k].edge[t / 8].pos | row[k + 1].edge[t % 8].pos;
        }
        for (int i = 0; i < k; ++i) {
            for (int p = 1; p <= digit[i]; ++p) {
                int base = 2 * (code - p * stride[i]);
                for (int b = base; b < base + 2; ++b) {
                    if (!(nodes[b].ends & ends)) continue;
                    int u = find(b);
                    if (u == id) continue;
                    nodes[u].parent = id;
                    if (!bridge && nodes[u].marks) nodes[id].pos = nodes[u].pos;
                    nodes[id].marks |= nodes[u].marks;
                }
            }
        }
        return bridge && (nodes[id].marks & need) == need;
    }

    bool finish(int code, const Parts& parts, Mask marks) {
        if (k == d) return insert(code, 0, marks, 1);
        Mask left = 0, right = 0;
        Bits block[16] = {}, allowed = 0;
        for (int i = 0; i < row[k + 1].size; ++i) {
            auto e = row[k + 1].edge[i];
            int type = parts[e.x] ^ parts[e.y];
            if (type) {
                right |= 1u << type;
                allowed |= 1ull << i;
                block[type] |= 1ull << i;
            }
        }
        if (!right) return false;
        Bits ends = 0, first = 0;
        for (int i = 0; i < row[k].size; ++i) {
            auto e = row[k].edge[i];
            int type = parts[e.x] ^ parts[e.y];
            if (!type) continue;
            left |= 1u << type;
            Bits add = (allowed ^ block[type]) << (8 * i);
            ends |= add;
            if ((right & -right) == (1u << type)) first |= add;
        }
        if (!ends) return false;
        // There are two components exactly when both rows
        // offer the same two nonzero types.
        if (left == right && std::popcount(left) == 2)
            return insert(code, 0, marks, first) ||
                   insert(code, 1, marks, ends ^ first);
        return insert(code, 0, marks, ends);
    }

    bool enumerate(int r, int code, Parts parts, Mask marks) {
        if (r == k) return finish(code, parts, marks);
        for (int p = 0; p < row[r].size; ++p) {
            auto [x, y, input, position] = row[r].edge[p];
            int u = parts[x], v = parts[y];
            if (u == v) continue;
            Parts next = parts;
            for (int j = 0; j <= d; ++j)
                if (next[j] == v) next[j] = u;
            digit[r] = p;
            Mask m = marks && input ? (r == top ? input : marks) : 0;
            if (enumerate(r + 1, code + p * stride[r], next, m)) return true;
        }
        return false;
    }

    // Sort the rows so that the last two absorb large factors.
    // In a bridge the marked row must precede those two.
    bool run() {
        k = d < 3 ? d : d - 2;
        top = 0;
        inputEnds = 1;
        if (k < d) {
            std::stable_sort(
                row.begin() + (bridge ? 1 : 0), row.begin() + d,
                [](const Row& a, const Row& b) { return a.size < b.size; });
            if (bridge) {
                top = k - 1;
                std::rotate(row.begin(), row.begin() + 1, row.begin() + k);
            }
            inputEnds = 0;
            assert(row[k].size <= 8 && row[k + 1].size <= 8);
            for (int i = 0; i < row[k].size; ++i)
                for (int j = 0; j < row[k + 1].size; ++j)
                    if (row[k].edge[i].input && row[k + 1].edge[j].input)
                        inputEnds |= 1ull << (8 * i + j);
        }
        int size = 1;
        for (int i = k - 1; i >= 0; --i) {
            stride[i] = size;
            assert(size <= 50000000 / std::max(1, row[i].size));
            size *= row[i].size;
        }
        nodes.resize(2 * size);
        Parts parts{};
        for (int j = 0; j <= d; ++j) parts[j] = j;
        if (enumerate(0, 0, parts, 1)) return true;
        if (bridge) return false;
        for (int i = 0; i < 2 * size; ++i)
            if (nodes[i].parent == i && nodes[i].marks)
                cover.push_back(nodes[i].pos);
        return cover.size() <= 1;
    }
    // Confirm membership and acyclicity independently of the search,
    // also checking the transfer of position digits across states.
    bool valid(Key a, bool input) const {
        Parts parts{};
        for (int i = 0; i <= d; ++i) parts[i] = i;
        for (int i = 0; i < d; ++i) {
            int z = (a >> (3 * i)) & 7;
            if (z >= raw[i].size) return false;
            auto e = raw[i].edge[z];
            if (input && !e.input) return false;
            int from = parts[e.x], to = parts[e.y];
            if (from == to) return false;
            for (int j = 0; j <= d; ++j)
                if (parts[j] == from) parts[j] = to;
        }
        return true;
    }
    struct Part {
        Mask m[Limit]{};
    };
    // Given one representative for every surviving piece of the input,
    // connect as many of them as possible in the allowed graph.
    int hard = 0, work = 0;
    bool link(Key start, Key goal, Mask good) {
        if (start == goal) return true;
        std::unordered_set<Key> saved;
        std::priority_queue<std::pair<int, Key>> q;
        saved.insert(start);
        q.emplace(0, start);
        // The search order and budget only affect speed and whether
        // we can certify a merge. A failed attempt leaves both pieces.
        int left = 800;
        while (!q.empty() && left--) {
            Key a = q.top().second;
            q.pop();
            work++;
            // XOR of two path masks gives the path between those
            // vertices. Bit i tests a slide of row i.
            Part c;
            Mask path[Limit] = {};
            int out = 0;
            for (int i = 0; i <= d; i++) c.m[i] = 1u << i;
            for (int i = 0; i < d; i++) {
                int u = (a >> (3 * i)) & 7;
                assert(u < raw[i].size);
                auto e = raw[i].edge[u];
                out += !e.input;
                Mask U = c.m[e.x], V = c.m[e.y];
                assert(U != V);
                Mask m = path[e.x] ^ path[e.y] ^ (1u << i);
                for (Mask b = U; b; b &= b - 1) path[std::countr_zero(b)] ^= m;
                for (Mask b = U | V; b; b &= b - 1)
                    c.m[std::countr_zero(b)] = U | V;
            }
            for (int i = 0; i < d; ++i) {
                int old = (a >> (3 * i)) & 7;
                for (int z = 0; z < raw[i].size; ++z) {
                    if (z == old) continue;
                    auto e = raw[i].edge[z];
                    if (!((path[e.x] ^ path[e.y]) & (1u << i))) continue;
                    Key v = a ^ (Key(z ^ old) << (3 * i));
                    int num = out + !e.input - !raw[i].edge[old].input;
                    assert(valid(v, false));
                    if (v == goal || (num == 0 && ((good >> (v & 7)) & 1))) {
                        assert(valid(v, true));
                        return true;
                    }
                    if (saved.insert(v).second) {
                        Key u = v ^ goal;
                        int cost = std::popcount((u | (u >> 1) | (u >> 2)) &
                                                 0x9249249249249249ull);
                        q.emplace(-cost, v);
                    }
                }
            }
        }
        if (!q.empty()) hard++;
        return false;
    }
    void lift(int j, const Frontier& f,
              const std::vector<std::vector<Key>>& prev, bool useBridge) {
        std::vector<Key> todo;
        // A bridge joins all children known to have a single piece.
        // 'good' records the first digits giving those children.
        Mask good = 0;
        for (Mask s = f.marks[j]; s; s &= s - 1) {
            int p = std::countr_zero(s);
            int z = p - lo(f.list[j].first, f.width);
            auto& child = prev[f.to[j][p]];
            if (child.size() == 1 && useBridge) {
                good |= 1u << z;
                if (cover.empty()) cover.push_back((child[0] << 3) | z);
            } else
                for (Key x : child) todo.push_back((x << 3) | z);
        }
        for (Key v : todo) {
            bool joined = false;
            for (Key anchor : cover)
                if (link(v, anchor, anchor == cover[0] ? good : 0)) {
                    joined = true;
                    break;
                }
            if (!joined) cover.push_back(v);
        }
    }
};
int main(int argc, char** argv) {
    if (argc != 2) return 2;
    int h = std::atoi(argv[1]);
    if (h < 3 || h > 5) return 2;
    Frontier f(h);
    int H = f.H;
    int count = int(f.list.size());
    std::printf("h=%d H=%d width=%d states=%d\n", h, H, f.width, count);
    std::fflush(stdout);
    auto check = [&](bool ok, int j, int d, const char* test) {
        if (ok) return;
        auto [i, w] = f.list[j];
        std::printf("%s d=%d i=%d ", test, d, i);
        for (char c : w) std::printf("%c", 'a' + c);
        std::printf(" mask=%x\n", f.marks[j]);
        std::exit(1);
    };
    for (int n = 1; n <= H; ++n)
        check(Test(f, 0, n, false).run(), 0, n, "small");
    // Each bridge is valid whenever the middle fits.
    int shortCount = 0, longCount = 0;
    std::vector<int> minimum(count, H + 2);
    for (int j = 0; j < count; ++j) {
        if (std::popcount(f.marks[j]) < 2) continue;
        int i = f.list[j].first;
        int length = H + 1 + ((i + H + 1) % 2);
        if (Test(f, j, length, true).run()) {
            ++shortCount;
            continue;
        }
        ++longCount;
        check(Test(f, j, length + 2, true).run(), j, length + 2, "bridge");
        minimum[j] = length + 2;
    }
    std::printf("bridges short=%d long=%d\n", shortCount, longCount);
    std::fflush(stdout);
    std::vector<std::vector<Key>> prev(count);
    for (int d = H + 1; d <= H + 3; ++d) {
        int done = 0, hard = 0, failed = 0, work = 0, maxparts = 0;
        std::vector<std::vector<Key>> now(count);
        for (int j = 0; j < count; j++) {
            Test t(f, j, d, false);
            if (d == H + 1)
                t.run();
            else
                t.lift(j, f, prev, d >= minimum[j]);
            for (Key x : t.cover) assert(t.valid(x, true));
            now[j] = std::move(t.cover);
            if (now[j].size() > 1) {
                ++failed;
                if (j == 0) {
                    std::printf("root not certified\n");
                    return 1;
                }
            }
            done += !now[j].empty();
            hard += t.hard;
            work += t.work;
            maxparts = std::max(maxparts, int(now[j].size()));
        }
        std::printf("d=%d active=%d splits=%d work=%d hard=%d max=%d\n", d,
                    done, failed, work, hard, maxparts);
        std::fflush(stdout);
        if (!failed &&
            d + 1 >= *std::max_element(minimum.begin(), minimum.end()))
            return 0;
        prev.swap(now);
    }
    return 1;
}
