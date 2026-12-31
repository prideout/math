// Verify the vanishing criterion in workbook/graceful-sliding/homology.md.
// Build with clang++ -O3 -std=c++20 check_pieces.cpp -o /tmp/check_pieces
// Run /tmp/check_pieces piece_choices.txt to replay every certificate.

#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <fstream>
#include <stdexcept>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
using Count = std::uint64_t;

constexpr Mask any_path = std::numeric_limits<Mask>::max();

Mask bit(int i) { return Mask{1} << i; }

Mask append(Mask mask, int length) {
    return (mask & bit(length)) ? any_path : mask | bit(length);
}

// Can a simple path from x to y use distinct lengths outside 'used'?
bool rainbow_path(Mask vertices, int x, int y, Mask used) {
    if (!(used & bit(std::abs(x - y)))) return true;
    if (used == any_path) return false;
    vertices ^= bit(x);
    for (Mask rest = vertices ^ bit(y); rest; rest &= rest - 1) {
        int z = std::countr_zero(rest);
        Mask d = bit(std::abs(x - z));
        if (!(used & d) && rainbow_path(vertices, z, y, used | d)) return true;
    }
    return false;
}

struct Spoke {
    int vertex;
    int length;  // Used only to break ties after a parallel class is merged.
};

// Away from the root, all pairs in vertices are still present. A path
// between two spokes closes an allowed cycle if a length repeats along
// the path or a path length occurs in the pair's mask. The special mask
// any_path accepts every path. We merge all allowed parallel pairs.
struct State {
    Mask vertices;
    std::vector<Spoke> spokes;
    std::vector<Mask> masks;

    int size() const { return static_cast<int>(spokes.size()); }
    Mask get(int i, int j) const { return masks[i * size() + j]; }
    void include(int i, int j, Mask value) {
        masks[i * size() + j] |= value;
        masks[j * size() + i] |= value;
    }

    Mask distance(int i, int j) const {
        return bit(std::abs(spokes[i].vertex - spokes[j].vertex));
    }

    bool has_unrestricted_spoke() const {
        for (int i = 0; i < size(); ++i) {
            int x = spokes[i].vertex;
            int j = 0;
            for (; j < size(); ++j) {
                if (i == j) continue;
                int y = spokes[j].vertex;
                if (x == y || rainbow_path(vertices, x, y, get(i, j))) break;
            }
            if (j == size()) return true;
        }
        return false;
    }

    Mask interior_lengths() const {
        Mask lengths = 0;
        for (Mask rest = vertices; rest; rest &= rest - 1)
            lengths |= (rest & (rest - 1)) >> std::countr_zero(rest);
        return lengths;
    }

    bool rank_two() const {
        for (int i = 0; i < size(); ++i) {
            for (int j = 0; j < i; ++j) {
                if (spokes[i].vertex != spokes[j].vertex &&
                    !(get(i, j) & distance(i, j))) return false;
            }
        }
        return true;
    }

    State erase(int e) const {
        State t{vertices, spokes, {}};
        t.spokes.erase(t.spokes.begin() + e);
        t.masks.reserve(t.size() * t.size());
        for (int i = 0; i < size(); ++i) {
            if (i == e) continue;
            auto row = masks.begin() + i * size();
            t.masks.insert(t.masks.end(), row, row + e);
            t.masks.insert(t.masks.end(), row + e + 1, row + size());
        }
        return t;
    }

    State contract(int e) const {
        const int x = spokes[e].vertex;
        State t{vertices ^ bit(x), {}, {}};
        t.spokes.reserve(size() + std::popcount(t.vertices));
        std::vector<int> old(size(), -1);
        std::vector<int> fresh;

        // Each edge xy becomes a new spoke. Merge into it precisely the
        // old spokes at y forming an allowed triangle with e and xy.
        for (Mask left = t.vertices; left; left &= left - 1) {
            int y = std::countr_zero(left);
            int d = std::abs(x - y);
            for (int i = 0; i < size(); ++i) {
                if (spokes[i].vertex == y && !(get(e, i) & bit(d))) {
                    old[i] = t.size();
                    t.spokes.push_back(spokes[i]);
                }
            }
            for (int i = 0; i < size(); ++i) {
                if (spokes[i].vertex == y && old[i] < 0) old[i] = t.size();
            }
            fresh.push_back(t.size());
            t.spokes.push_back({y, d});
        }
        t.masks.resize(t.size() * t.size());
        for (int i = 0; i < size(); ++i) {
            if (old[i] < 0) continue;  // A forbidden loop at the root.
            for (int j = 0; j < i; ++j) {
                if (old[j] >= 0 && spokes[i].vertex != spokes[j].vertex)
                    t.include(old[i], old[j], get(i, j));
            }
            for (int j : fresh) {
                if (spokes[i].vertex != t.spokes[j].vertex)
                    t.include(old[i], j, append(get(e, i), t.spokes[j].length));
            }
        }
        for (int i : fresh) {
            for (int j : fresh) {
                if (j >= i) break;
                Mask first = bit(t.spokes[i].length);
                t.include(i, j, append(first, t.spokes[j].length));
            }
        }
        return t;
    }

    // Hints specify an index in this deterministic ordering. The order
    // changes the size of the proof but does not justify any inference.
    int candidate(int index) const {
        Mask lengths = interior_lengths();
        std::vector<std::pair<int, int>> order;
        for (int i = 0; i < size(); ++i) {
            int cost = 0;
            for (int j = 0; j < size(); ++j) {
                Mask s = get(i, j);
                cost += s == any_path ? std::popcount(vertices)
                                      : std::popcount(s & lengths);
            }
            order.emplace_back(32 * cost - spokes[i].length, i);
        }
        std::sort(order.begin(), order.end());
        return order.at(index).second;
    }
};

State initial(int n) {
    int last = n - 1;
    State s{};
    for (int x = 1; x < last; ++x) {
        s.vertices |= bit(x);
        int a = std::min(x, last - x), b = last - a;
        s.spokes.push_back({x, a});
        if (a != b) s.spokes.push_back({x, b});
    }
    s.masks.resize(s.size() * s.size());
    for (int i = 0; i < s.size(); ++i) {
        for (int j = 0; j < i; ++j) {
            if (s.spokes[i].vertex != s.spokes[j].vertex)
                s.include(i, j, append(bit(s.spokes[i].length),
                                       s.spokes[j].length));
        }
    }
    return s;
}


// Each block starts with the order, expected leaf count and hint count.
// A hint gives the zero-based index of a branching node in preorder and
// the zero-based candidate to try there. Unlisted nodes use candidate 0.
struct Proof {
    std::vector<std::pair<Count, int>> hints;
    Count branch = 0;
    std::size_t next = 0;

    Count verify(const State& s) {
        if (!s.size()) throw std::logic_error("disconnected state");
        if (s.size() == 1) return 1;  // Bridge.
        if (std::popcount(s.vertices) == 2) {
            if (!s.rank_two()) throw std::runtime_error("forbidden triangle");
            return 1;
        }
        if (s.has_unrestricted_spoke()) return 1;
        int choice = 0;
        if (next < hints.size() && hints[next].first == branch)
            choice = hints[next++].second;
        ++branch;
        int e = s.candidate(choice);
        Count left = verify(s.contract(e));
        Count right = verify(s.erase(e));
        return left + right;
    }
};

int main(int argc, char** argv) try {
    if (argc != 2) {
        std::cerr << "Usage: check_pieces piece_choices.txt\n";
        return 2;
    }
    std::ifstream file(argv[1]);
    if (!file) throw std::runtime_error("cannot read certificate");
    std::cout << "vertices\tproof leaves\thints\n";
    int n = 4;
    for (; (file >> std::ws) && !file.eof(); ++n) {
        int order;
        Count expected, count;
        if (!(file >> order >> expected >> count) || order != n || n > 31)
            throw std::runtime_error("invalid certificate header");
        Proof proof;
        for (Count i = 0; i < count; ++i) {
            Count index;
            int choice;
            if (!(file >> index >> choice) || choice <= 0)
                throw std::runtime_error("invalid hint");
            proof.hints.emplace_back(index, choice);
        }
        Count leaves = proof.verify(initial(n));
        if (proof.next != count || leaves != expected)
            throw std::runtime_error("certificate mismatch");
        std::cout << n << "\t" << leaves << "\t" << count << std::endl;
    }
    if (n == 4 || !file.eof()) throw std::runtime_error("incomplete input");
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
