// Counts single closed curves in the polyhedral diagrams behind check_growth.py.
//
// Reads 4-regular plane graphs in planar_code, the duals of the quadrangulations that plantri makes
// with -qc4 (3-connected, no separating 4-cycles). At each of the E vertices the four edges can be
// joined in three ways: two without a crossing, one straight ahead. For each k this counts the
// states that form a single closed curve and go straight ahead at exactly k vertices.
// Output, summed over all graphs with the same E and number of symmetries (reflections included):
//   E  symmetries  graphs  count_0 ... count_E
// With "check" as an argument, every count is compared with an enumeration of all 3^E states.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>

using std::array, std::vector;
using u128 = unsigned __int128;

constexpr int MAX_E = 25, MAX_WIDTH = 24, NONE = 255;
using Poly = array<uint64_t, MAX_E + 1>;
using Key = array<uint8_t, MAX_WIDTH>;  // for each open edge, the open edge at the other end

struct Hash {
    size_t operator()(const Key& k) const {
        uint64_t h = 1469598103934665603ULL;
        for (uint8_t x : k) h = (h ^ x) * 1099511628211ULL;
        return h ^ (h >> 29);
    }
};

int E;
int nb[MAX_E][4], back[MAX_E][4];  // neighbors in cyclic order; position of the edge at the neighbor

int symmetries() {
    vector<int> best, code;
    int count = 0;
    for (int v = 0; v < E; v++)
        for (int d = 0; d < 4; d++)
            for (int s : {1, 3}) {
                vector<int> num(E, -1), order{v}, entry{d};
                code.clear();
                num[v] = 0;
                for (size_t i = 0; i < order.size(); i++)
                    for (int j = 0; j < 4; j++) {
                        int u = order[i], k = (entry[i] + s * j) & 3, w = nb[u][k];
                        if (num[w] < 0) {
                            num[w] = order.size();
                            order.push_back(w);
                            entry.push_back(back[u][k]);
                        }
                        code.push_back(num[w]);
                    }
                if (best.empty()) best = code;
                count += code == best;
            }
    return count;
}

Poly transfer() {
    // Add the vertices one by one, keeping the number of open edges small.
    vector<int> order;
    vector<char> used(E, 0);
    int id[MAX_E][4], edges = 0;
    for (int v = 0; v < E; v++)
        for (int d = 0; d < 4; d++)
            if (v < nb[v][d]) id[v][d] = id[nb[v][d]][back[v][d]] = edges++;
    for (int t = 0; t < E; t++) {
        int pick = -1, most = -1, oldest = -1;
        for (int v = 0; v < E; v++) {
            if (used[v]) continue;
            int c = 0, age = 0;
            for (int d = 0; d < 4; d++)
                for (int i = 0; i < t; i++)
                    if (order[i] == nb[v][d]) c++, age = std::max(age, E - i);
            if (c > most || (c == most && age > oldest)) pick = v, most = c, oldest = age;
        }
        order.push_back(pick);
        used[pick] = 1;
    }
    static const int JOIN[3][4] = {{0, 1, 2, 3}, {1, 2, 3, 0}, {0, 2, 1, 3}};
    vector<int> slot(edges, -1), unused;
    for (int i = MAX_WIDTH - 1; i >= 0; i--) unused.push_back(i);
    std::unordered_map<Key, Poly, Hash> cur, next;
    Key empty;
    empty.fill(NONE);
    cur[empty] = Poly{1};
    for (int t = 0; t < E; t++) {
        int v = order[t], s[4];
        bool open[4], last = t == E - 1;
        for (int d = 0; d < 4; d++) {
            int& x = slot[id[v][d]];
            open[d] = x >= 0;
            if (!open[d]) {
                if (unused.empty()) fprintf(stderr, "too many open edges\n"), exit(1);
                x = unused.back();
                unused.pop_back();
            }
            s[d] = x;
        }
        next.clear();
        for (auto& [key, poly] : cur)
            for (int type = 0; type < 3; type++) {
                Key k = key;
                bool closed = false, bad = false;
                for (int a = 0; a < 4 && !bad; a += 2) {
                    int d1 = JOIN[type][a], d2 = JOIN[type][a + 1], p = s[d1], q = s[d2];
                    if (open[d1] && open[d2] && k[p] == q) {  // a closed curve: only at the very end
                        k[p] = k[q] = NONE;
                        closed = last && a == 2;
                        bad = !closed;
                        continue;
                    }
                    int r = open[d1] ? k[p] : p, u = open[d2] ? k[q] : q;
                    if (open[d1]) k[p] = NONE;
                    if (open[d2]) k[q] = NONE;
                    k[r] = u;
                    k[u] = r;
                }
                if (bad || (last && !closed)) continue;
                Poly& to = next.try_emplace(k, Poly{}).first->second;
                int shift = type == 2;
                for (int i = 0; i + shift <= MAX_E; i++) to[i + shift] += poly[i];
            }
        for (int d = 0; d < 4; d++)
            if (open[d]) unused.push_back(s[d]);
        std::swap(cur, next);
    }
    Poly sum{};
    for (auto& [key, poly] : cur)
        for (int i = 0; i <= MAX_E; i++) sum[i] += poly[i];
    return sum;
}

Poly brute_force() {
    static const int PARTNER[3][4] = {{1, 0, 3, 2}, {3, 2, 1, 0}, {2, 3, 0, 1}};
    Poly sum{};
    long states = 1;
    for (int i = 0; i < E; i++) states *= 3;
    vector<int> type(E);
    for (long state = 0; state < states; state++) {
        long x = state;
        int straight = 0, v = 0, d = 0, length = 0;
        for (int i = 0; i < E; i++, x /= 3) straight += (type[i] = x % 3) == 2;
        do {
            int o = PARTNER[type[v]][d], w = nb[v][o];
            d = back[v][o];
            v = w;
            length++;
        } while (v || d);
        if (length == 2 * E) sum[straight]++;
    }
    return sum;
}

int main(int argc, char** argv) {
    bool check = argc > 1;
    char header[15];
    if (fread(header, 1, 15, stdin) != 15) return 0;
    std::map<std::pair<int, int>, std::pair<uint64_t, vector<u128>>> total;
    for (int c; (c = getchar()) != EOF;) {
        E = c;
        if (E > MAX_E) return fprintf(stderr, "too many vertices\n"), 1;
        for (int v = 0; v < E; v++) {
            int d = 0;
            while ((c = getchar()) != 0) {
                if (d == 4) return fprintf(stderr, "not 4-regular\n"), 1;
                nb[v][d++] = c - 1;
            }
        }
        for (int v = 0; v < E; v++)
            for (int d = 0; d < 4; d++)
                for (int j = 0; j < 4; j++)
                    if (nb[nb[v][d]][j] == v) back[v][d] = j;
        Poly p = transfer();
        if (check && p != brute_force()) return fprintf(stderr, "MISMATCH\n"), 1;
        auto& [graphs, sum] = total[{E, symmetries()}];
        graphs++;
        sum.resize(E + 1);
        for (int i = 0; i <= E; i++) sum[i] += p[i];
    }
    for (auto& [key, value] : total) {
        printf("%d %d %llu", key.first, key.second, (unsigned long long)value.first);
        for (u128 x : value.second) {
            std::string s;
            do s += char('0' + int(x % 10)); while (x /= 10);
            std::reverse(s.begin(), s.end());
            printf(" %s", s.c_str());
        }
        printf("\n");
    }
}
