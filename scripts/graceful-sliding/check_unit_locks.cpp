// Locks with two singleton ends that miss length 1, for the graceful sliding
// conjecture. See workbook/graceful-sliding/unit-edge.md, "Locks missing length
// 1", and lock-ends.md, "Cuts of the third tree that cannot occur".
//
//   check_unit_locks orders N [DLO DHI]
//   check_unit_locks randorder ORDER SEED LO HI DLO DHI SECONDS [GAP [BIAS]]
//   check_unit_locks rounds N
//   check_unit_locks larger N [E]
//   check_unit_locks lemmas N
//   check_unit_locks randlemmas SEED LO HI SECONDS
//   check_unit_locks forests N
//   check_unit_locks cuts N [E]
//   check_unit_locks randcuts SEED LO HI E SECONDS
//   check_unit_locks spoke N
//
// The lock has the ends {x},{y}, misses d<e, and its third tree T is a tree on
// the other labels. Freeing one edge of T, of length k, leaves parts A and B.
// What slides of d,e,k can do then depends only on which of A,B,x,y are joined
// by each length. In addition we may assume that some locks open. Each of them
// fixes the edge of one of the three lengths and misses the other two.
//
// `orders` lists all third trees and their classes under slides inside T. For
// several orders on the locks it counts the classes in which no tree T allows a
// reduction to locks with two singleton ends that come earlier in the order.
// Only takes the locks with DLO<=d<=DHI if these are given. `randorder` takes
// random third trees and one of the orders, by its number in the output, and
// counts the slides inside T before such a reduction exists. It explores at
// most 100000 trees. If GAP is given and not 0, only takes locks with y-x=GAP.
// BIAS 1 mostly places edges as low as possible, which gives trees close to the
// star at 0, and BIAS 2 as low or as high as possible.
//
// `rounds` groups the third trees by x,y,d,e. In each round it opens the groups
// in which every class has a tree that reduces to groups opened earlier. In the
// first round no other lock is assumed to open.
//
// `larger` only takes d=1 and supposes that all locks missing 1 open unless
// they have two singleton ends. It counts the classes that do not open, at once
// or from locks with a larger e or a smaller gap.
//
// `lemmas` takes every third tree with d=1 and every k and checks the lemmas by
// a search in which only the locks named in the lemma are assumed to open.
// `randlemmas` does this for random third trees.
//
// `forests` lists the forests with the lengths 2..N, and joins two of them if
// they differ at one length, unless both have an isolated label and these two
// labels are different. Counts the components.
//
// `cuts` counts the third trees and classes with d=1 in which neither the
// separation lemma nor the pendant edge at the gap gives a contradiction.
// `randcuts` does this for random third trees, with e=E or any e if E=0, and
// makes up to four slides.
//
// `spoke` takes d=1, e=2, y<=N/2, y-x>=3 and the trees with the edge {y-1,N}
// that cannot slide, and counts those without a contradiction as in `cuts`, at
// once and after one slide.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Edge = array<int, 2>;
using Tree = array<signed char, 64>;  // lower end of the edge of each length

static int N, X, Y, D, E;

static bool takes(int z, int l) { return z >= l || z + l <= N; }

static bool isLock() {
  return Y - X != D && Y - X != E && takes(X, D) && takes(X, E) &&
         takes(Y, D) && takes(Y, E);
}

static int find(vector<int>& up, int y) {
  while (up[y] != y) y = up[y] = up[up[y]];
  return y;
}

static void extend(int c, vector<int> up, Tree& t, vector<Tree>& all) {
  while (c == D || c == E) c--;
  if (c == 0) return all.push_back(t);
  for (int a = 0; a + c <= N; a++) {
    if (a == X || a == Y || a + c == X || a + c == Y) continue;
    vector<int> next = up;
    int i = find(next, a), j = find(next, a + c);
    if (i == j) continue;
    next[i] = j, t[c] = a;
    extend(c - 1, next, t, all);
  }
}

static vector<Tree> thirdTrees() {
  vector<Tree> all;
  Tree t{};
  vector<int> up(N + 1);
  iota(up.begin(), up.end(), 0);
  extend(N, up, t, all);
  sort(all.begin(), all.end());
  return all;
}

// Labels as 0: the part with 0, 1: the other part, 2: x, 3: y.
struct Parts {
  signed char at[64];
  int size[2] = {}, label[4];  // label: the only label of a part, or -1
  Parts(const Tree& t, int k) {
    vector<Edge> next[64];
    for (int c = 1; c <= N; c++)
      if (c != D && c != E && c != k) {
        next[t[c]].push_back({t[c] + c, c});
        next[t[c] + c].push_back({t[c], c});
      }
    memset(at, 1, sizeof at);
    at[0] = 0, at[X] = 2, at[Y] = 3;
    vector<int> todo{0};
    while (!todo.empty()) {
      int y = todo.back();
      todo.pop_back();
      for (Edge n : next[y])
        if (at[n[0]] == 1) at[n[0]] = 0, todo.push_back(n[0]);
    }
    for (int z = 0; z <= N; z++)
      if (at[z] < 2) size[int(at[z])]++, label[int(at[z])] = z;
    for (int s = 0; s < 2; s++)
      if (size[s] != 1) label[s] = -1;
    label[2] = X, label[3] = Y;
  }
  // The pairs of parts at distance l, numbered as in `joins`.
  int joined(int l) const {
    static const int pair[4][4] = {
        {-1, 0, 1, 2}, {0, -1, 3, 4}, {1, 3, -1, 5}, {2, 4, 5, -1}};
    int set = 0;
    for (int a = 0; a + l <= N; a++) {
      int p = pair[int(at[a])][int(at[a + l])];
      if (p >= 0) set |= 1 << p;
    }
    return set;
  }
  // Which of A,B contain a neighbor of z at distance l.
  int sides(int z, int l) const {
    int set = 0;
    for (int a : {z - l, z + l})
      if (a >= 0 && a <= N && at[a] < 2) set |= 1 << at[a];
    return set;
  }
};

template <class F>
static void slides(const Tree& t, F f) {
  for (int k = 1; k < N; k++) {
    if (k == D || k == E) continue;
    Parts parts(t, k);
    Tree next = t;
    for (int a = 0; a + k <= N; a++)
      if (a != t[k] && parts.at[a] + parts.at[a + k] == 1)
        next[k] = a, f(next);
  }
}

// The class of each tree under slides inside T.
static vector<int> classesOf(const vector<Tree>& all) {
  vector<int> group(all.size());
  iota(group.begin(), group.end(), 0);
  for (size_t i = 0; i < all.size(); i++)
    slides(all[i], [&](const Tree& s) {
      int j = lower_bound(all.begin(), all.end(), s) - all.begin();
      group[find(group, i)] = find(group, j);
    });
  for (size_t i = 0; i < all.size(); i++) group[i] = find(group, i);
  return group;
}

static void print(const Tree& t) {
  printf("  x=%d y=%d d=%d e=%d:", X, Y, D, E);
  for (int c = 1; c <= N; c++)
    if (c != D && c != E) printf(" {%d,%d}", t[c], t[c] + c);
  puts("");
}

// ------------------------------------------------- slides of three lengths

// The pairs AB, Ax, Ay, Bx, By, xy are numbered 0 to 5.
static const Edge joins[6] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};

static bool spans(const array<int, 3>& s) {
  int up[4] = {0, 1, 2, 3};
  for (int i : s) {
    int a = joins[i][0], b = joins[i][1];
    while (up[a] != a) a = up[a];
    while (up[b] != b) b = up[b];
    if (a == b) return false;
    up[a] = b;
  }
  return true;
}

// The joined pairs for d,e,k and, for each of them, the joins at which its edge
// may stay fixed while the other two edges are replaced in any way.
struct Problem {
  int joined[3] = {}, open[3] = {};
  uint64_t key() const {
    uint64_t r = 0;
    for (int i = 0; i < 3; i++) r = r << 12 | joined[i] << 6 | open[i];
    return r;
  }
};

// Whether (x:d, y:e) leads to (x:e, y:d), with A and B joined by k both times.
static bool opens(const Problem& p) {
  static unordered_map<uint64_t, bool> memo;
  auto known = memo.find(p.key());
  if (known != memo.end()) return known->second;
  auto atX = [](int i) { return i == 1 || i == 3; };
  auto atY = [](int i) { return i == 2 || i == 4; };
  set<array<int, 3>> seen;
  vector<array<int, 3>> todo;
  for (int i = 0; i < 6 && todo.empty(); i++)
    for (int j = 0; j < 6 && todo.empty(); j++)
      if (atX(i) && atY(j) && p.joined[0] >> i & 1 && p.joined[1] >> j & 1)
        todo.push_back({i, j, 0}), seen.insert(todo[0]);
  bool found = false;
  while (!todo.empty() && !found) {
    auto s = todo.back();
    todo.pop_back();
    found = atY(s[0]) && atX(s[1]) && s[2] == 0;
    for (int c = 0; c < 3; c++) {
      int u = (c + 1) % 3, v = (c + 2) % 3;
      for (int i = 0; i < 6; i++)
        for (int j = 0; j < 6; j++) {
          if (!(p.joined[u] >> i & 1 && p.joined[v] >> j & 1)) continue;
          // Without an open lock only one of the two edges may move.
          if (i != s[u] && j != s[v] && !(p.open[c] >> s[c] & 1)) continue;
          auto t = s;
          t[u] = i, t[v] = j;
          if (spans(t) && seen.insert(t).second) todo.push_back(t);
        }
    }
  }
  return memo[p.key()] = found;
}

// A lock fixing one length, described by its missing lengths p<q and its ends
// if these are two labels other than 0,N. Otherwise u=-1.
struct Lock {
  int p, q, u, v;
};

// A lock that fixes the edge of the length with index c at the join j.
struct Use {
  int c, j;
  Lock lock;
};

static Problem joinedBy(const Parts& parts, int k) {
  Problem r;
  int length[3] = {D, E, k};
  for (int c = 0; c < 3; c++) r.joined[c] = parts.joined(length[c]);
  return r;
}

static vector<Use> uses(const Parts& parts, int k) {
  int length[3] = {D, E, k};
  Problem r = joinedBy(parts, k);
  vector<Use> all;
  for (int c = 0; c < 3; c++) {
    int a = (c + 1) % 3, b = (c + 2) % 3;
    for (int j = 0; j < 6; j++) {
      if (!(r.joined[c] >> j & 1)) continue;
      int rest = 5 - j;  // the pair of the other two parts
      int u = parts.label[joins[rest][0]], v = parts.label[joins[rest][1]];
      bool contact = (r.joined[a] | r.joined[b]) >> rest & 1;
      if (u <= 0 || u >= N || v <= 0 || v >= N || contact) u = v = -1;
      all.push_back({c, j, {min(length[a], length[b]),
                            max(length[a], length[b]), min(u, v), max(u, v)}});
    }
  }
  return all;
}

// The problem in which the locks chosen by allow are assumed to open.
template <class F>
static Problem problem(const Parts& parts, int k, F allow) {
  Problem r = joinedBy(parts, k);
  for (const Use& use : uses(parts, k))
    if (allow(use.lock)) r.open[use.c] |= 1 << use.j;
  return r;
}

static int gap(const Lock& l) { return l.v - l.u; }

// Lexicographic orders on locks with two singleton ends.
static const int ORDERS = 10;
static const char* orderName[ORDERS] = {
    "no other lock",       "gap",
    "d",                   "d, gap",
    "d, larger e",         "d, larger e, gap",
    "d, gap, larger e",    "d, e",
    "gap, d",              "gap, d, larger e"};
static array<int, 3> place(int order, const Lock& l) {
  int g = gap(l);
  switch (order) {
    case 1: return {g, 0, 0};
    case 2: return {l.p, 0, 0};
    case 3: return {l.p, g, 0};
    case 4: return {l.p, -l.q, 0};
    case 5: return {l.p, -l.q, g};
    case 6: return {l.p, g, -l.q};
    case 7: return {l.p, l.q, 0};
    case 8: return {g, l.p, 0};
    case 9: return {g, l.p, -l.q};
  }
  return {0, 0, 0};
}

template <class F>
static void allLocks(F f) {
  for (D = 1; D < N; D++)
    for (E = D + 1; E < N; E++)
      for (X = 1; X < N; X++)
        for (Y = X + 1; Y < N; Y++)
          if (isLock()) f();
}

static void orders(int dlo, int dhi) {
  long total[2] = {}, stuck[ORDERS][2] = {};
  allLocks([&] {
    if (D < dlo || D > dhi) return;
    auto all = thirdTrees();
    auto group = classesOf(all);
    vector<int> done(all.size());
    Lock self{D, E, X, Y};
    for (size_t i = 0; i < all.size(); i++) {
      int& ok = done[group[i]];
      if (ok == (1 << ORDERS) - 1) continue;
      for (int k = 1; k < N; k++) {
        if (k == D || k == E) continue;
        Parts parts(all[i], k);
        Problem free = joinedBy(parts, k);
        auto some = uses(parts, k);
        for (int o = 0; o < ORDERS; o++) {
          if (ok >> o & 1) continue;
          Problem p = free;
          for (const Use& use : some)
            if (use.lock.u > 0 && place(o, use.lock) < place(o, self))
              p.open[use.c] |= 1 << use.j;
          if (opens(p)) ok |= 1 << o;
        }
      }
    }
    for (size_t i = 0; i < all.size(); i++) {
      if (group[i] != int(i)) continue;
      total[D > 1]++;
      for (int o = 0; o < ORDERS; o++) stuck[o][D > 1] += !(done[i] >> o & 1);
    }
  });
  printf("N=%d: classes with d=1: %ld, with d>1: %ld\n", N, total[0], total[1]);
  for (int o = 0; o < ORDERS; o++)
    printf("  %d %-18s stuck with d=1: %ld, with d>1: %ld\n", o, orderName[o],
           stuck[o][0], stuck[o][1]);
}

// A way to open a group: the joined pairs, and the locks that may be used, each
// with the number of its group.
struct Way {
  Problem joined;
  vector<pair<Use, int>> some;
};

static void rounds() {
  map<array<int, 4>, int> number;  // by d,e,x,y
  allLocks([&] {
    if (!thirdTrees().empty())
      number.insert({{D, E, X, Y}, int(number.size())});
  });
  vector<vector<vector<Way>>> ways(number.size());  // by group and class
  for (auto& [name, self] : number) {
    D = name[0], E = name[1], X = name[2], Y = name[3];
    auto all = thirdTrees();
    auto group = classesOf(all);
    map<int, set<vector<int>>> seen;
    map<int, vector<Way>> found;
    for (size_t i = 0; i < all.size(); i++)
      for (int k = 1; k < N; k++) {
        if (k == D || k == E) continue;
        Parts parts(all[i], k);
        Way way{joinedBy(parts, k), {}};
        vector<int> key(way.joined.joined, way.joined.joined + 3);
        for (const Use& use : uses(parts, k)) {
          const Lock& l = use.lock;
          auto at = number.find({l.p, l.q, l.u, l.v});
          if (at == number.end() || at->second == self) continue;
          way.some.push_back({use, at->second});
          key.insert(key.end(), {use.c, use.j, at->second});
        }
        if (seen[group[i]].insert(key).second)
          found[group[i]].push_back(way);
      }
    for (auto& entry : found) ways[self].push_back(entry.second);
  }
  vector<int> opened(number.size());
  printf("N=%d: groups %zu, opened by rounds", N, number.size());
  while (true) {
    vector<int> now;
    for (size_t g = 0; g < ways.size(); g++) {
      if (opened[g]) continue;
      bool every = all_of(ways[g].begin(), ways[g].end(), [&](auto& some) {
        return any_of(some.begin(), some.end(), [&](const Way& way) {
          Problem p = way.joined;
          for (auto& [use, other] : way.some)
            if (opened[other]) p.open[use.c] |= 1 << use.j;
          return opens(p);
        });
      });
      if (every) now.push_back(g);
    }
    if (now.empty()) break;
    for (int g : now) opened[g] = true;
    printf(" %zu", now.size());
  }
  printf(", left %ld\n", long(count(opened.begin(), opened.end(), 0)));
}

static void larger(int only) {
  long total = 0, stuck[3] = {};
  for (D = 1, E = 2; E < N; E++)
    for (X = 1; X < N; X++)
      for (Y = X + 1; Y < N; Y++) {
        if (!isLock() || (only && E != only)) continue;
        auto all = thirdTrees();
        auto group = classesOf(all);
        vector<int> done(all.size());
        for (size_t i = 0; i < all.size(); i++)
          for (int k = 2; k < N && done[group[i]] < 7; k++) {
            if (k == E) continue;
            Parts parts(all[i], k);
            for (int o = 0; o < 3; o++)
              if (!(done[group[i]] >> o & 1) &&
                  opens(problem(parts, k, [&](const Lock& l) {
                    if (l.p != 1) return false;
                    return l.u < 0 || (o == 1 && l.q > E) ||
                           (o == 2 && gap(l) < Y - X);
                  })))
                done[group[i]] |= 1 << o;
          }
        for (size_t i = 0; i < all.size(); i++) {
          if (group[i] != int(i)) continue;
          total++;
          for (int o = 0; o < 3; o++) stuck[o] += !(done[i] >> o & 1);
        }
      }
  printf("N=%d: classes %ld, not opened at once %ld, from larger e %ld, "
         "from smaller gaps %ld\n",
         N, total, stuck[0], stuck[1], stuck[2]);
}

// ----------------------------------------------------------------- lemmas

static const int LEMMAS = 8;
static const char* lemmaName[LEMMAS] = {
    "gap length",     "larger e",       "leaf between",  "separation",
    "both neighbors", "inactive inner", "inactive near", "inactive leaf"};
static long used[LEMMAS], failed[LEMMAS];

// The condition of the separation lemma, for an edge e_k with parts A,B.
static bool separates(const Parts& parts, int k) {
  for (int z : {X, Y})
    for (int p = 0; p < 2; p++) {
      if (!(parts.sides(z, E) >> p & 1 && parts.sides(z, k) >> (1 - p) & 1))
        continue;
      if (parts.size[p] > 1 || parts.sides(X + Y - z, E) >> p & 1) return true;
    }
  return false;
}

static void checkLemmas(const Tree& t) {
  auto record = [&](int lemma, const Problem& p) {
    used[lemma]++;
    if (!opens(p) && failed[lemma]++ < 3) {
      printf("FAILED %s, N=%d:", lemmaName[lemma], N);
      print(t);
    }
  };
  int g = Y - X;
  for (int k = 2; k < N; k++) {
    if (k == E) continue;
    Parts parts(t, k);
    // All bad locks missing 1 have two singleton ends.
    auto assumed = [](const Lock& l) { return l.p == 1 && l.u < 0; };
    if (k == g)
      record(0, problem(parts, k, [&](const Lock& l) {
               return l.p == 1 && l.q == g;
             }));
    if (k > E && parts.joined(E) & 1) {
      auto opposite = [&](int z) {
        int a = parts.sides(z, E), b = parts.sides(z, k);
        return (a & 1 && b & 2) || (a & 2 && b & 1);
      };
      if (opposite(X) && opposite(Y))
        record(1, problem(parts, k, [&](const Lock& l) {
                 return l.p == 1 && l.q == k && l.u == X && l.v == Y;
               }));
    }
    for (int s = 0; s < 2; s++) {
      int b = parts.label[s], h = 1 << (1 - s);
      if (k < E || g < 3 || b <= X || b >= Y) continue;
      if (parts.sides(X, E) & h && parts.sides(X, k) & h &&
          parts.sides(Y, E) & h && parts.sides(Y, k) & h &&
          parts.sides(b, E) & h)
        record(2, problem(parts, k, [&](const Lock& l) {
                 return l.p == 1 && l.u >= 0 &&
                        (l.q == k || (l.q == E && gap(l) < g));
               }));
    }
    if (separates(parts, k)) record(3, problem(parts, k, assumed));
    for (int z : {X, Y}) {
      // Both neighbors of z at distance e are in T, on different sides of e_k.
      if (k == g || !takes(z, k) || parts.sides(z, E) != 3) continue;
      bool end = false;  // e_k hangs one of these two neighbors as a leaf
      for (int s = 0; s < 2; s++) end = end || parts.label[s] >= 0;
      if (!end) record(4, problem(parts, k, assumed));
    }
    if (k == g || !takes(X, k) || !takes(Y, k)) continue;
    // All locks missing 1,k open.
    auto inactive = [&](const Lock& l) {
      return l.p == 1 && (l.q == k || l.u < 0);
    };
    if (parts.size[0] > 1 && parts.size[1] > 1) {
      if (parts.joined(E) & 1) record(5, problem(parts, k, inactive));
      continue;
    }
    int s = parts.label[0] < 0, b = parts.label[s], h = 1 << (1 - s);
    if (abs(b - X) == k || abs(b - Y) == k)
      record(6, problem(parts, k, inactive));
    else if (parts.sides(X, E) & h && parts.sides(Y, E) & h &&
             parts.sides(b, E) & h)
      record(7, problem(parts, k, [&](const Lock& l) {
               return inactive(l) || (l.p == 1 && (l.u == b || l.v == b));
             }));
  }
}

static int report() {
  for (int i = 0; i < LEMMAS; i++)
    printf("  %-15s used %ld, failed %ld\n", lemmaName[i], used[i], failed[i]);
  return accumulate(failed, failed + LEMMAS, 0L) != 0;
}

static int lemmas() {
  long trees = 0;
  for (D = 1, E = 2; E < N; E++)
    for (X = 1; X < N; X++)
      for (Y = X + 1; Y < N; Y++)
        if (isLock())
          for (const Tree& t : thirdTrees()) trees++, checkLemmas(t);
  printf("N=%d: locks %ld\n", N, trees);
  return report();
}

static mt19937 random32;
static int onlyGap = 0;  // if positive, random locks have y-x=onlyGap

static int bias = 0;

static bool randomTree(Tree& t) {
  vector<int> up(N + 1);
  iota(up.begin(), up.end(), 0);
  for (int c = N; c >= 1; c--) {
    if (c == D || c == E) continue;
    vector<int> free;
    for (int a = 0; a + c <= N; a++)
      if (a != X && a != Y && a + c != X && a + c != Y &&
          find(up, a) != find(up, a + c))
        free.push_back(a);
    if (free.empty()) return false;
    int k = random32() % free.size();
    if (bias == 1 && random32() % 6) k = 0;
    if (bias == 2) k = random32() % 2 ? 0 : free.size() - 1;
    t[c] = free[k];
    up[find(up, t[c])] = find(up, t[c] + c);
  }
  return true;
}

// Random third trees for dlo<=d<=dhi, and e=only unless only=0.
template <class F>
static long randomTrees(int seed, int lo, int hi, int dlo, int dhi, int only,
                        double seconds, F f) {
  random32.seed(seed);
  auto start = chrono::steady_clock::now();
  long trees = 0;
  while (chrono::duration<double>(chrono::steady_clock::now() - start)
             .count() < seconds) {
    N = lo + random32() % (hi - lo + 1);
    D = dlo + random32() % (dhi - dlo + 1);
    if (D > N - 2) continue;
    E = only ? only : D + 1 + random32() % (N - 1 - D);
    X = 1 + random32() % (N - 1);
    Y = onlyGap ? X + onlyGap : 1 + int(random32() % (N - 1));
    Tree t{};
    if (X >= Y || Y >= N || !isLock() || !randomTree(t)) continue;
    trees++, f(t);
  }
  return trees;
}

static void randomOrder(int order, int seed, int lo, int hi, int dlo, int dhi,
                        double seconds) {
  long after[5] = {}, never = 0;  // by the number of slides, 4: more
  int last = 0;                   // the largest N where nothing was found
  auto reduces = [&](const Tree& t) {
    Lock self{D, E, X, Y};
    for (int k = 1; k < N; k++) {
      if (k == D || k == E) continue;
      Parts parts(t, k);
      if (opens(problem(parts, k, [&](const Lock& l) {
            return l.u > 0 && place(order, l) < place(order, self);
          })))
        return true;
    }
    return false;
  };
  long trees = randomTrees(
      seed, lo, hi, dlo, dhi, 0, seconds, [&](const Tree& t) {
        vector<Tree> now{t};
        set<Tree> seen{t};
        int found = reduces(t) ? 0 : -1;
        for (int depth = 1; found < 0 && !now.empty(); depth++) {
          vector<Tree> next;
          for (const Tree& s : now) {
            slides(s, [&](const Tree& r) {
              if (found >= 0 || seen.size() > 100000 || !seen.insert(r).second)
                return;
              next.push_back(r);
              if (reduces(r)) found = depth;
            });
            if (found >= 0) break;
          }
          now = next;
        }
        if (found >= 0) return void(after[min(found, 4)]++);
        last = max(last, N);
        if (never++ < 3) printf("N=%d", N), print(t);
      });
  printf("%s, %d<=N<=%d, %d<=d<=%d: locks %ld, by slides %ld %ld %ld %ld, "
         "more %ld, not found %ld, last at N=%d\n",
         orderName[order], lo, hi, dlo, dhi, trees, after[0], after[1],
         after[2], after[3], after[4], never, last);
}

// ----------------------------------------------------- forests missing 1

static void listForests(int c, vector<int> up, uint64_t code,
                        vector<uint64_t>& all, vector<signed char>& isolated) {
  if (c == 1) {
    vector<int> size(N + 1);
    for (int z = 0; z <= N; z++) size[find(up, z)]++;
    int label = 0;
    for (int z = 0; z <= N; z++)
      if (size[z] == 1) label = z;
    all.push_back(code), isolated.push_back(label);
    return;
  }
  for (int a = 0; a + c <= N; a++) {
    vector<int> next = up;
    int i = find(next, a), j = find(next, a + c);
    if (i == j) continue;
    next[i] = j;
    listForests(c - 1, next, code | uint64_t(a) << 4 * (c - 2), all, isolated);
  }
}

static void forests() {
  vector<uint64_t> all;
  vector<signed char> isolated;  // 0 if there is no isolated label
  vector<int> up(N + 1);
  iota(up.begin(), up.end(), 0);
  listForests(N, up, 0, all, isolated);
  vector<int> group(all.size());
  iota(group.begin(), group.end(), 0);
  vector<pair<uint64_t, int>> sorted(all.size());
  for (int k = 2; k < N; k++) {
    for (size_t i = 0; i < all.size(); i++)
      sorted[i] = {all[i] & ~(uint64_t(15) << 4 * (k - 2)), int(i)};
    sort(sorted.begin(), sorted.end());
    for (size_t i = 0, j; i < all.size(); i = j) {
      map<int, int> first;  // one forest for each isolated label
      for (j = i; j < all.size() && sorted[j].first == sorted[i].first; j++) {
        int f = sorted[j].second;
        auto [at, fresh] = first.insert({isolated[f], f});
        if (!fresh) group[find(group, f)] = find(group, at->second);
      }
      if (first.count(0))
        for (auto& entry : first)
          group[find(group, entry.second)] = find(group, first[0]);
    }
  }
  long components = 0;
  for (size_t i = 0; i < all.size(); i++) components += group[i] == int(i);
  printf("N=%d: forests %zu, components %ld\n", N, all.size(), components);
}

// --------------------------------------- contradictions in the third tree

static bool contradiction(const Tree& t) {
  for (int k = 2; k < N; k++) {
    if (k == E) continue;
    Parts parts(t, k);
    if (k == Y - X && parts.size[0] > 1 && parts.size[1] > 1) return true;
    if (separates(parts, k)) return true;
  }
  return false;
}

static void cuts(int only) {
  D = 1;
  for (E = 2; E < N; E++) {
    if (only && E != only) continue;
    long trees = 0, without = 0, number = 0, never = 0;
    for (X = 1; X < N; X++)
      for (Y = X + 1; Y < N; Y++) {
        if (!isLock()) continue;
        auto all = thirdTrees();
        auto group = classesOf(all);
        vector<char> good(all.size());
        for (size_t i = 0; i < all.size(); i++) {
          bool now = contradiction(all[i]);
          trees++, without += !now;
          if (now) good[group[i]] = true;
        }
        for (size_t i = 0; i < all.size(); i++)
          if (group[i] == int(i)) {
            number++;
            if (!good[i] && never++ < 2) print(all[i]);
          }
      }
    printf("N=%d e=%d: locks %ld, without %ld, classes %ld, without %ld\n", N,
           E, trees, without, number, never);
  }
}

static void randomCuts(int seed, int lo, int hi, int only, double seconds) {
  long after[6] = {};  // by the number of slides, 5: not found
  int last = 0;        // the largest N where nothing was found
  auto search = [&](const Tree& t) {
    int found = contradiction(t) ? 0 : 5;
    vector<Tree> now{t};
    set<Tree> seen{t};
    for (int depth = 1; depth <= 4 && found == 5; depth++) {
      vector<Tree> next;
      for (const Tree& s : now) {
        slides(s, [&](const Tree& r) {
          if (found < 5 || !seen.insert(r).second) return;
          next.push_back(r);
          if (contradiction(r)) found = depth;
        });
        if (found < 5 || next.size() > 20000) break;
      }
      now = next;
    }
    after[found]++;
    if (found == 5) last = max(last, N);
  };
  long trees = randomTrees(seed, lo, hi, 1, 1, only, seconds, search);
  printf("%d<=N<=%d e=%d: locks %ld, by slides %ld %ld %ld %ld %ld, "
         "not found %ld, last at N=%d\n",
         lo, hi, only, trees, after[0], after[1], after[2], after[3], after[4],
         after[5], last);
}

static void spoke() {
  long trees = 0, with = 0, fixed = 0, without = 0, left = 0;
  D = 1, E = 2;
  for (X = 1; X < N; X++)
    for (Y = X + 3; 2 * Y <= N; Y++) {
      if (!isLock()) continue;
      auto all = thirdTrees();
      int k = N - Y + 1;
      auto slidable = [&](const Tree& t) {
        bool found = false;
        Parts parts(t, k);
        for (int a = 0; a + k <= N; a++)
          if (a != t[k] && parts.at[a] + parts.at[a + k] == 1) found = true;
        return found;
      };
      auto settled = [&](const Tree& t) {
        return t[k] != Y - 1 || slidable(t) || contradiction(t);
      };
      for (const Tree& t : all) {
        trees++;
        if (t[k] != Y - 1) continue;
        with++;
        if (slidable(t)) continue;
        fixed++;
        if (contradiction(t)) continue;
        without++;
        bool found = false;
        slides(t, [&](const Tree& s) { found = found || settled(s); });
        if (!found) left++, print(t);
      }
    }
  printf("N=%d: locks %ld, with the spoke %ld, not slidable %ld, "
         "no contradiction %ld, nor after one slide %ld\n",
         N, trees, with, fixed, without, left);
}

int main(int argc, char** argv) {
  string mode = argc > 1 ? argv[1] : "";
  auto arg = [&](int i) { return argc > i ? atoi(argv[i]) : 0; };
  if (mode == "randlemmas" && argc > 5) {
    long trees = randomTrees(arg(2), arg(3), arg(4), 1, 1, 0, atof(argv[5]),
                             [](const Tree& t) { checkLemmas(t); });
    printf("%d<=N<=%d: locks %ld\n", arg(3), arg(4), trees);
    return report();
  }
  if (mode == "randcuts" && argc > 6) {
    randomCuts(arg(2), arg(3), arg(4), arg(5), atof(argv[6]));
    return 0;
  }
  if (mode == "randorder" && argc > 8 && arg(2) >= 0 && arg(2) < ORDERS) {
    onlyGap = arg(9), bias = arg(10);
    randomOrder(arg(2), arg(3), arg(4), arg(5), arg(6), arg(7), atof(argv[8]));
    return 0;
  }
  N = arg(2);
  if (N < 3 || N > 16) {
    puts("See the comment at the top of this file for the usage.");
    return 1;
  }
  if (mode == "orders") orders(argc > 4 ? arg(3) : 1, argc > 4 ? arg(4) : N);
  if (mode == "rounds") rounds();
  if (mode == "larger") larger(arg(3));
  if (mode == "lemmas") return lemmas();
  if (mode == "forests") forests();
  if (mode == "cuts") cuts(arg(3));
  if (mode == "spoke") spoke();
  return 0;
}
