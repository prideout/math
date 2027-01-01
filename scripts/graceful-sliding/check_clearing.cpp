// Clearing the last label, and hooks in wide staircases, for the graceful
// sliding conjecture. See workbook/graceful-sliding/staircases.md, "Smaller
// outer intervals" and "Wide staircases".
//
//   check_clearing all L R M
//   check_clearing rigid KIND SEED LO HI SECONDS
//   check_clearing systems ONE L R M
//   check_clearing sample ONE SEED M MOST LO HI SECONDS
//
// The free labels are 1,...,M. The labels 1-L,...,0 and M+1,...,M+R belong to
// one root, which a staircase of longer edges connects.
//
// `all` lists all trees with one edge of each length 1,...,M. Let R>=2. It
// tests whether slides that never add an edge at Z=M+R lead to a tree with no
// edge at Z, or with the edge of length M at {0,M} or {1,M+1}. It reports the
// trees from which this is impossible. It also reports the trees from which
// such slides do not even lead to at most one edge at Z or to these positions.
//
// `rigid` looks for exceptions in larger cases. It takes a set S of lengths and
// trees where exactly the edges with lengths in S are at Z. It changes the tree
// at random, so that no edge at Z can slide away and few slides lead to a tree
// where one can. Then it searches for the least number of slides of the other
// edges, without using Z, to a tree where an edge at Z can slide away, or the
// edge of length M to one of the two positions. KIND is 0 for L+R>=4, 1 for
// L=1, R=2 and |S|>=2, and 2 for L=1 and R=2. Searches stop after 60,000 trees.
//
// The last two modes treat a more general system. The free labels are divided
// into two nonempty sets U and Y, and C is a set of |U| lengths below M. The
// trees connect the root and U with one edge of each length in C. Such a tree
// grows if a pair of length c joins the branch F below the edge of length c to
// Y, for some c in C. It has a hook if a pair of length c joins F to the root,
// where c=M-y with y in Y and M in U, or c=y-1 with y in Y and 1 in U.
// With ONE=0 both 1 and M are in U. With ONE=1 only M is in U.
//
// `systems` takes all such systems for given L, R, M. `sample` takes random
// ones with |U| at most MOST and L+R between LO and HI. Both report the systems
// that have a tree from which no slides lead to growth, and the number of
// slides from each tree to the nearest tree that grows or has a hook.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <numeric>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

using Set = uint64_t;
constexpr int SIZE = 64;
static int L, R, M;
static mt19937_64 rng;
static int pick(int n) { return int(rng() % n); }
static int node(int y) { return y < 1 || y > M ? 0 : y; }
static bool has(Set s, int y) { return s >> y & 1; }

// Lower ends of the edges. Entry 0 and unused lengths are 0.
struct Tree {
  int8_t x[SIZE];
  bool operator==(const Tree& t) const { return !memcmp(x, t.x, SIZE); }
};
struct Hash {
  size_t operator()(const Tree& t) const {
    uint64_t h = 0, w;
    for (int i = 0; i < SIZE; i += 8) {
      memcpy(&w, t.x + i, 8);
      h = (h ^ w) * 0x9E3779B97F4A7C15ull;
      h ^= h >> 29;
    }
    return h;
  }
};
struct Timer {
  chrono::steady_clock::time_point start = chrono::steady_clock::now();
  double operator()() const {
    auto t = chrono::steady_clock::now() - start;
    return chrono::duration<double>(t).count();
  }
};
static void print(const Tree& t, const vector<int>& lengths) {
  printf("  L=%d R=%d M=%d:", L, R, M);
  for (int c : lengths) printf(" %d-%d", t.x[c], t.x[c] + c);
  puts("");
}

// The labels below the edge of each length. The root is node 0.
static void branches(const Tree& t, const vector<int>& lengths, Set* below) {
  int head[SIZE], next[2 * SIZE], to[2 * SIZE], by[2 * SIZE], k = 0;
  memset(head, -1, sizeof head);
  for (int c : lengths) {
    int a = node(t.x[c]), b = node(t.x[c] + c);
    to[k] = b, by[k] = c, next[k] = head[a], head[a] = k++;
    to[k] = a, by[k] = c, next[k] = head[b], head[b] = k++;
  }
  int order[SIZE] = {0}, parent[SIZE], up[SIZE] = {0}, n = 1;
  for (int i = 0; i < n; i++)
    for (int v = order[i], e = head[v]; e >= 0; e = next[e])
      if (!v || by[e] != up[v])
        parent[to[e]] = v, up[to[e]] = by[e], order[n++] = to[e];
  Set s[SIZE];
  for (int i = 0; i < n; i++) s[order[i]] = Set(1) << order[i];
  for (int i = n - 1; i > 0; i--) {
    int v = order[i];
    below[up[v]] = s[v];
    s[parent[v]] |= s[v];
  }
}
// Calls f(x) for all other positions of the edge of length c, up to `last`.
template <class F>
static void slides(const Tree& t, const Set* below, int c, int last, F f) {
  for (int x = 1 - L; x + c <= last; x++)
    if (x != t.x[c] && has(below[c], node(x)) != has(below[c], node(x + c)))
      f(x);
}

// ---------------------------------------------------------------- all trees
static uint64_t pack(const Tree& t) {
  uint64_t u = 0;
  for (int c = 1; c <= M; c++) u = u << 5 | uint64_t(t.x[c] + L - 1);
  return u;
}
static Tree unpack(uint64_t u) {
  Tree t{};
  for (int c = M; c; c--, u >>= 5) t.x[c] = int8_t((u & 31) - L + 1);
  return t;
}
static void list(int c, Tree& t, int* up, vector<uint64_t>& all) {
  if (!c) {
    all.push_back(pack(t));
    return;
  }
  for (int x = 1 - L; x + c <= M + R; x++) {
    int a = node(x), b = node(x + c);
    while (up[a] != a) a = up[a];
    while (up[b] != b) b = up[b];
    if (a == b) continue;
    up[a] = b, t.x[c] = int8_t(x);
    list(c - 1, t, up, all);
    up[a] = a;
  }
}
static int atLast(const Tree& t) {
  int n = 0;
  for (int c = 1; c <= M; c++) n += t.x[c] + c == M + R;
  return n;
}
static void allTrees() {
  if (M > 12 || L + M + R > 32) exit(puts("too large"));
  vector<int> lengths(M);
  iota(lengths.begin(), lengths.end(), 1);
  vector<uint64_t> all;
  Tree t{};
  int up[SIZE];
  iota(up, up + SIZE, 0);
  list(M, t, up, all);
  size_t n = all.size(), cap = 1;
  while (cap < 2 * n) cap *= 2;
  vector<uint32_t> table(cap, ~0u);
  auto slot = [&](uint64_t u) {
    uint64_t h = u * 0x9E3779B97F4A7C15ull;
    h = (h ^ h >> 29) * 0xBF58476D1CE4E5B9ull;
    return size_t(h >> 31) & (cap - 1);
  };
  for (size_t i = 0; i < n; i++) {
    size_t k = slot(all[i]);
    while (table[k] != ~0u) k = (k + 1) & (cap - 1);
    table[k] = uint32_t(i);
  }
  auto find = [&](uint64_t u) {
    size_t k = slot(u);
    while (all[table[k]] != u) k = (k + 1) & (cap - 1);
    return table[k];
  };
  // Trees with at most `most` edges at Z, or the longest edge in place, are
  // targets. Go backwards, so the number of these edges may not decrease.
  auto stuck = [&](int most, size_t& targets) {
    vector<bool> seen(n);
    vector<uint32_t> queue;
    for (size_t i = 0; i < n; i++) {
      Tree s = unpack(all[i]);
      if (s.x[M] == 0 || s.x[M] == 1 || atLast(s) <= most)
        seen[i] = true, queue.push_back(uint32_t(i));
    }
    targets = queue.size();
    for (size_t i = 0; i < queue.size(); i++) {
      Tree s = unpack(all[queue[i]]);
      int old = atLast(s);
      Set below[SIZE];
      branches(s, lengths, below);
      for (int c = 1; c <= M; c++)
        slides(s, below, c, M + R, [&](int x) {
          Tree r = s;
          r.x[c] = int8_t(x);
          if (atLast(r) < old) return;
          uint32_t j = find(pack(r));
          if (!seen[j]) seen[j] = true, queue.push_back(j);
        });
    }
    return n - queue.size();
  };
  size_t none, one;
  size_t bad = stuck(0, none), bad1 = stuck(1, one);
  printf("L=%d R=%d M=%d: %zu trees; %zu targets, %zu cannot be cleared; %zu "
         "with at most one edge at %d or in place, %zu cannot reach them\n",
         L, R, M, n, none, bad, one, M + R, bad1);
}

// -------------------------------------------------------- rigid edges at Z
static Set fixedSet;
static vector<int> allLengths;
// The slides of the edges at Z, and of the longest edge to its positions.
static int escapes(const Tree& t, const Set* below) {
  int n = 0;
  for (int c = 1; c <= M; c++)
    if (has(fixedSet, c)) slides(t, below, c, M + R - 1, [&](int) { n++; });
  if (!has(fixedSet, M)) n += has(below[M], 1) + has(below[M], M);
  return n;
}
template <class F>
static void neighbors(const Tree& t, const Set* below, F f) {
  for (int c = 1; c <= M; c++)
    if (!has(fixedSet, c))
      slides(t, below, c, M + R - 1, [&](int x) {
        Tree s = t;
        s.x[c] = int8_t(x);
        f(s);
      });
}
static double energy(const Tree& t) {
  Set below[SIZE];
  branches(t, allLengths, below);
  int e = escapes(t, below), near = 0;
  if (e) return 8 + e;
  neighbors(t, below, [&](const Tree& s) {
    Set b[SIZE];
    branches(s, allLengths, b);
    near += escapes(s, b) > 0;
  });
  return log2(1. + near);
}
static int nearest(const Tree& start) {
  unordered_map<Tree, int, Hash> depth = {{start, 0}};
  vector<Tree> queue = {start};
  bool full = false;
  for (size_t i = 0; i < queue.size(); i++) {
    Tree t = queue[i];
    int d = depth[t];
    Set below[SIZE];
    branches(t, allLengths, below);
    if (escapes(t, below)) return d;
    if (queue.size() > 60000) {
      full = true;
      continue;
    }
    neighbors(t, below, [&](const Tree& s) {
      if (depth.emplace(s, d + 1).second) queue.push_back(s);
    });
  }
  return full ? -2 : -1;
}
static bool connects(const Tree& t) {
  int up[SIZE];
  iota(up, up + M + 1, 0);
  for (int c = 1; c <= M; c++) {
    int a = node(t.x[c]), b = node(t.x[c] + c);
    while (up[a] != a) a = up[a];
    while (up[b] != b) b = up[b];
    if (a == b) return false;
    up[a] = b;
  }
  return true;
}
// A random set S that satisfies the conditions in the workbook.
static bool choose(int kind) {
  int z = M + R, low = max(L + 1, R);
  int want = max(1 + pick(5), kind == 1 ? 2 : 1);
  vector<int> s;
  if (kind) s.push_back(M);
  for (int i = 0; i < 60 && int(s.size()) < want; i++) {
    int c = low + pick(pick(2) ? M - low + 1 : (M - low) / 2 + 1);
    bool ok = z % c >= 1 && z % c <= c - L;
    for (int d : s) ok = ok && d != c && lcm(c, d) >= z;
    if (ok) s.push_back(c);
  }
  fixedSet = 0;
  for (int c : s) fixedSet |= Set(1) << c;
  return int(s.size()) >= (kind == 1 ? 2 : 1);
}
static bool randomTree(Tree& t) {
  int z = M + R, up[SIZE];
  auto top = [&](int a) {
    while (up[a] != a) a = up[a];
    return a;
  };
  for (int tries = 0; tries < 50; tries++) {
    t = Tree{};
    iota(up, up + M + 1, 0);
    bool ok = true;
    for (int c = 1; c <= M; c++)
      if (has(fixedSet, c)) t.x[c] = int8_t(z - c), up[node(z - c)] = top(0);
    for (int c = M; c && ok; c--) {
      if (has(fixedSet, c)) continue;
      int n = 0, best = 0;
      for (int x = 1 - L; x + c < z; x++)
        if (top(node(x)) != top(node(x + c)) && (c < M || (x != 0 && x != 1)))
          if (!pick(++n)) best = x;
      if (!n) ok = false;
      else t.x[c] = int8_t(best), up[top(node(best))] = top(node(best + c));
    }
    if (ok) return true;
  }
  return false;
}
static void change(Tree& t) {
  for (int tries = 0; tries < 20; tries++) {
    Tree s = t;
    for (int i = pick(3) ? 1 : 2 + pick(2); i > 0; i--) {
      int c;
      do c = 1 + pick(M);
      while (has(fixedSet, c));
      s.x[c] = int8_t(1 - L + pick(M + R - c + L - 1));
    }
    if (!has(fixedSet, M) && (s.x[M] == 0 || s.x[M] == 1)) continue;
    if (!connects(s)) continue;
    t = s;
    return;
  }
}
static void rigid(int kind, int lo, int hi, double seconds) {
  Timer time;
  long runs = 0, visits = 0;
  map<int, long> depth;
  while (time() < seconds) {
    M = lo + pick(hi - lo + 1);
    L = 1, R = 2;
    if (!kind) do {
        L = 1 + pick(min(M - 2, 10)), R = 2 + pick(min(M - 3, 9));
      } while (L + R < 4);
    if (L + R + M > 62 || !choose(kind)) continue;
    allLengths.resize(M);
    iota(allLengths.begin(), allLengths.end(), 1);
    Tree t;
    if (!randomTree(t)) continue;
    runs++;
    double e = energy(t);
    for (int i = 0; i < 2500 && time() < seconds; i++) {
      Tree s = t;
      change(s);
      double f = energy(s), heat = max(.1, 1.2 * (1 - i / 1500.));
      if (f > e && exp((e - f) / heat) < pick(1000000) / 1e6) continue;
      t = s, e = f;
      if (f < 8) visits++;
      if (f >= 2.5) continue;
      int d = nearest(t);
      depth[d]++;
      if (d < 0) {
        printf("%s, edges at %d:", d == -1 ? "stuck" : "open", M + R);
        for (int c = 1; c <= M; c++)
          if (has(fixedSet, c)) printf(" %d", c);
        print(t, allLengths);
        break;
      }
    }
  }
  printf("rigid %d %d<=M<=%d: %ld runs, %ld trees without an escape; slides to "
         "an escape",
         kind, lo, hi, runs, visits);
  for (auto& [d, n] : depth) printf(" %d:%ld", d, n);
  puts("");
}

// ------------------------------------------------- systems with U, Y and C
struct Totals {
  long systems = 0, trees = 0, bad = 0;
  map<int, long> hooks;
  map<int, pair<long, long>> bySum;
};
static int shown = 0;
static void test(Set U, const vector<int>& C, Totals& total, size_t most) {
  Set Y = ((Set(2) << M) - 2) & ~U;
  int k = int(C.size());
  // Keep one position for each pair of nodes.
  vector<vector<int>> place(k);
  for (int i = 0; i < k; i++)
    for (int x = 1 - L; x + C[i] <= M + R; x++) {
      int a = node(x), b = node(x + C[i]);
      bool ok = a != b && !has(Y, a) && !has(Y, b);
      for (int y : place[i]) ok = ok && (node(y) != a || node(y + C[i]) != b);
      if (ok) place[i].push_back(x);
    }
  vector<Tree> all;
  Tree t{};
  int up[SIZE];
  iota(up, up + SIZE, 0);
  function<void(int)> build = [&](int i) {
    if (all.size() > most) return;
    if (i == k) {
      all.push_back(t);
      return;
    }
    for (int x : place[i]) {
      int a = node(x), b = node(x + C[i]);
      while (up[a] != a) a = up[a];
      while (up[b] != b) b = up[b];
      if (a == b) continue;
      up[a] = b, t.x[C[i]] = int8_t(x);
      build(i + 1);
      up[a] = a;
    }
  };
  build(0);
  if (all.empty() || all.size() > most) return;
  size_t n = all.size();
  total.systems++, total.trees += n;
  total.bySum[L + R].second++;
  unordered_map<Tree, int, Hash> id;
  for (size_t i = 0; i < n; i++) id[all[i]] = int(i);
  vector<vector<int>> next(n);
  vector<int> grown(n, -1), hooked(n, -1), q1, q2;
  for (size_t i = 0; i < n; i++) {
    Set below[SIZE];
    branches(all[i], C, below);
    bool grows = false, hook = false;
    for (int j = 0; j < k; j++) {
      int c = C[j];
      Set f = below[c];
      grows = grows || ((f << c | f >> c) & Y);
      bool high = has(U, M) && has(Y, M - c);
      bool low = has(U, 1) && has(Y, c + 1);
      for (int z = 1; z <= M && (high || low); z++)
        if (has(f, z))
          hook = hook || (z + c > M && z + c <= M + R) ||
                 (z - c < 1 && z - c > -L);
      Tree s = all[i];
      for (int x : place[j])
        if (x != all[i].x[c] && has(f, node(x)) != has(f, node(x + c)))
          s.x[c] = int8_t(x), next[i].push_back(id.at(s));
    }
    if (grows) grown[i] = 0, q1.push_back(int(i));
    if (hook || grows) hooked[i] = 0, q2.push_back(int(i));
  }
  auto spread = [&](vector<int>& depth, vector<int>& queue) {
    for (size_t i = 0; i < queue.size(); i++)
      for (int j : next[queue[i]])
        if (depth[j] < 0) depth[j] = depth[queue[i]] + 1, queue.push_back(j);
  };
  spread(grown, q1);
  spread(hooked, q2);
  for (int d : hooked) total.hooks[d]++;
  if (q1.size() == n) return;
  total.bad++, total.bySum[L + R].first++;
  if (shown++ < 3) print(all[find(grown.begin(), grown.end(), -1) -
                             grown.begin()], C);
}
static void report(const string& name, const Totals& total) {
  printf("%s: %ld systems, %ld trees, %ld systems with trees that cannot grow; "
         "slides to growth or a hook",
         name.c_str(), total.systems, total.trees, total.bad);
  for (auto& [d, n] : total.hooks) printf(" %d:%ld", d, n);
  printf("; by L+R");
  for (auto& [s, p] : total.bySum) printf(" %d:%ld/%ld", s, p.first, p.second);
  puts("");
}

int main(int argc, char** argv) {
  string mode = argc > 1 ? argv[1] : "";
  auto arg = [&](int i) { return atoi(argv[i]); };
  if (mode == "all" && argc == 5) {
    L = arg(2), R = arg(3), M = arg(4);
    allTrees();
  } else if (mode == "rigid" && argc == 7) {
    rng.seed(arg(3));
    rigid(arg(2), arg(4), arg(5), atof(argv[6]));
  } else if (mode == "systems" && argc == 6) {
    L = arg(3), R = arg(4), M = arg(5);
    Totals total;
    for (Set U = Set(1) << M; U < Set(2) << M; U += 2) {
      if (has(U, 1) == (arg(2) == 1)) continue;
      int k = __builtin_popcountll(U);
      for (Set s = 0; s < Set(1) << M; s += 2) {
        if (__builtin_popcountll(s) != k || k == M) continue;
        vector<int> C;
        for (int c = 1; c < M; c++)
          if (has(s, c)) C.push_back(c);
        test(U, C, total, ~size_t(0));
      }
    }
    report("L=" + to_string(L) + " R=" + to_string(R) + " M=" + to_string(M),
           total);
  } else if (mode == "sample" && argc == 9) {
    rng.seed(arg(3));
    M = arg(4);
    int most = arg(5), lo = arg(6), hi = arg(7);
    Timer time;
    Totals total;
    vector<int> labels(M - 2), lengths(M - 1);
    while (time() < atof(argv[8])) {
      int sum = lo + pick(hi - lo + 1);
      L = 1 + pick(sum - 1), R = sum - L;
      if (L > M - 1 || R > M - 1) continue;
      int k = 3 + pick(most - 2);
      iota(labels.begin(), labels.end(), 2);
      iota(lengths.begin(), lengths.end(), 1);
      shuffle(labels.begin(), labels.end(), rng);
      shuffle(lengths.begin(), lengths.end(), rng);
      Set U = Set(1) << M | (arg(2) == 1 ? 0 : 2);
      for (int i = 0; __builtin_popcountll(U) < k; i++)
        U |= Set(1) << labels[i];
      vector<int> C(lengths.begin(), lengths.begin() + k);
      sort(C.begin(), C.end());
      test(U, C, total, 200000);
    }
    report("M=" + to_string(M), total);
  } else {
    puts("see the comment at the top of this file");
    return 1;
  }
}
