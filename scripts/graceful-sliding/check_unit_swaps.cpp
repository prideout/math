// Opening locks of any shape by slides of a few lengths, together with swaps
// that involve the unit edge, for the graceful sliding conjecture. See
// workbook/graceful-sliding/unit-edge.md, "Only swaps with the unit edge".
//
//   check_unit_swaps all N [MOD REST]
//   check_unit_swaps random SEED LO HI SECONDS [BIAS]
//   check_unit_swaps climb SEED LO HI SECONDS
//   check_unit_swaps slides SEED LO HI SECONDS [BIAS]
//   check_unit_swaps leaves LO HI
//   check_unit_swaps classes N
//   check_unit_swaps exchange SEED LO HI SECONDS
//
// Deleting the edges of lengths d<e of a tree leaves three parts. If slides of
// d and e alone do not join all completions of this forest, it is a lock. Now
// free some further lengths. What slides of the free lengths can do depends
// only on which of the remaining parts are joined by each length. A unit swap
// exchanges the lengths 1 and l of two leaves, where l is another free length.
//
// `all` lists all trees and all d<e, without those locks that are themselves a
// unit swap (d=1 and two parts with one label). It counts the locks that do not
// open by unit swaps and slides of 1,d,e and up to 0,1,2 additional lengths. It
// counts each lock once. With MOD and REST it only takes each MOD-th tree.
//
// `random` does this for random trees and up to three additional lengths, which
// it needs only rarely. BIAS 0 places each edge at random, longest first. BIAS 1
// prefers the lowest position, 2 the lowest or the highest, 3 an edge at N/2,
// and 4 an edge at a label of large degree.
// `slides` is the same without swaps, and for all locks.
//
// `climb` changes random trees step by step to lower the number of pairs i<j of
// additional lengths that open the lock, and reports the least number found.
//
// `leaves` takes all N,x,y,d,e with d>=2 that admit a lock with the ends
// {x},{y}, and all labels b. It supposes that b is a leaf of the third tree on
// the unit edge, and checks that unit swaps and slides of 1,d,e open the lock
// exactly in the cases that the theorem lists.
//
// `classes` lists the third trees T for d>=2, and counts the classes under
// slides inside T that have no unit leaf, and no unit leaf as in the theorem.
//
// `exchange` takes random trees with a leaf on length l and a branch on the
// unit edge, and replays the moves of the exchange lemma for every cut that
// satisfies its conditions.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

static int N;
static mt19937 rng;
typedef vector<int> Tree;  // t[c] is the lower end of the edge of length c

static int find(vector<int>& up, int y) {
  while (up[y] != y) y = up[y] = up[up[y]];
  return y;
}
static bool isTree(const Tree& t) {
  vector<int> up(N + 1);
  iota(up.begin(), up.end(), 0);
  for (int c = 1; c <= N; c++) {
    if (t[c] < 0 || t[c] + c > N) return false;
    int a = find(up, t[c]), b = find(up, t[c] + c);
    if (a == b) return false;
    up[a] = b;
  }
  return true;
}

// ------------------------------------------------- moving a few edges

typedef pair<signed char, signed char> Join;
typedef vector<Join> State;

// The parts 0..n-1, of which the first `large` have more than one label, and
// the joins of each free length.
struct Moves {
  int n, large;
  vector<set<Join>> joins;
  int unit = -1;  // index of length 1 if swaps are allowed
  bool tree(const State& s) const {
    int up[10];
    for (int i = 0; i < n; i++) up[i] = i;
    auto root = [&](int y) {
      while (up[y] != y) y = up[y];
      return y;
    };
    for (Join j : s) {
      int a = root(j.first), b = root(j.second);
      if (a == b) return false;
      up[a] = b;
    }
    return true;
  }
  set<State> reach(const State& start) const {
    set<State> seen{start};
    vector<State> todo{start};
    auto add = [&](const State& s) {
      if (tree(s) && seen.insert(s).second) todo.push_back(s);
    };
    int m = joins.size();
    while (!todo.empty()) {
      State s = todo.back();
      todo.pop_back();
      for (int c = 0; c < m; c++) {
        State t = s;
        for (Join j : joins[c]) t[c] = j, add(t);
      }
      for (int c = 0; unit >= 0 && c < m; c++) {
        if (c == unit) continue;
        int degree[10] = {};
        for (int r = 0; r < m; r++)
          if (r != c && r != unit) degree[s[r].first]++, degree[s[r].second]++;
        int alone = 0;
        bool labels = true;
        for (int i = 0; i < n; i++)
          if (!degree[i]) alone++, labels &= i >= large;
        if (alone != 2 || !labels) continue;
        State t = s;
        for (Join a : joins[unit])
          for (Join b : joins[c]) t[unit] = a, t[c] = b, add(t);
      }
    }
    return seen;
  }
};

static Join join(int a, int b) {
  return Join(min(a, b), max(a, b));
}

static unordered_map<string, bool> known;

// Do moves of the lengths in `free`, whose last two entries are d,e, join all
// completions of the forest without d,e?
static bool opens(const Tree& t, const vector<int>& free, bool swaps) {
  vector<char> moving(N + 1);
  for (int c : free) moving[c] = 1;
  vector<vector<int>> next(N + 1), parts;
  for (int c = 1; c <= N; c++)
    if (!moving[c])
      next[t[c]].push_back(t[c] + c), next[t[c] + c].push_back(t[c]);
  vector<int> at(N + 1, -1);
  for (int z = 0; z <= N; z++) {
    if (at[z] >= 0) continue;
    vector<int> q{z};
    at[z] = parts.size();
    for (size_t h = 0; h < q.size(); h++)
      for (int w : next[q[h]])
        if (at[w] < 0) at[w] = parts.size(), q.push_back(w);
    parts.push_back(q);
  }
  Moves p;
  p.n = parts.size();
  vector<int> place(p.n);
  p.large = 0;
  for (int i = 0; i < p.n; i++)
    if (parts[i].size() > 1) place[i] = p.large++;
  for (int i = 0, k = p.large; i < p.n; i++)
    if (parts[i].size() == 1) place[i] = k++;
  for (int& z : at) z = place[z];
  int m = free.size();
  p.joins.resize(m);
  State start(m);
  for (int i = 0; i < m; i++) {
    int c = free[i];
    if (swaps && c == 1) p.unit = i;
    for (int a = 0; a + c <= N; a++)
      if (at[a] != at[a + c]) p.joins[i].insert(join(at[a], at[a + c]));
    start[i] = join(at[t[c]], at[t[c] + c]);
  }
  string key{char('0' + p.large), char('0' + m), char('1' + p.unit)};
  for (auto& set : p.joins) {
    for (Join j : set) key += char('0' + 8 * j.first + j.second);
    key += '|';
  }
  for (Join j : start) key += char('0' + 8 * j.first + j.second);
  auto old = known.find(key);
  if (old != known.end()) return old->second;
  if (known.size() > 3000000) known.clear();
  auto seen = p.reach(start);
  bool all = true;
  State s = start;
  for (Join a : p.joins[m - 2])
    for (Join b : p.joins[m - 1]) {
      s[m - 2] = a, s[m - 1] = b;
      if (p.tree(s) && !seen.count(s)) all = false;
    }
  return known[key] = all;
}

// The least number of additional lengths that open the lock, or most+1. If
// count is given, instead count the choices of `most` lengths that open it.
static int needed(const Tree& t, int d, int e, bool swaps, int most,
                  int* count = nullptr) {
  vector<int> base, rest;
  if (swaps && d > 1) base.push_back(1);
  for (int c = swaps ? 2 : 1; c < N; c++)
    if (c != d && c != e) rest.push_back(c);
  auto test = [&](vector<int> extra) {
    vector<int> free = base;
    free.insert(free.end(), extra.begin(), extra.end());
    free.push_back(d), free.push_back(e);
    return opens(t, free, swaps);
  };
  int m = rest.size();
  if (count) {
    *count = 0;
    for (int a = 0; a < m; a++)
      for (int b = 0; b < a; b++) *count += test({rest[b], rest[a]});
    return 0;
  }
  if (!base.empty() && test({})) return 0;
  for (int a = 0; a < m; a++)
    if (test({rest[a]})) return 1;
  for (int a = 0; a < m && most >= 2; a++)
    for (int b = 0; b < a; b++)
      if (test({rest[b], rest[a]})) return 2;
  for (int a = 0; a < m && most >= 3; a++)
    for (int b = 0; b < a; b++)
      for (int c = 0; c < b; c++)
        if (test({rest[c], rest[b], rest[a]})) return 3;
  return most + 1;
}

// The number of parts with one label after deleting lengths d,e.
static int singles(const Tree& t, int d, int e) {
  vector<int> degree(N + 1);
  for (int c = 1; c <= N; c++)
    if (c != d && c != e) degree[t[c]]++, degree[t[c] + c]++;
  return count(degree.begin(), degree.end(), 0);
}

// Is this a lock that we consider?
static bool isLock(const Tree& t, int d, int e, bool swaps) {
  if (swaps && d == 1 && singles(t, d, e) >= 2) return false;
  return !opens(t, {d, e}, false);
}

static void print(const Tree& t, int d, int e) {
  printf("  N=%d d=%d e=%d:", N, d, e);
  for (int c = 1; c <= N; c++) printf(" %d", t[c]);
  puts("");
}

struct Tally {
  map<array<int, 2>, array<long, 5>> by;
  int most, shown = 0;
  void add(const Tree& t, int d, int e, bool swaps) {
    auto& r = by[{d == 1 ? 1 : 2, min(singles(t, d, e), 2)}];
    int k = needed(t, d, e, swaps, most);
    r[0]++;
    for (int i = 0; i < k; i++) r[i + 1]++;
    if (k > most && shown++ < 2) print(t, d, e);
  }
  void show() {
    for (auto& [key, r] : by) {
      printf("  d%s, %d singletons: locks %ld", key[0] == 1 ? "=1" : ">1",
             key[1], r[0]);
      if (most < 3 && key[0] > 1) printf(", not by 1,d,e %ld", r[1]);
      printf(", nor with one more %ld", r[2]);
      for (int k = 2; k <= most; k++) printf(", %d more %ld", k, r[k + 1]);
      puts("");
    }
  }
};

// ------------------------------------------------- all and random trees

template <class F>
static void allTrees(int c, vector<int> up, Tree& t, F& f) {
  if (c == 0) return f(t);
  for (int a = 0; a + c <= N; a++) {
    int u = find(up, a), v = find(up, a + c);
    if (u == v) continue;
    vector<int> next = up;
    next[u] = v;
    t[c] = a;
    allTrees(c - 1, next, t, f);
  }
}

static void all(int mod, int rest) {
  Tally tally;
  tally.most = 2;
  long trees = 0;
  Tree t(N + 1);
  vector<int> up(N + 1);
  iota(up.begin(), up.end(), 0);
  auto visit = [&](const Tree& t) {
    if (trees++ % mod != rest) return;
    for (int d = 1; d < N; d++)
      for (int e = d + 1; e < N; e++) {
        // only the first completion
        bool first = true;
        Tree s = t;
        for (int a = 0; a <= t[d] && first; a++)
          for (int b = 0; b + e <= N && first; b++) {
            if (a == t[d] && b >= t[e]) break;
            s[d] = a, s[e] = b;
            first = !isTree(s);
          }
        if (first && isLock(t, d, e, true)) tally.add(t, d, e, true);
      }
  };
  allTrees(N, up, t, visit);
  printf("N=%d, %ld trees\n", N, trees);
  tally.show();
}

static bool randomTree(Tree& t, int bias) {
  t.assign(N + 1, 0);
  vector<int> up(N + 1), degree(N + 1);
  iota(up.begin(), up.end(), 0);
  for (int c = N; c >= 1; c--) {
    vector<int> spots;
    for (int a = 0; a + c <= N; a++)
      if (find(up, a) != find(up, a + c)) spots.push_back(a);
    if (spots.empty()) return false;
    int k = rng() % spots.size();
    if (bias == 1 && rng() % 4) k = 0;
    if (bias == 2) k = rng() % 2 ? 0 : spots.size() - 1;
    if (bias == 3 && rng() % 5)
      for (size_t i = 0; i < spots.size(); i++)
        if (spots[i] == N / 2 || spots[i] + c == N / 2) k = i;
    if (bias == 4 && rng() % 5)
      for (size_t i = 0; i < spots.size(); i++) {
        auto top = [&](int a) { return max(degree[a], degree[a + c]); };
        if (top(spots[i]) > top(spots[k])) k = i;
      }
    t[c] = spots[k];
    degree[t[c]]++, degree[t[c] + c]++;
    up[find(up, t[c])] = find(up, t[c] + c);
  }
  return true;
}

struct Clock {
  chrono::steady_clock::time_point start = chrono::steady_clock::now();
  double seconds;
  bool running() const {
    return chrono::duration<double>(chrono::steady_clock::now() - start)
               .count() < seconds;
  }
};

static void randomLocks(int lo, int hi, double seconds, int bias, bool swaps) {
  Tally tally;
  tally.most = 3;
  for (Clock clock{.seconds = seconds}; clock.running();) {
    N = lo + rng() % (hi - lo + 1);
    Tree t;
    if (!randomTree(t, bias)) continue;
    for (int i = 0; i < 10; i++) {
      int d = rng() % 2 ? 1 : 1 + rng() % (N - 2), e = d + 1 + rng() % (N - 1 - d);
      if (isLock(t, d, e, swaps)) tally.add(t, d, e, swaps);
    }
  }
  printf("%d<=N<=%d, bias %d%s\n", lo, hi, bias, swaps ? "" : ", no swaps");
  tally.show();
}

static void climb(int lo, int hi, double seconds) {
  map<int, int> least;
  long runs = 0;
  for (Clock clock{.seconds = seconds}; clock.running();) {
    N = lo + rng() % (hi - lo + 1);
    Tree t;
    if (!randomTree(t, rng() % 5)) continue;
    int d = 1 + rng() % 3, e = d + 1 + rng() % (N - 1 - d), count;
    if (!isLock(t, d, e, true)) continue;
    runs++;
    needed(t, d, e, true, 2, &count);
    for (int fails = 0; fails < 60 && clock.running();) {
      Tree s = t;
      int d2 = d, e2 = e, count2;
      for (int k = 1 + rng() % 2; k > 0; k--) {
        int c = 1 + rng() % N;
        do s[c] = rng() % (N - c + 1);
        while (!isTree(s));
      }
      if (rng() % 6 == 0)
        d2 = 1 + rng() % (N - 2), e2 = d2 + 1 + rng() % (N - 1 - d2);
      fails++;
      if (!isLock(s, d2, e2, true)) continue;
      needed(s, d2, e2, true, 2, &count2);
      if (count2 > count) continue;
      if (count2 < count) fails = 0;
      t = s, d = d2, e = e2, count = count2;
    }
    if (!least.count(N) || count < least[N]) least[N] = count;
    if (count == 0) print(t, d, e);
  }
  printf("%ld climbs, least number of pairs i<j that open a lock:", runs);
  for (auto [n, c] : least) printf(" N=%d: %d", n, c);
  puts("");
}

// ------------------------------------------------- unit leaves of T

struct Lock {
  int x, y, d, e;
};
static bool inside(int z) {
  return 0 <= z && z <= N;
}
static int reach(int z) {
  return max(z, N - z);
}
static bool isLock(Lock k) {
  return reach(k.x) >= k.e && reach(k.y) >= k.e && abs(k.x - k.y) != k.d &&
         abs(k.x - k.y) != k.e;
}
// Is b the only label at distance l from z?
static bool only(int z, int l, int b) {
  for (int w : {z - l, z + l})
    if (inside(w) && w != b) return false;
  return true;
}

// The cases that the theorem excludes: 0 if none applies.
static int excluded(Lock k, int b) {
  auto [x, y, d, e] = k;
  if (reach(b) < d) return 1;
  if (abs(x - y) == 1) return 0;
  for (int i = 0; i < 2; i++, swap(x, y)) {
    int p = abs(b - x), q = abs(b - y);
    if (q == 1 || p == 1) continue;
    if (p == d && q == d && reach(b) < e) return 2;
    if (q == d || q == e) continue;
    if (p == e && only(b, e, x) && only(x, e, b)) return 3;
    if (p == d && only(b, d, x) && (reach(b) < e || only(x, d, b))) return 4;
  }
  return 0;
}

// Do unit swaps and slides of 1,d,e open the lock if b is a unit leaf of T?
static bool leafOpens(Lock k, int b) {
  Moves p;
  p.n = 4, p.large = 1, p.unit = 0;
  p.joins.resize(3);
  int token[4] = {-1, b, k.x, k.y}, length[3] = {1, k.d, k.e};
  auto at = [&](int z) { return z == b ? 1 : z == k.x ? 2 : z == k.y ? 3 : 0; };
  for (int c = 0; c < 3; c++)
    for (int i = 1; i < 4; i++)
      for (int w : {token[i] - length[c], token[i] + length[c]})
        if (inside(w)) p.joins[c].insert(join(i, at(w)));
  // x and y may hang from T-b or from b
  auto place = [&](int i, int c) {
    return p.joins[c].count(join(0, i)) ? join(0, i) : join(1, i);
  };
  State one{join(0, 1), place(2, 1), place(3, 2)};
  State two{join(0, 1), place(3, 1), place(2, 2)};
  return p.reach(one).count(two);
}

template <class F>
static void locks(F f) {
  for (int d = 2; d < N; d++)
    for (int e = d + 1; e < N; e++)
      for (int x = 1; x < N; x++)
        for (int y = x + 1; y < N; y++)
          if (isLock(Lock{x, y, d, e})) f(Lock{x, y, d, e});
}

static void leaves(int lo, int hi) {
  long cases = 0, by[5] = {}, wrong = 0, central = 0;
  int most = 0;
  for (N = lo; N <= hi; N++)
    locks([&](Lock k) {
      int bad = 0;
      for (int b = 1; b < N; b++) {
        if (b == k.x || b == k.y || (abs(b - k.x) == 1 && abs(b - k.y) == 1))
          continue;
        int why = excluded(k, b);
        cases++, by[why]++, bad += why > 0;
        wrong += leafOpens(k, b) != (why == 0);
      }
      bool middle = k.e <= k.x && k.y <= N - k.e;
      if (bad && (3 * k.e <= N || middle)) central++;
      if (2 * k.d <= N + 1) most = max(most, bad);
    });
  printf("%d<=N<=%d: %ld cases, excluded %ld %ld %ld %ld, wrong %ld\n", lo, hi,
         cases, by[1], by[2], by[3], by[4], wrong);
  printf("  locks with 3e<=N or e<=x,y<=N-e and an excluded label: %ld\n",
         central);
  printf("  most excluded labels for 2d<=N+1: %d\n", most);
}

static void classes() {
  long count = 0, none = 0, noneGood = 0, trees = 0, firstTrees = 0;
  locks([&](Lock k) {
    vector<Tree> list;
    Tree t(N + 1);
    vector<int> up(N + 1);
    iota(up.begin(), up.end(), 0);
    auto extend = [&](auto&& self, int c, vector<int> up) -> void {
      if (c == k.d || c == k.e) return self(self, c - 1, up);
      if (c == 0) return list.push_back(t);
      for (int a = 0; a + c <= N; a++) {
        if (a == k.x || a == k.y || a + c == k.x || a + c == k.y) continue;
        int u = find(up, a), v = find(up, a + c);
        if (u == v) continue;
        vector<int> next = up;
        next[u] = v, t[c] = a;
        self(self, c - 1, next);
        t[c] = 0;
      }
    };
    extend(extend, N, up);
    if (list.empty()) return;
    sort(list.begin(), list.end());
    int n = list.size();
    vector<int> group(n);
    iota(group.begin(), group.end(), 0);
    vector<char> leaf(n), good(n);
    for (int i = 0; i < n; i++) {
      for (int c = 1; c < N; c++) {
        if (c == k.d || c == k.e) continue;
        Tree s = list[i];
        for (int a = 0; a + c <= N; a++) {
          s[c] = a;
          auto j = lower_bound(list.begin(), list.end(), s);
          if (j != list.end() && *j == s)
            group[find(group, i)] = find(group, j - list.begin());
        }
      }
    }
    for (int i = 0; i < n; i++) {
      vector<int> degree(N + 1);
      for (int c = 1; c <= N; c++)
        if (c != k.d && c != k.e) degree[list[i][c]]++, degree[list[i][c] + c]++;
      bool now = false;
      for (int b : {list[i][1], list[i][1] + 1})
        if (degree[b] == 1) {
          leaf[find(group, i)] = 1;
          if (!excluded(k, b)) good[find(group, i)] = 1, now = true;
        }
      firstTrees += now;
    }
    trees += n;
    for (int i = 0; i < n; i++)
      if (find(group, i) == i) count++, none += !leaf[i], noneGood += !good[i];
  });
  printf("N=%d, d>=2: trees %ld, with a unit leaf as in the theorem %ld, "
         "classes %ld, without a unit leaf %ld, without one as in the theorem "
         "%ld\n", N, trees, firstTrees, count, none, noneGood);
}

// ------------------------------------------------- the exchange lemma

static void exchange(int lo, int hi, double seconds) {
  long cases[3] = {}, failed = 0;
  for (Clock clock{.seconds = seconds}; clock.running();) {
    N = lo + rng() % (hi - lo + 1);
    Tree t;
    if (!randomTree(t, rng() % 5)) continue;
    // the side of 0 after deleting lengths a,b; 0 if c is the label 0's side
    auto side = [&](int from, int a, int b) {
      vector<char> in(N + 1);
      vector<int> q{from};
      in[from] = 1;
      for (size_t h = 0; h < q.size(); h++)
        for (int c = 1; c <= N; c++) {
          if (c == a || c == b) continue;
          int u = t[c], v = t[c] + c;
          if (v == q[h]) swap(u, v);
          if (u == q[h] && !in[v]) in[v] = 1, q.push_back(v);
        }
      return in;
    };
    auto zero = side(0, 1, 1);
    vector<char> W(N + 1);
    for (int z = 0; z <= N; z++) W[z] = !zero[z];
    vector<int> degree(N + 1), length(N + 1);
    for (int c = 1; c <= N; c++)
      for (int z : {t[c], t[c] + c}) degree[z]++, length[z] = c;
    for (int z = 0; z <= N; z++) {
      int l = length[z];
      if (W[z] || degree[z] > 1 || l == N) continue;
      // W and z must hang from H
      int foot = t[l] == z ? t[l] + l : t[l];
      if (W[foot] || t[1] == z || t[1] + 1 == z) continue;
      auto part = [&](int w) { return !inside(w) ? -1 : W[w] ? 2 : w == z ? 3 : 0; };
      // a position for length c at some label of W (who=2) or at z (who=3)
      auto spot = [&](int who, int c, auto&& ok) {
        for (int a = 0; a + c <= N; a++)
          for (int i = 0; i < 2; i++) {
            int u = i ? a + c : a, v = i ? a : a + c;
            if (part(u) == who && ok(v)) return a;
          }
        return -1;
      };
      auto inH = [&](int w) { return part(w) == 0; };
      auto run = [&](vector<array<int, 2>> steps, int kind) {
        cases[kind]++;
        Tree s = t;
        for (auto [c, a] : steps) {
          if (a < 0) { failed++; return; }
          s[c] = a;
          if (!isTree(s)) { failed++; return; }
        }
      };
      // z has a neighbor at distance 1 in W
      int w1 = spot(2, 1, [&](int v) { return v == z; });
      int wl = spot(2, l, inH), z1 = spot(3, 1, inH);
      if (w1 >= 0 && wl >= 0) {
        vector<array<int, 2>> steps{{1, w1}, {l, wl}};
        if (z1 >= 0) steps.push_back({1, z1});
        run(steps, 1);
      }
      // or at distance l
      int wd = spot(2, l, [&](int v) { return v == z; });
      if (wd >= 0 && wl >= 0 && z1 >= 0) run({{l, wd}, {1, z1}, {l, wl}}, 2);
      // a cut of H at length j
      for (int j = 2; j < N; j++) {
        if (j == l || W[t[j]]) continue;
        auto P = side(t[j], j, 1);
        for (int flip = 0; flip < 2; flip++) {
          auto inP = [&](int w) { return inH(w) && (bool(P[w]) != bool(flip)); };
          auto inQ = [&](int w) { return inH(w) && (bool(P[w]) == bool(flip)); };
          int a1 = spot(2, 1, inP), al = spot(2, l, inP), aj = spot(2, j, inQ);
          if (a1 < 0 || al < 0 || aj < 0) continue;
          int p1 = spot(3, 1, inP), q1 = spot(3, 1, inQ);
          int pl = spot(3, l, inP), ql = spot(3, l, inQ);
          if (p1 >= 0 && ql >= 0)
            run({{1, a1}, {l, ql}, {j, aj}, {1, p1}, {l, al}, {j, t[j]}}, 0);
          if (q1 >= 0 && pl >= 0)
            run({{1, a1}, {l, pl}, {j, aj}, {1, q1}, {l, al}, {j, t[j]}}, 0);
        }
      }
    }
  }
  printf("%d<=N<=%d: cuts %ld, distance 1 %ld, distance l %ld, failed %ld\n",
         lo, hi, cases[0], cases[1], cases[2], failed);
}

int main(int argc, char** argv) {
  string mode = argc > 1 ? argv[1] : "";
  auto arg = [&](int i, double other) {
    return argc > i ? atof(argv[i]) : other;
  };
  if (mode == "all" && argc > 2) {
    N = arg(2, 0);
    all(arg(3, 1), arg(4, 0));
  } else if (mode == "leaves" && argc > 3) {
    leaves(arg(2, 0), arg(3, 0));
  } else if (mode == "classes" && argc > 2) {
    N = arg(2, 0);
    classes();
  } else if (argc > 5) {
    rng.seed(arg(2, 0));
    int lo = arg(3, 0), hi = arg(4, 0);
    double seconds = arg(5, 0);
    if (mode == "random") randomLocks(lo, hi, seconds, arg(6, 0), true);
    if (mode == "slides") randomLocks(lo, hi, seconds, arg(6, 0), false);
    if (mode == "climb") climb(lo, hi, seconds);
    if (mode == "exchange") exchange(lo, hi, seconds);
  } else {
    puts("see the top of the file for the modes");
    return 1;
  }
}
