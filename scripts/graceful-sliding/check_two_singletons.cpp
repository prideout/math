// Locks with two singleton ends, for the graceful sliding conjecture.
// See workbook/graceful-sliding/unit-edge.md, "Swapping two leaves".
//
//   check_two_singletons count N [SHOW]
//   check_two_singletons chains N [two]
//
// `count` lists all gracefully labeled trees on [0,N] with leaves x<y on
// lengths d<e, neither 0 nor N, that can trade their lengths by a leaf swap but
// not by slides of these two lengths. So each lock with the ends {x},{y} is
// counted once. Counts how many other lengths have to move as well: one, two or
// more. Prints the first SHOW locks that need at least two.
//
// `chains` builds all locks missing any two lengths below N and the transfers
// between them that free one more length (locks.md, "Transferring a lock").
// Counts the locks with two singleton ends that open directly and those with a
// chain of transfers to one that does. With `two` the chains only pass through
// locks with two singleton ends. Also counts the locks that neither open
// directly nor have a single transfer to such a lock with a smaller d+e.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Positions = vector<int>;  // lower ends of the edges

static int N, show;
static int p[24];  // p[e] = lower end of the edge of length e
static long locks, needed[4];

struct Forest {
  signed char up[24];
  Forest() {
    for (int y = 0; y <= N; y++) up[y] = y;
  }
  int find(int y) const {
    while (up[y] != y) y = up[y];
    return y;
  }
  bool join(int a, int b) {
    a = find(a), b = find(b);
    up[a] = b;
    return a != b;
  }
};

// Whether slides of the given lengths lead from s to t. The others are fixed.
static bool linked(const vector<int>& lengths, const Positions& s,
                   const Positions& t) {
  Forest fixed;
  for (int e = 1; e <= N; e++) {
    bool moves = false;
    for (int f : lengths) moves = moves || e == f;
    if (!moves) fixed.join(p[e], p[e] + e);
  }
  set<Positions> seen{s};
  vector<Positions> todo{s};
  while (!todo.empty()) {
    Positions now = todo.back();
    todo.pop_back();
    if (now == t) return true;
    for (size_t i = 0; i < lengths.size(); i++) {
      Positions next = now;
      for (int a = 0; a + lengths[i] <= N; a++) {
        next[i] = a;
        if (seen.count(next)) continue;
        Forest f = fixed;
        bool tree = true;
        for (size_t j = 0; j < lengths.size() && tree; j++)
          tree = f.join(next[j], next[j] + lengths[j]);
        if (tree) seen.insert(next), todo.push_back(next);
      }
    }
  }
  return false;
}

static int low(int y, int e) { return y >= e ? y - e : y; }
static bool takes(int y, int e) { return y >= e || y + e <= N; }

static int auxiliary(int x, int y, int d, int e) {
  vector<int> lengths{d, e};
  Positions s{low(x, d), low(y, e)}, t{low(y, d), low(x, e)};
  auto with = [&](auto&& self, int from, int more) -> bool {
    if (more == 0) return linked(lengths, s, t);
    for (int c = from; c < N; c++) {
      if (c == d || c == e) continue;
      lengths.push_back(c), s.push_back(p[c]), t.push_back(p[c]);
      bool ok = self(self, c + 1, more - 1);
      lengths.pop_back(), s.pop_back(), t.pop_back();
      if (ok) return true;
    }
    return false;
  };
  for (int more = 0; more <= 2; more++)
    if (with(with, 1, more)) return more;
  return 3;
}

static void tree() {
  int degree[24] = {}, length[24];
  for (int e = 1; e <= N; e++)
    for (int y : {p[e], p[e] + e}) degree[y]++, length[y] = e;
  for (int x = 1; x < N; x++)
    for (int y = x + 1; y < N; y++) {
      int d = length[x], e = length[y];
      if (degree[x] != 1 || degree[y] != 1 || d >= e) continue;
      if (y - x == d || y - x == e || !takes(x, e) || !takes(y, d)) continue;
      if (p[d] != low(x, d) || p[e] != low(y, e)) continue;
      locks++;
      int n = auxiliary(x, y, d, e);
      if (n == 0) puts("FAILED: not a lock"), exit(1);
      needed[n]++;
      if (n < 2 || show-- <= 0) continue;
      printf("  x=%d on %d, y=%d on %d needs %s:", x, d, y, e,
             n == 2 ? "two" : "more than two");
      for (int c = 1; c <= N; c++) printf(" {%d,%d}", p[c], p[c] + c);
      puts("");
    }
}

// ---------------------------------------------------------------- chains

using Code = unsigned long long;  // four bits per length
static vector<Code> trees;

static Code bits(int e) { return 15ull << (4 * (e - 1)); }

struct Union {
  vector<int> up;
  explicit Union(int n) : up(n) { iota(up.begin(), up.end(), 0); }
  int find(int i) {
    while (up[i] != i) i = up[i] = up[up[i]];
    return i;
  }
  void join(int i, int j) { up[find(i)] = find(j); }
};

// Calls f for each group of trees that agree outside the given lengths.
template <class F>
static void groups(const vector<int>& lengths, F f) {
  Code keep = ~0ull;
  for (int e : lengths) keep &= ~bits(e);
  vector<pair<Code, int>> all(trees.size());
  for (size_t i = 0; i < trees.size(); i++) all[i] = {trees[i] & keep, i};
  sort(all.begin(), all.end());
  for (size_t i = 0, j; i < all.size(); i = j) {
    vector<int> group;
    for (j = i; j < all.size() && all[j].first == all[i].first; j++)
      group.push_back(all[j].second);
    f(group);
  }
}

struct Lock {
  int d, e;
  bool two;        // whether both ends are singletons
  int one, other;  // a tree from each class
};

static void chains(bool onlyTwo) {
  vector<Lock> all;
  map<array<int, 2>, vector<int>> missing;
  for (int d = 1; d < N; d++)
    for (int e = d + 1; e < N; e++)
      groups({d, e}, [&](const vector<int>& group) {
        int n = group.size();
        Union classes(n);
        for (int i = 0; i < n; i++)
          for (int j = 0; j < i; j++) {
            Code differ = trees[group[i]] ^ trees[group[j]];
            if (!(differ & bits(d)) || !(differ & bits(e))) classes.join(i, j);
          }
        int other = 0;
        for (int i = 1; i < n; i++)
          if (classes.find(i) != classes.find(0)) other = i;
        if (!other) return;
        int degree[24] = {1}, single = 0;
        for (int c = 1; c < N; c++) {
          if (c == d || c == e) continue;
          int a = trees[group[0]] >> (4 * (c - 1)) & 15;
          degree[a]++, degree[a + c]++;
        }
        for (int y = 1; y < N; y++) single += degree[y] == 0;
        missing[{d, e}].push_back(all.size());
        all.push_back({d, e, single == 2, group[0], group[other]});
      });
  int n = all.size();
  vector<char> open(n), smaller(n);
  Union chain(n);
  for (int a = 1; a < N; a++)
    for (int b = a + 1; b < N; b++)
      for (int c = b + 1; c < N; c++) {
        Union slides(trees.size());
        for (int e : {a, b, c})
          groups({e}, [&](const vector<int>& group) {
            for (int i : group) slides.join(i, group[0]);
          });
        map<array<int, 2>, vector<int>> marks;
        for (auto pair : {array{a, b}, array{a, c}, array{b, c}})
          for (int l : missing[pair]) {
            if (onlyTwo && !all[l].two) continue;
            int i = slides.find(all[l].one), j = slides.find(all[l].other);
            if (i == j)
              open[l] = true;
            else
              marks[{min(i, j), max(i, j)}].push_back(l);
          }
        for (auto& [mark, locks] : marks) {
          int least = 2 * N;
          for (int l : locks) {
            chain.join(l, locks[0]);
            if (all[l].two) least = min(least, all[l].d + all[l].e);
          }
          for (int l : locks)
            if (least < all[l].d + all[l].e) smaller[l] = true;
        }
      }
  vector<char> opens(n);
  for (int l = 0; l < n; l++)
    if (open[l]) opens[chain.find(l)] = true;
  int two = 0, direct = 0, chained = 0, stuck = 0, others = 0, left = 0;
  for (int l = 0; l < n; l++) {
    bool ok = opens[chain.find(l)];
    if (!all[l].two) {
      others++, left += !ok;
      continue;
    }
    two++, direct += open[l], chained += ok;
    stuck += !open[l] && !smaller[l];
  }
  printf("N=%d: two singletons %d, direct %d, by a chain%s %d, ", N, two,
         direct, onlyTwo ? " of such locks" : "", chained);
  printf("no step with smaller d+e %d\n", stuck);
  if (!onlyTwo) printf("  other locks %d, without a chain %d\n", others, left);
}

static void store() {
  Code code = 0;
  for (int e = 1; e < N; e++) code |= Code(p[e]) << (4 * (e - 1));
  trees.push_back(code);
}

static void extend(int e, const Forest& forest, void (*done)()) {
  if (e == 0) return done();
  for (int a = 0; a + e <= N; a++) {
    Forest next = forest;
    if (!next.join(a, a + e)) continue;
    p[e] = a;
    extend(e - 1, next, done);
  }
}

int main(int argc, char** argv) {
  if (argc < 3) return puts("see the header for the arguments"), 1;
  N = atoi(argv[2]);
  if (N < 3 || N > 15) return puts("3 <= N <= 15"), 1;
  if (!strcmp(argv[1], "chains")) {
    extend(N, Forest(), store);
    chains(argc > 3 && !strcmp(argv[3], "two"));
    return 0;
  }
  show = argc > 3 ? atoi(argv[3]) : 0;
  extend(N, Forest(), tree);
  printf("N=%d: locks %ld, one other length %ld, two %ld, more %ld\n", N, locks,
         needed[1], needed[2], needed[3]);
}
