// Opening locks with two singleton ends, for the graceful sliding conjecture.
// See workbook/graceful-sliding/unit-edge.md, "Opening a lock with two
// singleton ends".
//
//   check_third_leaf patterns
//   check_third_leaf classes N [SHOW]
//   check_third_leaf random SEED LO HI DLO DHI SECONDS [TREES]
//   check_third_leaf branch N SIZE [SHOW]
//
// The lock has the ends {x},{y}, misses the lengths d<e, and its third tree is
// a tree on the other labels. Only slides inside the third tree are used to
// change it, so that the two completions stay in the same two components.
//
// `patterns` frees one edge of the third tree, of length k, which leaves parts
// A and B. Whether slides of k,d,e then open the lock depends only on which of
// A,B,x,y are joined by each length. Lists all minimal ways to open it, up to
// exchanging A,B or x,y or d,e.
//
// `classes` lists all third trees and their classes under slides. Counts the
// locks and classes with a tree that opens directly (by freeing one edge), with
// a usable extreme leaf, and with a usable leaf on a length less than d. If a
// class with d>1 has none of the three, tests all its leaves on lengths less
// than d as in `branch`. Prints the first SHOW of these classes.
//
// `random` takes random locks with LO<=N<=HI and DLO<=d<=DHI and counts the
// slides up to a usable leaf on a length less than d. Explores at most TREES
// trees, those first that have a short edge with the smallest side.
//
// `branch` hangs a tree S of SIZE labels by k instead of a leaf, where k<d and
// all lengths in S are greater than d. Every label of S and x,y takes all
// lengths. Tests whether the completions are joined by slides of the free edges
// and swaps of two single labels one of which is on k. With one label this also
// checks the lemma on the third leaf.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using Edge = array<int, 2>;
using Tree = array<signed char, 64>;  // lower end of the edge of each length

static int N, X, Y, D, E;

static bool takes(int z, int l) { return z >= l || z + l <= N; }

// Whether z has a neighbor at distance l other than u and v.
static bool contact(int z, int l, int u, int v) {
  int a = z - l, b = z + l;
  return (a >= 0 && a != u && a != v) || (b <= N && b != u && b != v);
}

static bool usable(int b) {
  auto with = [&](int d, int e) {
    return contact(b, d, X, Y) && contact(X, e, b, Y) && contact(Y, e, b, X);
  };
  return with(D, E) || with(E, D);
}

static bool isLock() {
  return Y - X != D && Y - X != E && takes(X, D) && takes(X, E) &&
         takes(Y, D) && takes(Y, E);
}

// ------------------------------------------------------- opening directly

// The pairs AB, Ax, Ay, Bx, By, xy are numbered 0 to 5.
static const Edge joins[6] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
static const char* names[6] = {"AB", "Ax", "Ay", "Bx", "By", "xy"};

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

// Bit sets of the pairs joined by d, e and k. The edge on k can join A and B.
static bool opensPattern(int d, int e, int k) {
  static vector<signed char> memo(1 << 18, -1);
  signed char& answer = memo[d | e << 6 | k << 12];
  if (answer >= 0) return answer;
  answer = 0;
  int joined[3] = {d, e, k};
  auto atX = [](int i) { return i == 1 || i == 3; };
  auto atY = [](int i) { return i == 2 || i == 4; };
  set<array<int, 3>> seen;
  vector<array<int, 3>> todo;
  for (int i = 0; i < 6 && todo.empty(); i++)
    for (int j = 0; j < 6 && todo.empty(); j++)
      if (atX(i) && atY(j) && d >> i & 1 && e >> j & 1)
        todo.push_back({i, j, 0}), seen.insert(todo[0]);
  while (!todo.empty()) {
    auto s = todo.back();
    todo.pop_back();
    if (atY(s[0]) && atX(s[1]) && s[2] == 0) return answer = 1;
    for (int c = 0; c < 3; c++)
      for (int i = 0; i < 6; i++) {
        auto t = s;
        t[c] = i;
        if (joined[c] >> i & 1 && spans(t) && seen.insert(t).second)
          todo.push_back(t);
      }
  }
  return false;
}

static void patterns() {
  auto valid = [](int j) { return !(j >> 5) && j & 10 && j & 20; };
  using Triple = array<int, 3>;
  set<Triple> opening, minimal;
  for (int d = 0; d < 64; d++)
    for (int e = 0; e < 64; e++)
      for (int k = 1; k < 64; k += 2)
        if (valid(d) && valid(e) && opensPattern(d, e, k))
          opening.insert({d, e, k});
  const int swapAB[6] = {0, 3, 4, 1, 2, 5}, swapXY[6] = {0, 2, 1, 4, 3, 5};
  auto change = [](Triple t, const int* f) {
    Triple r{};
    for (int i = 0; i < 3; i++)
      for (int b = 0; b < 6; b++)
        if (t[i] >> b & 1) r[i] |= 1 << f[b];
    return r;
  };
  for (Triple t : opening) {
    bool least = true;
    for (int i = 0; i < 3; i++)
      for (int b = 0; b < 6; b++)
        if (t[i] >> b & 1) {
          Triple r = t;
          r[i] ^= 1 << b;
          least = least && !opening.count(r);
        }
    if (!least) continue;
    Triple first = t;
    for (int s = 0; s < 8; s++) {
      Triple r = t;
      if (s & 1) r = change(r, swapAB);
      if (s & 2) r = change(r, swapXY);
      if (s & 4) swap(r[0], r[1]);
      first = min(first, r);
    }
    minimal.insert(first);
  }
  for (bool beside : {false, true})
    for (Triple t : minimal) {
      if ((t[2] >> 5 & 1) != beside) continue;
      for (int i = 0; i < 3; i++) {
        printf("%s %c:", i ? " |" : " ", "dek"[i]);
        for (int b = 0; b < 6; b++)
          if (t[i] >> b & 1 && !(i == 2 && b == 0)) printf(" %s", names[b]);
      }
      puts("");
    }
}

// ------------------------------------------------------------ third trees

// Labels as 0: the part with 0, 1: the other part, 2: x, 3: y.
struct Parts {
  signed char at[64];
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
  }
  // The pairs of parts at distance l.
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
  int smaller() const {  // size of the part without 0
    return count(at, at + N + 1, 1);
  }
};

static bool opensDirectly(const Tree& t) {
  for (int k = 1; k < N; k++) {
    if (k == D || k == E) continue;
    Parts parts(t, k);
    if (opensPattern(parts.joined(D), parts.joined(E), parts.joined(k)))
      return true;
  }
  return false;
}

static array<vector<int>, 2> degrees(const Tree& t) {
  vector<int> degree(N + 1), length(N + 1);
  for (int c = 1; c <= N; c++)
    if (c != D && c != E)
      for (int y : {int(t[c]), t[c] + c}) degree[y]++, length[y] = c;
  return {degree, length};
}

static bool usableShortLeaf(const Tree& t) {
  auto [degree, length] = degrees(t);
  for (int b = 1; b < N; b++)
    if (degree[b] == 1 && length[b] < D && usable(b)) return true;
  return false;
}

// 0 or N is a leaf and both completions can avoid it.
static bool usableExtremeLeaf(const Tree& t) {
  auto degree = degrees(t)[0];
  for (int z : {0, N})
    if (degree[z] == 1 && contact(X, D, z, z) && contact(X, E, z, z) &&
        contact(Y, D, z, z) && contact(Y, E, z, z))
      return true;
  return false;
}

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

static void print(const Tree& t) {
  printf("  x=%d y=%d d=%d e=%d:", X, Y, D, E);
  for (int c = 1; c <= N; c++)
    if (c != D && c != E) printf(" {%d,%d}", t[c], t[c] + c);
  puts("");
}

static bool branchOpens(int k);
static vector<int> branch;  // the labels of S

static bool otherSwaps(const Tree& t) {
  auto [degree, length] = degrees(t);
  for (int b = 1; b < N; b++) {
    branch = {b};
    if (degree[b] == 1 && length[b] < D && branchOpens(length[b])) return true;
  }
  return false;
}

static void classes(int show) {
  long locks = 0, direct = 0, number = 0, opened = 0, extreme = 0, either = 0;
  long reached = 0;  // locks whose class opens directly
  // For d = 1, d = 2 and d > 2: classes, with a short leaf, without one but
  // opening directly or with an extreme leaf, without any.
  long by[3][4] = {}, left = 0;
  for (D = 1; D < N; D++)
    for (E = D + 1; E < N; E++)
      for (X = 1; X < N; X++)
        for (Y = X + 1; Y < N; Y++) {
          if (!isLock()) continue;
          vector<Tree> all;
          Tree t{};
          vector<int> up(N + 1);
          iota(up.begin(), up.end(), 0);
          extend(N, up, t, all);
          int n = all.size();
          if (n == 0) continue;
          sort(all.begin(), all.end());
          vector<int> group(n), has(n), size(n);
          iota(group.begin(), group.end(), 0);
          for (int i = 0; i < n; i++)
            slides(all[i], [&](const Tree& s) {
              int j = lower_bound(all.begin(), all.end(), s) - all.begin();
              group[find(group, i)] = find(group, j);
            });
          for (int i = 0; i < n; i++) {
            int& h = has[find(group, i)];
            bool now = opensDirectly(all[i]);
            locks++, direct += now, size[find(group, i)]++;
            if (now) h |= 1;
            if (usableExtremeLeaf(all[i])) h |= 2;
            if (usableShortLeaf(all[i])) h |= 4;
          }
          for (int i = 0; i < n; i++) {
            if (find(group, i) != i) continue;
            int h = has[i];
            number++, opened += h & 1, extreme += h >> 1 & 1;
            either += (h & 3) != 0;
            if (h & 1) reached += size[i];
            long* row = by[min(D, 3) - 1];
            row[0]++, row[h & 4 ? 1 : h ? 2 : 3]++;
            if (D == 1 || h) continue;
            if (show-- > 0) print(all[i]);
            bool ok = false;
            for (int j = 0; j < n; j++)
              ok = ok || (find(group, j) == i && otherSwaps(all[j]));
            left += !ok;
          }
        }
  printf("N=%d: locks %ld, open directly %ld, after slides %ld\n", N, locks,
         direct, reached);
  printf("  classes %ld, open directly %ld, extreme leaf %ld, either %ld\n",
         number, opened, extreme, either);
  const char* title[3] = {"d=1", "d=2", "d>2"};
  for (int i = 0; i < 3; i++)
    printf("  %s: classes %ld, short leaf %ld, else either %ld, none %ld\n",
           title[i], by[i][0], by[i][1], by[i][2], by[i][3]);
  printf("  not opened by other swaps with the leaf: %ld\n", left);
}

// ----------------------------------------------------------- random locks

static mt19937 random32;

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
    t[c] = free[random32() % free.size()];
    up[find(up, t[c])] = find(up, t[c] + c);
  }
  return true;
}

static void randomLocks(int lo, int hi, int dlo, int dhi, double seconds,
                        size_t limit) {
  auto start = chrono::steady_clock::now();
  auto time = [&] {
    return chrono::duration<double>(chrono::steady_clock::now() - start)
        .count();
  };
  long locks = 0, steps[6] = {}, opened = 0, none = 0;
  while (time() < seconds) {
    N = lo + random32() % (hi - lo + 1);
    X = 1 + random32() % (N - 1), Y = 1 + random32() % (N - 1);
    D = dlo + random32() % (dhi - dlo + 1);
    if (X >= Y || D >= N - 1) continue;
    E = D + 1 + random32() % (N - 1 - D);
    Tree first{};
    if (!isLock() || !randomTree(first)) continue;
    locks++;
    auto score = [&](const Tree& t) {
      if (usableShortLeaf(t)) return 0;
      int best = N;
      for (int k = 1; k < D; k++) best = min(best, Parts(t, k).smaller());
      return best;
    };
    set<Tree> seen{first};
    vector<Tree> all{first};
    vector<int> depth{0};
    using Entry = array<int, 3>;
    priority_queue<Entry, vector<Entry>, greater<Entry>> queue;
    int s = score(first), found = s ? -1 : 0;
    queue.push({s, 0, 0});
    while (found < 0 && !queue.empty() && all.size() < limit) {
      int i = queue.top()[2];
      queue.pop();
      Tree now = all[i];
      slides(now, [&](const Tree& t) {
        if (found >= 0 || !seen.insert(t).second) return;
        int v = score(t);
        all.push_back(t), depth.push_back(depth[i] + 1);
        if (v == 0) found = depth[i] + 1;
        queue.push({v, depth[i] + 1, int(all.size()) - 1});
      });
    }
    if (found >= 0) {
      steps[min(found, 5)]++;
    } else if (any_of(all.begin(), all.end(), opensDirectly)) {
      opened++;
    } else {
      none++;
    }
  }
  printf("N=%d..%d d=%d..%d: locks %ld, slides to a short leaf", lo, hi, dlo,
         dhi, locks);
  for (int i = 0; i < 6; i++) printf(" %s%ld", i == 5 ? "more:" : "", steps[i]);
  printf(", else open directly %ld, neither %ld\n", opened, none);
}

// --------------------------------------------------------------- branches

static vector<Edge> inBranch;  // the edges of S
static long tested, failed;
static int shown;

// Parts are 0: all other labels, 1: x, 2: y, then the labels of S.
static bool branchOpens(int k) {
  int vertices = branch.size() + 3;
  vector<int> part(N + 1, 0), lengths{k, D, E};
  part[X] = 1, part[Y] = 2;
  for (size_t i = 0; i < branch.size(); i++) part[branch[i]] = i + 3;
  for (Edge e : inBranch) lengths.push_back(e[1] - e[0]);
  int free = lengths.size();
  vector<vector<Edge>> places(free);
  for (int i = 0; i < free; i++) {
    set<Edge> found;
    for (int a = 0; a + lengths[i] <= N; a++) {
      int u = part[a], v = part[a + lengths[i]];
      if (u != v) found.insert({min(u, v), max(u, v)});
    }
    places[i].assign(found.begin(), found.end());
  }
  using State = unsigned long long;  // six bits for each length
  auto place = [&](State s, int i) { return places[i][s >> (6 * i) & 63]; };
  auto put = [&](State s, int i, State j) {
    return (s & ~(State(63) << (6 * i))) | j << (6 * i);
  };
  auto tree = [&](State s) {
    int up[16];
    iota(up, up + vertices, 0);
    for (int i = 0; i < free; i++) {
      Edge e = place(s, i);
      while (up[e[0]] != e[0]) e[0] = up[e[0]];
      while (up[e[1]] != e[1]) e[1] = up[e[1]];
      if (e[0] == e[1]) return false;
      up[e[0]] = e[1];
    }
    return true;
  };
  auto has = [](Edge e, int v) { return e[0] == v || e[1] == v; };
  State fixed = 0;
  for (int i = 3; i < free; i++) {
    Edge e{part[inBranch[i - 3][0]], part[inBranch[i - 3][1]]};
    if (e[0] > e[1]) swap(e[0], e[1]);
    int j = std::find(places[i].begin(), places[i].end(), e) -
            places[i].begin();
    fixed = put(fixed, i, j);
  }
  // S on k with its own edges, x on the length number i and y on the other.
  auto completes = [&](State s, int i) {
    Edge top = place(s, 0);
    return s >> 18 == fixed >> 18 && top[0] == 0 && top[1] >= 3 &&
           has(place(s, i), 1) && has(place(s, 3 - i), 2);
  };
  unordered_set<State> seen;
  vector<State> todo;
  bool goal = false;
  for (size_t a = 0; a < places[0].size(); a++)
    for (size_t b = 0; b < places[1].size(); b++)
      for (size_t c = 0; c < places[2].size(); c++) {
        State s = put(put(put(fixed, 0, a), 1, b), 2, c);
        if (!tree(s)) continue;
        if (completes(s, 1)) seen.insert(s), todo.push_back(s);
        goal = goal || completes(s, 2);
      }
  if (todo.empty() || !goal) return true;
  tested++;
  while (!todo.empty()) {
    State s = todo.back();
    todo.pop_back();
    if (completes(s, 2)) return true;
    auto visit = [&](State t) {
      if (!seen.count(t) && tree(t)) seen.insert(t), todo.push_back(t);
    };
    int degree[16] = {};
    for (int i = 0; i < free; i++)
      for (int v : place(s, i)) degree[v]++;
    for (int i = 0; i < free; i++)
      for (size_t j = 0; j < places[i].size(); j++) visit(put(s, i, j));
    for (int i = 1; i < free; i++)
      for (int u : place(s, 0))
        for (int v : place(s, i)) {
          if (!u || !v || u == v || degree[u] != 1 || degree[v] != 1) continue;
          for (size_t a = 0; a < places[0].size(); a++)
            for (size_t b = 0; b < places[i].size(); b++)
              if (has(places[0][a], v) && !has(places[0][a], u) &&
                  has(places[i][b], u) && !has(places[i][b], v))
                visit(put(put(s, 0, a), i, b));
        }
  }
  return false;
}

static void branchTrees(int k, const vector<Edge>& pairs, size_t from,
                        vector<int> up) {
  if (inBranch.size() + 1 == branch.size()) {
    if (branchOpens(k)) return;
    if (branch.size() == 1 && usable(branch[0]))
      puts("FAILED: the lemma on the third leaf"), exit(1);
    failed++;
    if (shown-- <= 0) return;
    printf("  k=%d x=%d y=%d d=%d e=%d:", k, X, Y, D, E);
    for (Edge e : inBranch) printf(" {%d,%d}", e[0], e[1]);
    if (inBranch.empty()) printf(" %d", branch[0]);
    puts("");
    return;
  }
  for (size_t i = from; i < pairs.size(); i++) {
    auto [a, b] = pairs[i];
    int l = b - a;
    bool fits = l > D && l != E && takes(X, l) && takes(Y, l);
    for (int z : branch) fits = fits && takes(z, l);
    for (Edge e : inBranch) fits = fits && e[1] - e[0] != l;
    vector<int> next = up;
    int u = find(next, a), v = find(next, b);
    if (!fits || u == v) continue;
    next[u] = v;
    inBranch.push_back(pairs[i]);
    branchTrees(k, pairs, i + 1, next);
    inBranch.pop_back();
  }
}

static void branches(size_t size, int from) {
  if (branch.size() < size) {
    for (int z = from; z < N; z++) {
      branch.push_back(z);
      branches(size, z + 1);
      branch.pop_back();
    }
    return;
  }
  vector<Edge> pairs;
  for (int a : branch)
    for (int b : branch)
      if (a < b) pairs.push_back({a, b});
  vector<int> up(N + 1);
  iota(up.begin(), up.end(), 0);
  auto in = [](int z) {
    return std::find(branch.begin(), branch.end(), z) != branch.end();
  };
  for (X = 1; X < N; X++)
    for (Y = X + 1; Y < N; Y++)
      for (D = 2; D < N; D++)
        for (E = D + 1; E < N; E++) {
          if (in(X) || in(Y) || !isLock()) continue;
          bool all = true;
          for (int z : branch) all = all && takes(z, D) && takes(z, E);
          for (int k = 1; k < D && all; k++) {
            bool each = takes(X, k) && takes(Y, k);
            for (int z : branch) each = each && takes(z, k);
            if (each) branchTrees(k, pairs, 0, up);
          }
        }
}

int main(int argc, char** argv) {
  auto number = [&](int i, int other) {
    return argc > i ? atoi(argv[i]) : other;
  };
  if (argc == 2 && !strcmp(argv[1], "patterns")) return patterns(), 0;
  if (argc > 2 && !strcmp(argv[1], "classes")) {
    N = number(2, 0);
    if (N < 4 || N > 12) return puts("4 <= N <= 12"), 1;
    classes(number(3, 0));
    return 0;
  }
  if (argc > 7 && !strcmp(argv[1], "random")) {
    random32.seed(number(2, 0));
    if (number(4, 0) > 63) return puts("N < 64"), 1;
    randomLocks(number(3, 0), number(4, 0), number(5, 0), number(6, 0),
                atof(argv[7]), number(8, 20000));
    return 0;
  }
  if (argc > 3 && !strcmp(argv[1], "branch")) {
    N = number(2, 0), shown = number(4, 0);
    if (N < 4 || N > 40 || number(3, 0) < 1 || number(3, 0) > 8)
      return puts("4 <= N <= 40 and 1 <= SIZE <= 8"), 1;
    branches(number(3, 0), 1);
    printf("N=%d, branches with %d labels: tested %ld, failed %ld\n", N,
           number(3, 0), tested, failed);
    return 0;
  }
  return puts("see the header for the arguments"), 1;
}
