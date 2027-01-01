// Slides and swaps with the unit edge, seen as moves of a tree with a hole, for
// the graceful sliding conjecture. See workbook/graceful-sliding/unit-edge.md,
// "A tree with a hole".
//
//   check_unit_holes all N [SHOW]
//   check_unit_holes random SEED LO HI SECONDS [BIAS]
//   check_unit_holes paths SEED LO HI SECONDS
//   check_unit_holes stuck N [SHOW [HOLE]]
//   check_unit_holes descend SEED LO HI SECONDS [BIAS]
//   check_unit_holes hard SEED LO HI SECONDS [SMALL]
//
// A hole tree has the labels [0,N] without the hole h, where 1<=h<=N-1, and one
// edge of each length 2,...,N. A slide replaces one edge by another of the same
// length. A hole move takes a leaf y, puts h on an edge of its length instead,
// and makes y the hole. A star edge is an edge {0,c} with c>=2.
//
// For every tree that is not the star, each of the first three modes
// - checks that it has a direct gain or at least two good leaves,
// - looks for a direct gain, a gain at a good leaf, and a gain by two slides,
//   in this order, and replays what it finds: each tree on the way must be a
//   tree, each hole move must be a slide of the unit edge and a unit swap in
//   the full tree, and the last tree must have the old star edges and a new
//   one,
// - searches for the least number of moves that keep all star edges and lead to
//   a new one. It looks for up to four moves, and reports larger numbers as 5.
//
// `all` lists all hole trees. With SHOW it prints some of those that none of
// the three kinds of gain settles.
//
// `random` places the edges at random, longest first. BIAS is the percentage of
// edges that prefer to be star edges, 0 by default.
//
// `paths` changes trees step by step to have few leaves, few star edges and no
// direct gain. It only counts trees without a direct gain. In such trees good
// leaves are rare, so this is the hardest test.
//
// The last three modes test the descent order. It compares trees by the lower
// ends of their edges, longest edge first. A tree is stuck if no single move
// leads to an earlier one. Let m be the longest length without a star edge. For
// every stuck tree these modes
// - check the structure of stuck trees and the top label lemma if the hole is
//   m,
// - look for a shortest good chain, and replay it in the full tree. Each step
//   must be a slide or a unit swap. For the hole m the last tree must have all
//   star edges of length at least m, and we reach a unit leaf again while
//   keeping them. For other holes only the second kind of end is used, and the
//   last tree must be a hole tree that is earlier than the first one.
// - for the hole m find a shortest sequence of branches from 0 to m-1, and
//   replay the slides to {0,m} for it if it has length at most 3,
// - without a good chain put the unit edge back at the hole and look for a
//   chain that pulls m home by slides, then for a chain that lowers another
//   edge, then for a hole move that makes m the hole and allows one of the
//   first two ways, and then for a slide after which we can pull m home. All
//   this is replayed as well, and SHOW also prints trees that none of this
//   settles,
// - look for two moves that lead to an earlier tree. Except for `descend` they
//   also look for good chains, and replay them, in all other trees with the
//   hole m.
//
// `stuck` lists all hole trees, or those with the given HOLE.
//
// `descend` starts from random trees and goes down to the star, with one move
// if possible and otherwise with two.
//
// `hard` changes trees step by step to have few lowering moves and only long
// good chains. With SMALL=1 it prefers holes other than m.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;

typedef uint64_t Set;     // a set of labels
typedef string Tree;      // t[c] is the lower end of e_c, and t[1] the hole
static int N;
static mt19937_64 rng;
static int pick(int n) { return rng() % n; }
static Set bit(int y) { return Set(1) << y; }
static bool has(Set s, int y) { return s >> y & 1; }

// An independent test that t is a hole tree, or with `unit` >= 0 that adding
// the unit edge {unit,unit+1} gives a tree on [0,N].
static bool valid(const Tree& t, int unit = -1) {
  int h = t[1];
  if (h < 1 || h > N - 1) return false;
  vector<int> up(N + 1);
  iota(up.begin(), up.end(), 0);
  auto root = [&](int y) {
    while (up[y] != y) y = up[y];
    return y;
  };
  auto join = [&](int a, int b) {
    if (a < 0 || b > N) return false;
    a = root(a), b = root(b);
    if (a == b) return false;
    up[a] = b;
    return true;
  };
  for (int c = 2; c <= N; c++) {
    if (t[c] == h || t[c] + c == h) return false;
    if (!join(t[c], t[c] + c)) return false;
  }
  return unit < 0 || join(unit, unit + 1);
}

// The tree as seen from 0. The labels that star edges join to 0 form the root
// together with 0. All other labels are free.
struct View {
  Set below[64];  // below[c] is the part of the tree without e_c that misses 0
  int child[64];  // the end of e_c in below[c]
  int parent[64], length[64], degree[64];  // of each label
  Set all;
  int children[64];
  bool isFree[64];
  explicit View(const Tree& t) {
    vector<vector<int>> next(N + 1);
    for (int c = 2; c <= N; c++) {
      next[t[c]].push_back(t[c] + c);
      next[t[c] + c].push_back(t[c]);
    }
    vector<int> order{0};
    parent[0] = -1, length[0] = 0, isFree[0] = false;
    Set under[64];
    for (size_t i = 0; i < order.size(); i++) {
      int y = order[i];
      degree[y] = next[y].size();
      under[y] = bit(y);
      children[y] = 0;
      for (int z : next[y])
        if (z != parent[y]) {
          parent[z] = y, length[z] = abs(y - z), children[y]++;
          isFree[z] = y != 0 || t[length[z]] != 0;
          order.push_back(z);
        }
    }
    for (size_t i = order.size(); i-- > 1;) {
      int y = order[i];
      under[parent[y]] |= under[y];
      below[length[y]] = under[y], child[length[y]] = y;
    }
    all = under[0];
  }
};

static Tree slid(Tree t, int c, int a) {
  t[c] = a;
  return t;
}
// Put the hole at the label a on an edge of length k, which was at the leaf y.
static Tree moved(Tree t, int y, int k, int a) {
  t[k] = min<int>(a, t[1]);
  t[1] = y;
  return t;
}
static vector<int> at(int y, int k) {
  vector<int> r;
  if (y >= k) r.push_back(y - k);
  if (y + k <= N) r.push_back(y + k);
  return r;
}

// Move the hole from t to the leaf v without touching the leaf w. Append the
// trees on the way to `path`, which ends with t.
static bool bring(vector<Tree>& path, int v, int w) {
  map<Tree, Tree> from;
  vector<Tree> queue{path.back()};
  from[queue[0]] = "";
  for (size_t i = 0; i < queue.size() && i < 3000; i++) {
    Tree t = queue[i];
    int h = t[1];
    if (h == v) {
      vector<Tree> back;
      for (Tree s = t; s != path.back(); s = from[s]) back.push_back(s);
      path.insert(path.end(), back.rbegin(), back.rend());
      return true;
    }
    View g(t);
    for (int y = 1; y < N; y++)
      if (y != h && y != w && g.isFree[y] && g.degree[y] == 1)
        for (int a : at(h, g.length[y]))
          if (a != 0 && a != y && a != w) {
            Tree s = moved(t, y, g.length[y], a);
            if (from.emplace(s, t).second) queue.push_back(s);
          }
  }
  return false;
}

static bool oneSlide(const Tree& s, const Tree& t) {
  int n = 0;
  for (int c = 2; c <= N; c++) n += s[c] != t[c];
  return s[1] == t[1] && n == 1;
}

static void fail(const string& what, const Tree& t) {
  printf("FAILED %s: N=%d hole %d positions", what.c_str(), N, t[1]);
  for (int c = 2; c <= N; c++) printf(" %d", t[c]);
  puts("");
  exit(1);
}

// Check every move of a path, and that it gains a star edge.
static long replays = 0;
static void replay(const string& what, const vector<Tree>& path) {
  const Tree& first = path[0];
  for (size_t i = 0; i < path.size(); i++) {
    const Tree& t = path[i];
    if (!valid(t)) fail(what, first);
    if (!i) continue;
    const Tree& s = path[i - 1];
    if (oneSlide(s, t)) continue;
    // A hole move. In the full tree the unit edge first goes from the hole h to
    // a neighbor other than y. Then h and y are two leaves that trade lengths.
    int h = s[1], y = t[1], k = 0;
    for (int c = 2; c <= N; c++)
      if (s[c] != t[c]) {
        if (k) fail(what, first);
        k = c;
      }
    bool ok = h != y && k && (t[k] == h || t[k] + k == h) &&
              (s[k] == y || s[k] + k == y) && View(s).degree[y] == 1;
    int u = h + 1 == y ? h - 1 : h, v = y + 1 == h ? y - 1 : y;
    if (!ok || !valid(s, u) || !valid(t, v)) fail(what, first);
  }
  const Tree& last = path.back();
  int more = 0;
  for (int c = 2; c <= N; c++) {
    if (!first[c] && last[c]) fail(what, first);
    more += first[c] && !last[c];
  }
  if (!more) fail(what, first);
  replays++;
}

// A slide of e_c to {0,c}, when this label lies below e_c, or a hole move to
// {0,h}, when only one label lies below the edge of length h.
static bool direct(vector<Tree>& path) {
  const Tree t = path.back();
  View g(t);
  int h = t[1];
  for (int c = 2; c <= N; c++)
    if (t[c] && c != h && has(g.below[c], c)) {
      path.push_back(slid(t, c, 0));
      return true;
    }
  if (h > 1 && g.below[h] == bit(g.child[h])) {
    path.push_back(moved(t, g.child[h], h, 0));
    return true;
  }
  return false;
}

// All positions of an edge of length k between two sets of labels.
static vector<int> pairs(Set a, Set b, int k) {
  vector<int> r;
  for (int y = 0; y + k <= N; y++)
    if ((has(a, y) && has(b, y + k)) || (has(b, y) && has(a, y + k)))
      r.push_back(y);
  return r;
}

static bool atGoodLeaf(vector<Tree>& path, const View& g, int w) {
  const Tree t = path.back();
  int v = g.length[w], j = g.length[v];
  if (!g.children[v]) {
    if (abs(w - v) == j) {
      path.push_back(slid(t, j, min(v, w)));
      return direct(path);
    }
    return bring(path, v, w) && direct(path);
  }
  int c = 0;
  for (int y = 1; y < N; y++)
    if (y != t[1] && g.parent[y] == v) c = y;
  int k = g.length[c];
  Set z = g.below[k], a = g.all & ~z & ~bit(v);
  for (int y : pairs(a, z, j))
    if (y == w || y + j == w) {
      path.push_back(slid(t, j, y));
      return direct(path);
    }
  for (int l : {j, k})
    for (int y : pairs(a, z, l))
      if (y != w && y + l != w) {
        path.push_back(slid(t, l, y));
        if (bring(path, v, w) && direct(path)) return true;
        path.resize(1);
      }
  // The fourth corner of the parallelogram is then no help either.
  int q = g.parent[v] + c - v;
  bool blocked = q < 0 || q > N || q == t[1] || (q == w && has(z, w));
  if (!blocked && pairs(a, z, j).empty() && pairs(a, z, k).empty())
    fail("fourth corner", t);
  return false;
}

// Slide e_k, which separates c from 0, so that c gets below e_c.
static bool twoSlides(vector<Tree>& path, const View& g) {
  const Tree t = path.back();
  for (int c = 2; c <= N; c++)
    if (t[c] && c != t[1])
      for (int k = 2; k <= N; k++)
        if (t[k] && k != c && has(g.below[k], c)) {
          Set z = g.below[k], f = g.below[c];
          vector<int> to;
          if (!(f & z)) to = pairs(z, f, k);
          else if (!(f & ~z)) to = pairs(f, g.all & ~z, k);
          if (to.empty()) continue;
          path.push_back(slid(t, k, to[0]));
          if (!has(View(path.back()).below[c], c)) fail("two slides", t);
          path.push_back(slid(path.back(), c, 0));
          return true;
        }
  return false;
}

// The least number of moves to a new star edge.
static int distance(const Tree& t) {
  set<Tree> seen{t};
  vector<Tree> level{t};
  for (int d = 1; d <= 4; d++) {
    for (const Tree& s : level) {
      vector<Tree> p{s};
      if (direct(p)) return d;
    }
    vector<Tree> next;
    if (d < 4)
      for (const Tree& s : level) {
        View g(s);
        int h = s[1];
        auto add = [&](const Tree& r) {
          if (seen.insert(r).second) next.push_back(r);
        };
        for (int c = 2; c <= N; c++)
          if (s[c])
            for (int a : pairs(g.below[c], g.all & ~g.below[c], c))
              if (a && a != s[c]) add(slid(s, c, a));
        for (int y = 1; y < N; y++)
          if (y != h && g.isFree[y] && g.degree[y] == 1)
            for (int a : at(h, g.length[y]))
              if (a && a != y) add(moved(s, y, g.length[y], a));
      }
    level.swap(next);
  }
  return 5;
}

static map<string, long> count_;
static map<int, long> moves_;
static int show = 0;
static bool isStar(const Tree& t) {
  for (int c = 2; c <= N; c++)
    if (t[c]) return false;
  return true;
}
static void study(const Tree& t, bool skipDirect) {
  if (isStar(t)) return;
  vector<Tree> path{t};
  if (direct(path)) {
    if (skipDirect) return;
    replay("direct gain", path);
    count_["direct"]++, moves_[1]++;
    return;
  }
  View g(t);
  int good = 0, top = 0;
  string how;
  for (int w = 1; w < N; w++) {
    if (w == t[1] || !g.isFree[w]) continue;
    top += !g.isFree[g.parent[w]];
    if (g.children[w]) continue;
    int v = g.length[w];
    if (v == t[1] || g.children[v] > 1) continue;
    good++;
    if (!how.empty()) continue;
    path.resize(1);
    if (atGoodLeaf(path, g, w)) how = "good leaf", replay(how, path);
  }
  if (good < top || top < 2) fail("number of good leaves", t);
  path.resize(1);
  if (how.empty() && twoSlides(path, g)) how = "two slides", replay(how, path);
  if (how.empty()) {
    how = "none of these";
    if (show-- > 0) {
      printf("  none of these: hole %d positions", t[1]);
      for (int c = 2; c <= N; c++) printf(" %d", t[c]);
      puts("");
    }
  }
  count_[how]++, moves_[distance(t)]++;
}

// ---------------------------------------------------------------------------
// The descent order.

static int longest(const Tree& t) {
  int m = N;
  while (m > 1 && !t[m]) m--;
  return m;
}
static bool earlier(const Tree& s, const Tree& t) {
  for (int c = N; c >= 2; c--)
    if (s[c] != t[c]) return s[c] < t[c];
  return false;
}
static bool crosses(Set s, int a, int b) { return has(s, a) != has(s, b); }

// All trees one move away, those after hole moves first.
static vector<Tree> neighbors(const Tree& t, const View& g) {
  vector<Tree> r;
  int h = t[1];
  for (int y = 1; y < N; y++)
    if (y != h && g.degree[y] == 1)
      for (int a : at(h, g.length[y]))
        if (a != y) r.push_back(moved(t, y, g.length[y], a));
  for (int c = 2; c < N; c++)
    for (int a : pairs(g.below[c], g.all & ~g.below[c], c))
      if (a != t[c]) r.push_back(slid(t, c, a));
  return r;
}
// The moves that lower an edge of length at least `from`.
static vector<Tree> lowering(const Tree& t, const View& g, int from = 2,
                             bool one = false) {
  vector<Tree> r;
  int h = t[1];
  for (int c = N; c >= from && !(one && r.size()); c--) {
    if (!t[c]) continue;
    for (int a = 0; a < t[c]; a++)
      if (a != h && a + c != h && crosses(g.below[c], a, a + c))
        r.push_back(slid(t, c, a));
    int y = g.child[c];
    if (g.below[c] == bit(y))
      for (int a : at(h, c))
        if (a != y && min(a, h) < t[c]) r.push_back(moved(t, y, c, a));
  }
  return r;
}
static bool twoMoves(const Tree& t, const View& g, Tree& to) {
  for (const Tree& s : neighbors(t, g)) {
    int i = 2;
    while (s[i] == t[i]) i++;
    vector<Tree> r = lowering(s, View(s), i + 1, true);
    if (r.empty()) continue;
    to = r[0];
    if (!valid(s) || !valid(to) || !earlier(to, t)) fail("two moves", t);
    return true;
  }
  return false;
}

// Full trees: f[c] is the lower end of e_c also for c=1.
static bool fullTree(const Tree& f) {
  vector<int> up(N + 1);
  iota(up.begin(), up.end(), 0);
  for (int c = 1; c <= N; c++) {
    int a = f[c], b = a + c;
    if (a < 0 || b > N) return false;
    while (up[a] != a) a = up[a];
    while (up[b] != b) b = up[b];
    if (a == b) return false;
    up[a] = b;
  }
  return true;
}
// The labels still connected to `from` without the edges of lengths cut, cut2.
static Set sideOf(const Tree& f, int from, int cut, int cut2 = 0) {
  Set s = bit(from), old = 0;
  while (s != old) {
    old = s;
    for (int c = 1; c <= N; c++)
      if (c != cut && c != cut2 && (has(s, f[c]) || has(s, f[c] + c)))
        s |= bit(f[c]) | bit(f[c] + c);
  }
  return s;
}
static bool isLeaf(const Tree& f, int y, int k) {
  for (int c = 1; c <= N; c++)
    if ((f[c] == y || f[c] + c == y) != (c == k)) return false;
  return true;
}
// Is there a slide or a unit swap from f to g?
static bool step(const Tree& f, const Tree& g) {
  if (!fullTree(f) || !fullTree(g)) return false;
  vector<int> d;
  for (int c = 1; c <= N; c++)
    if (f[c] != g[c]) d.push_back(c);
  if (d.size() <= 1) return true;
  if (d.size() > 2 || d[0] != 1) return false;
  int k = d[1];
  for (int u : {int(f[1]), f[1] + 1})
    for (int v : {int(f[k]), f[k] + k})
      if (u != v && isLeaf(f, u, 1) && isLeaf(f, v, k) && isLeaf(g, u, k) &&
          isLeaf(g, v, 1))
        return true;
  return false;
}

// Reach a unit leaf by the slides of the unit leaf theorem, without moving the
// star edges of length at least m.
static void toUnitLeaf(Tree& f, int m, const Tree& start) {
  while (true) {
    Set all = (bit(N) << 1) - 1, b = all & ~sideOf(f, 0, 1), a = all & ~b;
    if (!(b & (b - 1))) return;
    bool done = false;
    auto go = [&](vector<pair<int, int>> slides) {
      for (auto [c, x] : slides) {
        Tree g = slid(f, c, x);
        if (!step(f, g)) fail("slides to a unit leaf", start);
        f = g;
      }
      Set now = all & ~sideOf(f, 0, 1);
      if (now == b || (now & ~b)) fail("smaller unit cut", start);
      done = true;
    };
    for (int h = 2; h <= N && !done; h++) {
      if (!has(b, f[h]) || !has(b, f[h] + h)) continue;
      Set p = sideOf(f, f[h], h, 1), q = b & ~p;
      for (int i = 0; i < 2 && !done; i++, swap(p, q)) {
        vector<int> u = pairs(p, a, 1), l = pairs(q, a, h);
        if (u.size() && l.size()) go({{1, u[0]}, {h, l[0]}});
      }
    }
    for (int h = 2; h <= N && !done; h++) {
      if (!has(b, f[h]) || !has(b, f[h] + h)) continue;
      for (int d = 2; d <= N && !done; d++) {
        if (!has(a, f[d]) || !has(a, f[d] + d) || (d >= m && !f[d])) continue;
        Set x = sideOf(f, f[d], d, 1), y = a & ~x;
        for (int i = 0; i < 4 && !done; i++) {
          int v = i & 2 ? f[h] : f[h] + h, w = f[h] + f[h] + h - v;
          vector<int> u = pairs(bit(v), x, 1), l = pairs(bit(w), y, d),
                      k = pairs(x, y, h);
          if (u.size() && l.size() && k.size())
            go({{1, u[0]}, {d, l[0]}, {h, k[0]}});
          swap(x, y);
        }
      }
    }
    if (!done) fail("unit leaf", start);
  }
}

// A good chain 0=y_0,...,y_n. Here branch[i] is the part below the edge of
// length |h-y_i|, for i<n.
struct Chain {
  vector<int> y;
  vector<Set> branch;
  int end = 0;
  int from = 0, to = 0;  // for the third end, the new place of the unit edge
};
// A unit pair from a label of q outside the branches of the chain to one
// outside q. Take the one below the top label r if possible.
static bool unitPair(const View& g, Set q, int r, Chain& c) {
  Set inside = q;
  for (Set b : c.branch) inside &= ~b;
  vector<int> x;
  if (!has(q, r - 1) && has(g.all, r - 1)) x = {r, r - 1};
  for (int y = 1; y < N && x.empty(); y++)
    for (int z : at(y, 1))
      if (x.empty() && has(inside, y) && has(g.all & ~q, z)) x = {y, z};
  if (x.empty()) return false;
  c.from = x[0], c.to = x[1];
  return true;
}
static bool extend(const Tree& t, const View& g, int m, int n, Chain& c) {
  int h = t[1], y = c.y.back(), k = abs(h - y);
  bool top = h == m;
  if (k == 1 && y) {
    if (top && n == 0) c.end = 1;
    return c.end;
  }
  if (y && k >= h) return false;
  Set q = g.below[k];
  if (n == 0) {
    int v = g.child[k];
    if (q == bit(v)) {
      if (find(c.y.begin(), c.y.end(), v) != c.y.end()) return false;
      c.end = 2;
    } else if (top && c.y.size() > 1 && c.y.size() <= 4) {
      Set r = c.branch.back();
      if ((q & r) == r && q != r && unitPair(g, q, v, c)) c.end = 3;
    }
    return c.end;
  }
  for (Set r : c.branch)
    if (q & r) return false;
  c.branch.push_back(q);
  for (Set s = q; s; s &= s - 1) {
    c.y.push_back(__builtin_ctzll(s));
    if (extend(t, g, m, n - 1, c)) return true;
    c.y.pop_back();
  }
  c.branch.pop_back();
  return false;
}
static bool goodChain(const Tree& t, const View& g, int m, Chain& c) {
  for (int n = 0; n <= 5; n++) {
    c = Chain();
    c.y.push_back(0);
    if (extend(t, g, m, n, c)) return true;
  }
  return false;
}
static void replayChain(const Tree& t, const View& g, int m, Chain c) {
  int h = t[1], y = c.y.back(), k = abs(h - y), v = g.child[k];
  Tree f = t;
  f[1] = h;  // the unit edge {h,h+1}
  if (c.end == 2 && v == h + 1) f[1] = h - 1;
  auto go = [&](Tree s) {
    if (!step(f, s)) fail("step of a chain", t);
    f = s;
  };
  c.y.pop_back();
  if (c.end == 1) go(slid(f, 1, h - 1));
  if (c.end == 2) {
    Tree s = slid(f, k, min(y, h));
    s[1] = v - 1 == h ? v : v - 1;
    go(s);
  }
  if (c.end == 3) {
    go(slid(f, k, y));
    go(slid(f, 1, min(c.from, c.to)));
    Set q = g.below[k];
    for (size_t i = 0; i < c.branch.size(); i++)
      if (!(c.branch[i] & q) && has(c.branch[i], c.to)) {
        c.y.resize(i + 1);
        break;
      }
  }
  for (size_t i = c.y.size(); i-- > 0;)
    go(slid(f, abs(h - c.y[i]), min(c.y[i], h)));
  if (f[h]) fail("new star edge", t);
  for (int l = h + 1; l <= N; l++)
    if (f[l] != t[l]) fail("longer edges of a chain", t);
  if (h == m) toUnitLeaf(f, m, t);
  // Now the unit edge has a leaf, which becomes the hole.
  int u = isLeaf(f, f[1], 1) ? f[1] : f[1] + 1;
  if (!isLeaf(f, u, 1)) fail("hole after a chain", t);
  f[1] = u;
  if (!valid(f) || !earlier(f, t)) fail("descent by a chain", t);
  replays++;
}

// A chain that lowers the edge e_j to {h,p}: y_0=p,...,y_n, where side[i] is
// the side of the edge of length |h-y_i| that misses p. The last side is the
// single label v.
struct Lowering {
  int j = 0, p = 0, v = 0;
  vector<int> y;
};
static bool extendLowering(const View& g, int h, int n, vector<Set>& side,
                           Lowering& c) {
  for (Set s = side.back(); s; s &= s - 1) {
    int y = __builtin_ctzll(s), k = abs(h - y);
    if (k < 2 || k >= c.j) continue;
    Set q = g.below[k];
    if (has(q, c.p)) q = g.all & ~q;
    c.y.push_back(y);
    if (n == 1) {
      c.v = __builtin_ctzll(q);
      if (q == bit(c.v) && c.v && c.v < N &&
          find(c.y.begin(), c.y.end(), c.v) == c.y.end())
        return true;
    } else if (none_of(side.begin(), side.end(),
                       [&](Set r) { return q & r; })) {
      side.push_back(q);
      if (extendLowering(g, h, n - 1, side, c)) return true;
      side.pop_back();
    }
    c.y.pop_back();
  }
  return false;
}
static bool findLowering(const Tree& t, const View& g, Lowering& c) {
  int h = t[1];
  for (int n = 1; n <= 4; n++)
    for (int j = N; j >= 3; j--)
      for (int p : at(h, j)) {
        if (min(h, p) >= t[j]) continue;
        Set q = g.below[j];
        if (has(q, p)) q = g.all & ~q;
        vector<Set> side = {q};
        c.j = j, c.p = p, c.y = {p};
        if (extendLowering(g, h, n, side, c)) return true;
      }
  return false;
}
static void replayLowering(const Tree& t, const Lowering& c) {
  int h = t[1], y = c.y.back(), k = abs(h - y);
  Tree f = t;
  f[1] = c.v == h + 1 ? h - 1 : h;
  auto go = [&](Tree s) {
    if (!step(f, s)) fail("step that lowers an edge", t);
    f = s;
  };
  Tree s = slid(f, k, min(y, h));
  s[1] = c.v - 1 == h ? c.v : c.v - 1;
  go(s);
  for (size_t i = c.y.size() - 1; i-- > 0;)
    go(slid(f, abs(h - c.y[i]), min(c.y[i], h)));
  f[1] = c.v;
  if (!valid(f) || !earlier(f, t)) fail("lowered edge", t);
  for (int l = c.j + 1; l <= N; l++)
    if (f[l] != t[l]) fail("longer edges", t);
  replays++;
}

// For a stuck tree with the hole m: the length n of a shortest sequence from 0
// to m-1, where each label lies in the branch named by the one before. If n<=3,
// replay the slides that lead to {0,m}.
static int shortest(const Tree& t, const View& g, int m) {
  vector<int> from(m, -1), queue = {0}, y;
  from[0] = 0;
  for (size_t i = 0; i < queue.size() && from[m - 1] < 0; i++)
    for (Set s = g.below[m - queue[i]]; s; s &= s - 1) {
      int z = __builtin_ctzll(s);
      if (z < m && from[z] < 0) from[z] = queue[i], queue.push_back(z);
    }
  if (from[m - 1] < 0) fail("sequence to m-1", t);
  for (int z = m - 1; z; z = from[z]) y.push_back(z);
  y.push_back(0);
  reverse(y.begin(), y.end());
  int n = y.size() - 1;
  if (n > 3) return n;
  Tree f = t;
  f[1] = m;
  auto go = [&](int c, int x) {
    Tree s = slid(f, c, x);
    if (!step(f, s)) fail("slide for a shortest sequence", t);
    f = s;
  };
  if (n == 3 && (g.below[m - y[1]] & ~g.below[m - y[2]]) == 0) {
    go(m - y[2], y[2]);
    go(1, g.child[m - y[2]] - 1);
    go(m - y[1], y[1]);
  } else {
    go(1, m - 1);
    for (int i = n - 1; i >= 1; i--) go(m - y[i], y[i]);
  }
  go(m, 0);
  toUnitLeaf(f, m, t);
  replays++;
  return n;
}

// A chain 0=y_0,...,y_n in the full tree f with disjoint branches, the last of
// them with m.
static bool extendPull(const vector<Set>& below, int m, int n, Set used,
                       vector<int>& y) {
  Set q = below[m - y.back()];
  if (q & used) return false;
  if (n == 0) return has(q, m);
  for (Set s = q & (bit(m) - 1); s; s &= s - 1) {
    y.push_back(__builtin_ctzll(s));
    if (extendPull(below, m, n - 1, used | q, y)) return true;
    y.pop_back();
  }
  return false;
}
// Put the unit edge back at the hole of s and pull m home by slides. The new
// tree must be earlier than t.
static bool pull(const Tree& s, int m, const Tree& t) {
  Set all = (bit(N) << 1) - 1;
  for (int n = 0; n <= 8; n++)
    for (int unit : {int(s[1]), s[1] - 1}) {
      Tree f = s;
      f[1] = unit;
      vector<Set> below(m + 1);
      for (int c = 1; c <= m; c++) below[c] = all & ~sideOf(f, 0, c);
      vector<int> y = {0};
      if (!extendPull(below, m, n, 0, y)) continue;
      for (int i = n; i >= 0; i--) {
        Tree r = slid(f, m - y[i], y[i]);
        if (!step(f, r)) fail("slide that pulls m home", t);
        f = r;
      }
      toUnitLeaf(f, m, t);
      f[1] = isLeaf(f, f[1], 1) ? f[1] : f[1] + 1;
      if (!valid(f) || f[m] || !earlier(f, t)) fail("descent by pulling", t);
      replays++;
      return true;
    }
  return false;
}
// The first way to settle a stuck tree without a good chain: 1 by pulling m
// home, 2 by lowering another edge, 3 by a hole move that makes m the hole,
// followed by a good chain or by pulling, 4 by a slide of a length below m,
// followed by pulling, 5 none of these.
static int settle(const Tree& t, const View& g, int m) {
  int h = t[1];
  if (pull(t, m, t)) return 1;
  Lowering d;
  if (findLowering(t, g, d)) {
    replayLowering(t, d);
    return 2;
  }
  if (h < m && g.degree[m] == 1)
    for (int a : at(h, g.length[m])) {
      if (a == m) continue;
      Tree s = moved(t, m, g.length[m], a);
      if (!valid(s) || longest(s) != m) fail("the hole m", t);
      if (pull(s, m, t)) return 3;
      Chain c;
      if (goodChain(s, View(s), m, c)) {
        replayChain(s, View(s), m, c);
        return 3;
      }
    }
  for (int c = 2; c < m; c++)
    for (int a : pairs(g.below[c], g.all & ~g.below[c], c)) {
      if (a == t[c]) continue;
      Tree s = slid(t, c, a);
      if (!valid(s)) fail("first slide", t);
      if (pull(s, m, t)) return 4;
    }
  return 5;
}

static map<int, long> top_, other_;  // by the length of a shortest good chain
static map<int, long> sequence_;
static long trees_ = 0, stuck_ = 0, noTwo_ = 0, holeM_ = 0, noChain_ = 0;
static long settled_[2][6] = {};  // for holes other than m, and for the hole m
// Every tree with the hole m, stuck or not.
static void studyHoleM(const Tree& t, const View& g) {
  int m = longest(t);
  if (t[1] != m) return;
  Chain c;
  holeM_++;
  if (goodChain(t, g, m, c)) return replayChain(t, g, m, c);
  noChain_++;
  if (show-- > 0) {
    printf("  no good chain: N=%d hole %d positions", N, m);
    for (int l = 2; l <= N; l++) printf(" %d", t[l]);
    puts("");
  }
}
static void studyStuck(const Tree& t, const View& g, Tree& to) {
  stuck_++;
  int h = t[1], m = longest(t);
  if (h > m || (h > 1 && !t[h])) fail("hole of a stuck tree", t);
  if (has(g.below[m], m) || g.child[m] != t[m]) fail("branch of e_m", t);
  if (h == m)
    for (int c = 2; c <= N; c++)
      if (has(g.below[c], g.child[c] - 1)) fail("top label lemma", t);
  Chain c;
  bool good = h > 1 && goodChain(t, g, m, c);
  if (good) replayChain(t, g, m, c);
  (h == m ? top_ : other_)[good ? c.y.size() - 1 : -1]++;
  if (h == m) sequence_[shortest(t, g, m)]++;
  int way = good ? 0 : settle(t, g, m);
  settled_[h == m][way]++;
  bool two = twoMoves(t, g, to);
  noTwo_ += !two;
  if ((!two || way == 5) && show-- > 0) {
    printf("  %s%s: N=%d hole %d positions", two ? "" : "no two moves, ",
           way == 5 ? "not settled" : "settled", N, h);
    for (int l = 2; l <= N; l++) printf(" %d", t[l]);
    puts("");
  }
}
static void listStuck(const Tree& t) {
  if (isStar(t)) return;
  trees_++;
  View g(t);
  Tree to;
  studyHoleM(t, g);
  if (lowering(t, g, 2, true).empty()) studyStuck(t, g, to);
}

static long descents_ = 0, steps_ = 0;
static void descend(Tree t, function<bool()> more) {
  while (!isStar(t) && more()) {
    View g(t);
    vector<Tree> r = lowering(t, g);
    Tree to;
    if (r.size()) {
      to = r[pick(r.size())];
      if (!valid(to) || !earlier(to, t)) fail("lowering move", t);
    } else {
      studyStuck(t, g, to);
      if (to.empty()) return;
    }
    t = to, trees_++, steps_++;
  }
  descents_ += isStar(t);
}

static void hard(const Tree& start, bool small, function<bool()> more) {
  Tree t = start;
  auto energy = [&](const Tree& t, bool study) {
    if (isStar(t)) return 99.;
    View g(t);
    int m = longest(t), low = lowering(t, g).size();
    Chain c;
    int n = t[1] > 1 && goodChain(t, g, m, c) ? c.y.size() - 1 : 6;
    Tree to;
    trees_++;
    if (study) studyHoleM(t, g);
    if (study && !low) studyStuck(t, g, to);
    return low - 2.5 * n + (small && t[1] == m ? 6 : 0);
  };
  double e = energy(t, true);
  for (int i = 0; i < 4000 && more(); i++) {
    double heat = max(.25, 3 * (1 - i / 2500.));
    View g(t);
    Tree s;
    if (pick(4)) {
      int c = 2 + pick(N - 2);
      vector<int> to = pairs(g.below[c], g.all & ~g.below[c], c);
      s = slid(t, c, to[pick(to.size())]);
    } else {
      int y = 1 + pick(N - 1);
      if (y == t[1] || g.degree[y] != 1) continue;
      vector<int> to = at(t[1], g.length[y]);
      if (to.empty()) continue;
      int a = to[pick(to.size())];
      if (a == y) continue;
      s = moved(t, y, g.length[y], a);
    }
    if (s == t) continue;
    double f = energy(s, true);
    if (f <= e || exp((e - f) / heat) > pick(1000000) / 1e6) t = s, e = f;
  }
}

static function<void(const Tree&)> onTree = [](const Tree& t) {
  study(t, false);
};
static void list(int c, Tree& t, vector<int> up) {
  if (c == 1) return onTree(t);
  auto root = [&](int y) {
    while (up[y] != y) y = up[y];
    return y;
  };
  for (int a = 0; a + c <= N; a++) {
    if (a == t[1] || a + c == t[1]) continue;
    int p = root(a), q = root(a + c);
    if (p == q) continue;
    t[c] = a;
    up[p] = q;
    list(c - 1, t, up);
    up[p] = p;
  }
}

static bool randomTree(Tree& t, int bias) {
  t.assign(N + 1, 0);
  t[1] = 1 + pick(N - 1);
  vector<int> up(N + 1);
  iota(up.begin(), up.end(), 0);
  auto root = [&](int y) {
    while (up[y] != y) y = up[y] = up[up[y]];
    return y;
  };
  for (int c = N; c >= 2; c--) {
    vector<int> open;
    for (int a = 0; a + c <= N; a++)
      if (a != t[1] && a + c != t[1] && root(a) != root(a + c))
        open.push_back(a);
    if (open.empty()) return false;
    t[c] = open[0] == 0 && pick(100) < bias ? 0 : open[pick(open.size())];
    up[root(t[c])] = root(t[c] + c);
  }
  return true;
}

static void walk(function<bool()> more) {
  Tree t(N + 1, 0);
  t[1] = 1;
  auto energy = [](const Tree& t) {
    View g(t);
    double e = 0;
    int h = t[1];
    if (h > 1 && g.below[h] == bit(g.child[h])) e += 2;
    for (int c = 2; c <= N; c++)
      e += !t[c] ? .7 : c != h && has(g.below[c], c) ? 2 : 0;
    for (int w = 1; w < N; w++)
      if (w != h && g.isFree[w] && !g.children[w]) e += 2;
    return e;
  };
  double e = energy(t);
  for (int i = 0; i < 24000 && more(); i++) {
    double heat = max(.3, 2.5 * (1 - i / 6000.));
    View g(t);
    Tree s;
    if (pick(3)) {
      int c = 2 + pick(N - 2);
      vector<int> to = pairs(g.below[c], g.all & ~g.below[c], c);
      s = slid(t, c, to[pick(to.size())]);
    } else {
      int y = 1 + pick(N - 1);
      if (y == t[1] || g.degree[y] != 1 || g.length[y] == N) continue;
      vector<int> to = at(t[1], g.length[y]);
      if (to.empty()) continue;
      int a = to[pick(to.size())];
      if (a == y) continue;
      s = moved(t, y, g.length[y], a);
    }
    double f = energy(s);
    if (f <= e || exp((e - f) / heat) > pick(1000000) / 1e6) t = s, e = f;
    if (i > 5000 && i % 4 == 0) study(t, true);
  }
}

int main(int argc, char** argv) {
  string mode = argc > 1 ? argv[1] : "";
  bool order = mode == "stuck" || mode == "descend" || mode == "hard";
  if ((mode == "all" || mode == "stuck") && argc > 2) {
    N = atoi(argv[2]);
    if (order) onTree = listStuck;
    int only = argc > 4 ? atoi(argv[4]) : 0;
    show = argc > 3 ? atoi(argv[3]) : 0;
    Tree t(N + 1, 0);
    vector<int> up(N + 1);
    iota(up.begin(), up.end(), 0);
    for (int h = 1; h < N; h++)
      if (!only || h == only) t[1] = h, list(N, t, up);
    printf("N=%d:", N);
  } else if ((mode == "random" || mode == "paths" || order) && argc > 5) {
    rng.seed(atoi(argv[2]));
    int lo = atoi(argv[3]), hi = atoi(argv[4]);
    double seconds = atof(argv[5]);
    int bias = argc > 6 ? atoi(argv[6]) : 0;
    if (order) show = 5;
    auto start = chrono::steady_clock::now();
    auto more = [&] {
      return chrono::duration<double>(chrono::steady_clock::now() - start)
                 .count() < seconds;
    };
    while (more()) {
      N = lo + pick(hi - lo + 1);
      Tree t;
      if (mode == "paths") walk(more);
      else if (!randomTree(t, mode == "hard" ? pick(100) : bias)) continue;
      else if (mode == "descend") descend(t, more);
      else if (mode == "hard") hard(t, bias, more);
      else study(t, false);
    }
    printf("%s %d<=N<=%d:", mode.c_str(), lo, hi);
  } else {
    puts("see the comment at the top of this file for the modes");
    return 1;
  }
  if (order) {
    printf(" %ld trees,", trees_);
    if (mode == "descend") printf(" %ld descents to the star,", descents_);
    printf(" %ld stuck, %ld without two moves, %ld replays", stuck_, noTwo_,
           replays);
    if (holeM_)
      printf("\n  hole m, stuck or not: %ld trees, %ld without good chain",
             holeM_, noChain_);
    printf("\n  shortest good chains (-1: none) for the hole m:");
    for (auto& [d, m] : top_) printf(" %d:%ld", d, m);
    printf("; for other holes:");
    for (auto& [d, m] : other_) printf(" %d:%ld", d, m);
    for (int i = 0; i < 2; i++) {
      printf("\n  %s:", i ? "stuck with the hole m" : "stuck with other holes");
      const char* way[] = {"good chain", "pulling m", "lowering", "hole m",
                           "slide first", "none"};
      for (int k = 0; k < 6; k++) printf(" %s %ld,", way[k], settled_[i][k]);
    }
    printf("\n  shortest sequences for the hole m:");
    for (auto& [d, m] : sequence_) printf(" %d:%ld", d, m);
    puts("");
    return 0;
  }
  long n = 0;
  for (auto& [what, m] : count_) n += m;
  printf(" %ld trees;", n);
  for (auto& [what, m] : count_) printf(" %s %ld,", what.c_str(), m);
  printf(" %ld replays; moves", replays);
  for (auto& [d, m] : moves_) printf(" %d:%ld", d, m);
  puts("");
}
