// Pulling a label home through a chain of branches, for the graceful sliding
// conjecture. See workbook/graceful-sliding/staircases.md, "Pulling an end
// label home".
//
//   check_pulling all L R M [SHOW]
//   check_pulling random SEED LO HI SECONDS
//   check_pulling hard SEED LO HI SECONDS [SHOW]
//
// The free labels are 1,...,M. The labels -L+1,...,0 and M+1,...,M+R belong to
// one root, which a staircase of longer edges connects. The tree has one edge
// of each length 1,...,M. We only look at trees where the edge of length M is
// at neither of its two staircase positions {0,M} and {1,M+1}.
//
// For every such tree, and also for its reflection, the program
// - finds a shortest sequence from the root to a branch that contains M, and
//   checks that the edges named by it can all be put at M,
// - checks the order of the pieces after cutting these edges,
// - checks that a sequence with at most two branches has disjoint ones.
// Then it looks for a shortest chain with disjoint branches in the tree or in
// its reflection, and replays it slide by slide. If there is no chain, it tries
// to hang the pieces of the shortest sequence that hang on other pieces on the
// piece of the root instead, and replays this too. If that fails, it searches
// for the least number of slides of free lengths to a tree that has a chain.
// It looks for up to four slides and reports larger numbers as 5. Among these
// trees it counts those where turning the only nested piece is enough.
//
// It also tries the two parallelogram slides for every length in every tree
// that satisfies their condition.
//
// `all` lists all trees. `random` places the edges at random, longest first,
// with M between LO and HI, at most 7 root labels, and L,R>=1. `hard` changes
// trees step by step to have only long chains or none. It can meet the same
// tree more than once.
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

typedef uint64_t Set;
typedef vector<signed char> Tree;  // t[c] is the lower end of the edge e_c
static int L, R, M, show = 0;
static mt19937_64 rng;
static int pick(int n) { return rng() % n; }
static Set bit(int y) { return Set(1) << y; }
static bool has(Set s, int y) { return s >> y & 1; }
// The root is node 0.
static int node(int y) { return y < 1 || y > M ? 0 : y; }

static void fail(const char* what, const Tree& t) {
  printf("FAILED: %s, L=%d R=%d M=%d:", what, L, R, M);
  for (int c = 1; c <= M; c++) printf(" %d-%d", t[c], t[c] + c);
  puts("");
  exit(1);
}
static bool valid(const Tree& t) {
  vector<int> up(M + 1);
  iota(up.begin(), up.end(), 0);
  for (int c = 1; c <= M; c++) {
    if (t[c] < 1 - L || t[c] + c > M + R) return false;
    int a = node(t[c]), b = node(t[c] + c);
    while (up[a] != a) a = up[a];
    while (up[b] != b) b = up[b];
    if (a == b) return false;
    up[a] = b;
  }
  return true;
}

// below[c] is the part that e_c separates from the root, and child[c] is the
// end of e_c in it.
struct View {
  vector<Set> below;
  vector<int> child;
  View(const Tree& t) : below(M + 1), child(M + 1) {
    vector<vector<pair<int, int>>> next(M + 1);
    for (int c = 1; c <= M; c++) {
      int a = node(t[c]), b = node(t[c] + c);
      next[a].push_back({b, c});
      next[b].push_back({a, c});
    }
    function<Set(int, int)> go = [&](int y, int from) {
      Set s = bit(y);
      for (auto [z, c] : next[y])
        if (c != from) child[c] = z, s |= below[c] = go(z, c);
      return s;
    };
    go(0, 0);
  }
};
static bool home(const Tree& t) { return t[M] == 0 || t[M] == 1; }
// The reflection also exchanges L and R, which is left to the caller.
static Tree reflected(const Tree& t) {
  Tree r = t;
  for (int c = 1; c <= M; c++) r[c] = M + 1 - t[c] - c;
  return r;
}

// A shortest sequence 0=y_0,...,y_n,y_{n+1}=M and the pieces left by cutting
// the edges of the lengths M-y_0,...,M-y_n.
struct Sequence {
  vector<int> y, piece, parent;
  int n;
};
static Sequence study(const Tree& t) {
  View g(t);
  Sequence q;
  vector<int> from(M, -1), queue = {0};
  int last = -1;
  from[0] = 0;
  for (size_t i = 0; i < queue.size() && last < 0; i++) {
    int y = queue[i];
    Set b = g.below[M - y];
    if (has(b, M)) last = y;
    for (int z = 1; z < M; z++)
      if (has(b, z) && from[z] < 0) from[z] = y, queue.push_back(z);
  }
  if (last < 0) fail("sequence", t);
  vector<int>& y = q.y;
  for (int z = last; z; z = from[z]) y.push_back(z);
  y.push_back(0);
  reverse(y.begin(), y.end());
  int n = q.n = y.size() - 1;
  Tree s = t;
  for (int z : y) s[M - z] = z;
  if (!valid(s)) fail("all named edges at M", t);
  y.push_back(M);
  // Piece k contains y_k. Its upper edge is the one named by y_{k-1}.
  q.piece.assign(M + 1, 0);
  q.parent.assign(n + 2, 0);
  for (int z = 1; z <= M; z++) {
    int size = 99;
    for (int k = 1; k <= n + 1; k++) {
      Set b = g.below[M - y[k - 1]];
      int w = __builtin_popcountll(b);
      if (has(b, z) && w < size) q.piece[z] = k, size = w;
    }
  }
  for (int k = 1; k <= n + 1; k++) {
    int c = M - y[k - 1], r = g.child[c];
    int p = q.piece[node(t[c]) == r ? node(t[c] + c) : node(t[c])];
    if (q.piece[y[k]] != k || q.piece[r] != k) fail("piece", t);
    if (p && p <= k) fail("order of the pieces", t);
    if (n <= 1 && p) fail("two branches", t);
    q.parent[k] = p;
  }
  return q;
}
static long replays = 0;
// Slide the piece below each branch that hangs on another one to the piece of
// the root, and then pull M home.
static bool slideOut(Tree t) {
  Tree start = t;
  Sequence q = study(t);
  for (int k = q.n; k >= 2; k--) {
    if (!q.parent[k]) continue;
    int c = M - q.y[k - 1];
    bool done = false;
    for (int x = 1 - L; x + c <= M + R && !done; x++) {
      int u = node(x), v = node(x + c);
      if (q.piece[u] + q.piece[v] == k && !(q.piece[u] && q.piece[v]))
        t[c] = x, done = true;
    }
    if (!done) return false;
    if (!valid(t)) fail("slide of a piece", start);
  }
  for (int i = q.n; i >= 0; i--) {
    t[M - q.y[i]] = q.y[i];
    if (!valid(t)) fail("slide after pieces", start);
  }
  if (!home(t)) fail("end after pieces", start);
  replays++;
  return true;
}

// If exactly one piece K hangs on another one than the root's, pull M to the
// piece K+1, turn the branch so that it hangs by K, and continue.
static bool turn(Tree t) {
  Tree start = t;
  Sequence q = study(t);
  int k = 0;
  for (int i = 1; i <= q.n + 1; i++)
    if (q.parent[i]) {
      if (k) return false;
      k = i;
    }
  if (!k) return false;
  int c = M - q.y[k];
  bool done = false;
  for (int x = 1 - L; x + c <= M + R && !done; x++) {
    int a = q.piece[node(x)], b = q.piece[node(x + c)];
    if (max(a, b) != k || a == b) continue;
    done = true;
    for (int i = q.n; i >= 0; i--) {
      if (i == k) {
        t[c] = x;
      } else {
        t[M - q.y[i]] = q.y[i];
      }
      if (!valid(t)) fail("slide after turning", start);
    }
    if (!home(t)) fail("end after turning", start);
    replays++;
  }
  return done;
}
// Let the edge {x,z} of length c hang a branch without M by its lower end x.
// If the branch of the length M-z contains z and M, but not M-c, then this
// length can slide to {x,M-c}, and then c to {M-c,M}.
static long parallelograms = 0;
static void parallelogram(const Tree& t) {
  View g(t);
  for (int c = 1; c < M; c++) {
    int x = t[c], z = x + c, b = M - z, y = M - c;
    if (x < 1 || z >= M || g.child[c] != x || has(g.below[c], M)) continue;
    if (!has(g.below[b], z) || !has(g.below[b], M) || has(g.below[b], y))
      continue;
    Tree s = t;
    s[b] = x;
    if (!valid(s)) fail("first parallelogram slide", t);
    s[c] = y;
    if (!valid(s)) fail("second parallelogram slide", t);
    parallelograms++;
  }
}

// Is there a chain 0=y_0,...,y_n with disjoint branches, the last with M?
static bool extend(const View& g, int n, Set used, vector<int>& y) {
  Set q = g.below[M - y.back()];
  if (q & used) return false;
  if (n == 0) return has(q, M);
  for (int z = 1; z < M; z++)
    if (has(q, z)) {
      y.push_back(z);
      if (extend(g, n - 1, used | q, y)) return true;
      y.pop_back();
    }
  return false;
}
// The length of a shortest chain in the tree or its reflection, or -1.
static int chain(const Tree& t, int most, Tree& s, vector<int>& y) {
  Tree u = reflected(t);
  View g(t), h(u);
  for (int n = 0; n <= most; n++) {
    y = {0};
    if (extend(g, n, 0, y)) return s = t, n;
    y = {0};
    if (extend(h, n, 0, y)) return s = u, n;
  }
  return -1;
}
static int pull(const Tree& t, int most = 99) {
  Tree s;
  vector<int> y;
  int n = chain(t, min(most, M), s, y);
  if (n < 0) return n;
  bool reflect = s != t;
  if (reflect) swap(L, R);
  if (!valid(s)) fail("reflection", s);
  for (int i = n; i >= 0; i--) {
    s[M - y[i]] = y[i];
    if (!valid(s)) fail("slide", s);
  }
  if (!home(s)) fail("end of a chain", s);
  if (reflect) swap(L, R);
  replays++;
  return n;
}

static void slides(const Tree& t, function<bool(const Tree&)> visit) {
  View g(t);
  for (int c = M; c >= 1; c--)
    for (int x = 1 - L; x + c <= M + R; x++)
      if (x != t[c] &&
          has(g.below[c], node(x)) != has(g.below[c], node(x + c))) {
        Tree s = t;
        s[c] = x;
        if (visit(s)) return;
      }
}
static int distance(const Tree& t) {
  set<Tree> seen = {t};
  vector<Tree> level = {t};
  for (int d = 1; d <= 4; d++) {
    vector<Tree> next;
    bool found = false;
    for (const Tree& s : level) {
      slides(s, [&](const Tree& r) {
        if (!seen.insert(r).second) return false;
        if (home(r) || pull(r) >= 0) return found = true;
        next.push_back(r);
        return false;
      });
      if (found) return d;
    }
    level.swap(next);
  }
  return 5;
}

static map<int, long> chains, away;
static long out = 0, turned = 0;
static void test(const Tree& t) {
  Tree r = reflected(t);
  bool one = slideOut(t), three = turn(t);
  parallelogram(t);
  swap(L, R);
  bool two = slideOut(r), four = turn(r);
  parallelogram(r);
  swap(L, R);
  int n = pull(t);
  if (n >= 0) {
    chains[n]++;
    return;
  }
  if (one || two) {
    out++;
    return;
  }
  int d = distance(t);
  away[d]++;
  turned += three || four;
  if (d > 2 && show-- > 0) {
    printf("  %d slides to a chain: L=%d R=%d M=%d:", d, L, R, M);
    for (int c = 1; c <= M; c++) printf(" %d-%d", t[c], t[c] + c);
    puts("");
  }
}

static void list(int c, Tree& t, vector<int>& up) {
  if (c == 0) return test(t);
  for (int x = 1 - L; x + c <= M + R; x++) {
    if (c == M && (x == 0 || x == 1)) continue;
    int a = node(x), b = node(x + c);
    while (up[a] != a) a = up[a];
    while (up[b] != b) b = up[b];
    if (a == b) continue;
    t[c] = x;
    up[a] = b;
    list(c - 1, t, up);
    up[a] = a;
  }
}
static bool randomTree(Tree& t) {
  t.assign(M + 1, 0);
  vector<int> up(M + 1);
  iota(up.begin(), up.end(), 0);
  auto find = [&](int y) {
    while (up[y] != y) y = up[y];
    return y;
  };
  for (int c = M; c >= 1; c--) {
    vector<int> open;
    for (int x = 1 - L; x + c <= M + R; x++)
      if (!(c == M && (x == 0 || x == 1)) &&
          find(node(x)) != find(node(x + c)))
        open.push_back(x);
    if (open.empty()) return false;
    t[c] = open[pick(open.size())];
    up[find(node(t[c]))] = find(node(t[c] + c));
  }
  return true;
}
static void hard(Tree t, function<bool()> more) {
  auto energy = [](const Tree& t) {
    int n = pull(t, 8);
    return n < 0 ? -30. : -3. * n;
  };
  double e = energy(t);
  for (int i = 0; i < 1200 && more(); i++) {
    double heat = max(.3, 5 * (1 - i / 900.));
    vector<Tree> next;
    slides(t, [&](const Tree& s) {
      if (!home(s)) next.push_back(s);
      return false;
    });
    if (next.empty()) return;
    Tree s = next[pick(next.size())];
    double f = energy(s);
    if (f > e && exp((e - f) / heat) <= pick(1000000) / 1e6) continue;
    t = s, e = f;
    if (e < -24) test(t);
  }
}

int main(int argc, char** argv) {
  string mode = argc > 1 ? argv[1] : "";
  if (mode == "all" && argc > 4) {
    L = atoi(argv[2]), R = atoi(argv[3]), M = atoi(argv[4]);
    if (argc > 5) show = atoi(argv[5]);
    Tree t(M + 1, 0);
    vector<int> up(M + 1);
    iota(up.begin(), up.end(), 0);
    list(M, t, up);
    printf("L=%d R=%d M=%d:", L, R, M);
  } else if ((mode == "random" || mode == "hard") && argc > 5) {
    rng.seed(atoi(argv[2]));
    int lo = atoi(argv[3]), hi = atoi(argv[4]);
    double seconds = atof(argv[5]);
    if (argc > 6) show = atoi(argv[6]);
    auto start = chrono::steady_clock::now();
    auto more = [&] {
      return chrono::duration<double>(chrono::steady_clock::now() - start)
                 .count() < seconds;
    };
    while (more()) {
      M = lo + pick(hi - lo + 1);
      int k = 3 + pick(5);
      L = 1 + pick(k - 1), R = k - L;
      Tree t;
      if (!randomTree(t)) continue;
      if (mode == "random") test(t);
      else hard(t, more);
    }
    printf("%s %d<=M<=%d:", mode.c_str(), lo, hi);
  } else {
    puts("see the comment at the top of this file for the modes");
    return 1;
  }
  long n = 0;
  for (auto& [d, k] : chains) n += k;
  printf(" %ld with a chain, n =", n);
  for (auto& [d, k] : chains) printf(" %d:%ld", d, k);
  printf("; %ld after sliding pieces out", out);
  printf("; others by slides to a chain:");
  for (auto& [d, k] : away) printf(" %d:%ld", d, k);
  printf("; %ld of these by turning", turned);
  printf("; %ld replays, %ld parallelograms\n", replays, parallelograms);
}
