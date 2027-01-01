// Enlarging the branch below the longest free edge, for the graceful sliding
// conjecture. See workbook/graceful-sliding/staircases.md, "Enlarging the
// branch of the longest free edge".
//
//   check_growth all L R M [SHOW]
//   check_growth climb SEED LO HI SUM SECONDS [SHOW]
//   check_growth needed SEED LO HI SUM SECONDS [SHOW]
//   check_growth planted K SEED LO HI SUM SECONDS [SHOW]
//   check_growth walk K SEED LO HI SUM SECONDS [SHOW]
//   check_growth walkall K SEED LO HI SUM SECONDS [SHOW]
//   check_growth family M [SHOW]
//   check_growth middle M [SHOW]
//   check_growth tree L R M X1 ... XM
//   check_growth outer L R M
//
// The free labels are 1,...,M. The labels -L+1,...,0 and M+1,...,M+R belong to
// one root, which a staircase of longer edges connects. The tree has one edge
// of each length 1,...,M. Let F be the branch below the edge of length M, which
// never moves here. We only look at trees where F contains neither 1 nor M.
//
// For every such tree the program searches in three steps.
// 1. It slides edges outside F without changing F, until one more slide hangs a
//    branch on F. It reports the number of slides before the last one.
// 2. If there is no such way, it compares the tree with the usual shape: let K
//    be the smaller number of free labels on one side of F. Then the branch
//    below the edge of length M-K contains 1,...,K and M-K+1,...,M, and exactly
//    one of its labels can be joined to the root by this length. Other trees
//    are counted as K = -1. Then it also uses slides inside F, and looks for an
//    exchange or a detour. An exchange is a pair of slides after which F
//    contains a further branch. A detour is a triple of slides after which F
//    contains 1 or M or has more labels.
// 3. If this fails too, it allows all slides except those of length M, and
//    reports the number of slides until F contains 1 or M or has more labels.
// If step 3 is needed, the program also takes all trees that slides keeping F
// reach, and reports the least number of slides from one of them.
// The last slides in steps 1 and 2 and all paths in step 3 are replayed.
//
// In the main shape, a label u hangs on the root by length M-1, and 1 and M
// hang directly on u. For these trees the program also replays the escapes with
// two and with three slides that the workbook proves, and counts them. For the
// trees without growth it reports how many have the main shape with u between
// L+2 and R+1, or between M-L and M-R-1. If such a tree has 2 and M-1 in F, it
// looks for a chain that pulls 2 or M-1 inside F, slides along it, and checks
// that there is an exchange or a detour afterwards. It reports the lengths of
// these chains, where 0 means an exchange or detour at once, and -1 no chain.
//
// `all` tests all trees with eight threads. `climb` starts with random trees
// with M between LO and HI, L,R>=1 and L+R<=SUM. It enlarges F step by step, by
// few labels if possible, and tests all trees on the way. So it meets many
// trees with a large branch F, and can meet the same tree more than once.
// `needed` does the same only for the cases that the conjecture still needs,
// which are those with L,R<=M-2 and L+R+M>=26. There, L+R is at most SUM above
// its least value. `planted` takes the same cases, but it starts with trees
// where 1,...,K and M-K+1,...,M hang on one label, which hangs on the root by
// length M-K. It also continues if there is no exchange or detour. `walk`
// starts in the same way, climbs to a tree without growth, and walks at random
// among trees without growth. It prefers trees with few exchanges and detours,
// and tests those where the weighted number of these moves is at most 6. So it
// looks for exceptions, and can meet the same tree more than once. `walkall`
// does the same for all L,R<=M-2, where L+R is at most SUM above 3.
// `middle` tests all trees for L=1 and R=2 where 1 and M hang on 3, and 3 and 4
// hang on the root by lengths M-1 and M-2. `family` tests those of them where F
// contains all free labels but 1, 3, 4 and M. `tree` tests the single tree with
// the edges {X1,X1+1},{X2,X2+2},....
//
// `outer` takes all trees where the edge of length M is at none of its two
// staircase positions. It counts the slides of any lengths to a tree with this
// edge at such a position, with R>=2 and no edge at the label M+R, or with L>=2
// and no edge at 1-L.
//
// Searches stop after 400,000 trees and are counted as open.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <mutex>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>
using namespace std;

typedef uint64_t Set;
const int SIZE = 48;
const size_t MOST = 400000;
static int L, R, M;
static atomic<int> show{0};
struct Tree {
  signed char x[SIZE];  // x[c] is the lower end of the edge of length c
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
// The root is node 0.
static int node(int y) { return y < 1 || y > M ? 0 : y; }
static bool has(Set s, int y) { return s >> y & 1; }
static int size(Set s) { return __builtin_popcountll(s); }
static bool ends(Set s) { return has(s, 1) || has(s, M); }

static void print(const char* what, const Tree& t) {
  static mutex lock;
  lock_guard<mutex> hold(lock);
  printf("  %s, L=%d R=%d M=%d:", what, L, R, M);
  for (int c = 1; c <= M; c++) printf(" %d-%d", t.x[c], t.x[c] + c);
  puts("");
}
static void fail(const char* what, const Tree& t) {
  print(what, t);
  exit(1);
}
static bool valid(const Tree& t) {
  int up[SIZE];
  iota(up, up + M + 1, 0);
  for (int c = 1; c <= M; c++) {
    if (t.x[c] < 1 - L || t.x[c] + c > M + R) return false;
    int a = node(t.x[c]), b = node(t.x[c] + c);
    while (up[a] != a) a = up[a];
    while (up[b] != b) b = up[b];
    if (a == b) return false;
    up[a] = b;
  }
  return true;
}
// below[c] is the part that the edge of length c separates from the root.
static void branches(const Tree& t, Set* below) {
  int head[SIZE], next[2 * SIZE], to[2 * SIZE], k = 0;
  int order[SIZE], upper[SIZE], parent[SIZE], n = 1;
  Set sub[SIZE];
  fill(head, head + M + 1, -1);
  for (int c = 1; c <= M; c++) {
    int a = node(t.x[c]), b = node(t.x[c] + c);
    to[k] = b, next[k] = head[a], head[a] = k++;
    to[k] = a, next[k] = head[b], head[b] = k++;
  }
  order[0] = 0, upper[0] = 0, parent[0] = -1;
  for (int i = 0; i < n; i++) {
    int y = order[i];
    sub[y] = Set(1) << y;
    for (int e = head[y]; e >= 0; e = next[e])
      if (e / 2 + 1 != upper[i])
        order[n] = to[e], upper[n] = e / 2 + 1, parent[n++] = y;
  }
  for (int i = n - 1; i > 0; i--)
    below[upper[i]] = sub[order[i]], sub[parent[i]] |= sub[order[i]];
}
static Set branch(const Tree& t) {
  Set below[SIZE];
  branches(t, below);
  return below[M];
}
// The lower end of a pair of length c between two sets of free labels, or 0.
static int join(Set a, Set b, int c) {
  Set low = (a & b >> c) | (b & a >> c);
  return low ? __builtin_ctzll(low) : 0;
}

// Calls visit(s, c, u, v) for all trees s that one slide of an edge of length
// c<M gives, where u and v are the new ends. Stops if visit returns true.
template <class F>
static bool slides(const Tree& t, const Set* below, F visit) {
  for (int c = 1; c < M; c++)
    for (int x = 1 - L; x + c <= M + R; x++) {
      int u = node(x), v = node(x + c);
      if (x == t.x[c] || has(below[c], u) == has(below[c], v)) continue;
      Tree s = t;
      s.x[c] = x;
      if (visit(s, c, u, v)) return true;
    }
  return false;
}
// Does one slide hang a branch on F?
static bool grows(const Tree& t, const Set* below) {
  Set f = below[M];
  for (int c = 1; c < M; c++) {
    if (!(below[c] & ~f)) continue;
    int x = join(below[c], f, c);
    if (!x) continue;
    Tree s = t;
    s.x[c] = x;
    if (!valid(s) || branch(s) != (f | below[c])) fail("FAILED growth", t);
    return true;
  }
  return false;
}
// An exchange: the edge b below F takes its branch S to a branch X outside F,
// and then the upper edge c of X is moved to join S to the rest of F.
static bool exchanges(const Tree& t, const Set* below) {
  Set f = below[M];
  for (int c = 1; c < M; c++) {
    if (!(below[c] & ~f)) continue;
    for (int b = 1; b < M; b++) {
      if (below[b] & ~f) continue;
      int x = join(below[b], below[c], b), y = join(below[b], f & ~below[b], c);
      if (!x || !y) continue;
      Tree s = t;
      s.x[b] = x;
      bool good = valid(s);
      s.x[c] = y;
      if (!good || !valid(s) || branch(s) != (f | below[c]))
        fail("FAILED exchange", t);
      return true;
    }
  }
  return false;
}
// A detour: the edge b below F takes its branch S to a branch X outside F. Then
// the upper edge c of X is moved to join S to the root or to another branch
// outside F. A third slide takes a branch back to the rest of F that contains 1
// or M, or has more labels than S.
static bool detours(const Tree& t, const Set* below) {
  Set f = below[M];
  for (int c = 1; c < M; c++) {
    if (!(below[c] & ~f)) continue;
    for (int b = 1; b < M; b++) {
      if (below[b] & ~f) continue;
      int x = join(below[b], below[c], b);
      if (!x) continue;
      Tree s = t;
      s.x[b] = x;
      if (!valid(s)) fail("FAILED detour", t);
      Set moved = below[b] | below[c];
      for (int y = 1 - L; y + c <= M + R; y++) {
        int u = node(y), v = node(y + c);
        if (has(moved, u) == has(moved, v)) continue;
        if (!has(below[b], u) && !has(below[b], v)) continue;
        if (has(f & ~below[b], u) || has(f & ~below[b], v)) continue;
        s.x[c] = y;
        if (!valid(s)) fail("FAILED detour", t);
        Set now[SIZE];
        branches(s, now);
        if (now[M] != (f & ~below[b])) fail("FAILED detour", t);
        for (int d = 1; d < M; d++) {
          if (!(now[d] & ~now[M])) continue;
          if (!ends(now[d]) && size(now[d]) <= size(below[b])) continue;
          int w = join(now[d], now[M], d);
          if (!w) continue;
          Tree r = s;
          r.x[d] = w;
          Set g = branch(r);
          if (!valid(r) || (!ends(g) && size(g) <= size(f)))
            fail("FAILED detour", t);
          return true;
        }
      }
    }
  }
  return false;
}
// The number of slides that keep F before a growing slide, or, with slides
// inside F, before an exchange or a detour. It is -1 if there is no such way,
// and -2 if the search is too large.
static int enlarge(const Tree& start, bool inside) {
  unordered_set<Tree, Hash> seen = {start};
  vector<Tree> queue = {start};
  vector<int> depth = {0};
  for (size_t i = 0; i < queue.size(); i++) {
    if (queue.size() > MOST) return -2;
    Tree t = queue[i];
    Set below[SIZE];
    branches(t, below);
    if (grows(t, below)) return depth[i];
    if (inside && (exchanges(t, below) || detours(t, below))) return depth[i];
    Set f = below[M];
    slides(t, below, [&](const Tree& s, int c, int u, int v) {
      bool in = !(below[c] & ~f);
      if (in && (!inside || !has(f, u) || !has(f, v))) return false;
      if (!seen.insert(s).second) return false;
      queue.push_back(s);
      depth.push_back(depth[i] + 1);
      return false;
    });
  }
  return -1;
}
// The shape of a tree where step 1 fails. Returns K.
static int shape(const Tree& t) {
  Set below[SIZE];
  branches(t, below);
  Set f = below[M], need = 0;
  int low = __builtin_ctzll(f), high = 63 - __builtin_clzll(f), contacts = 0;
  int k = min(low - 1, M - high), c = M - k;
  for (int j = 1; j <= k; j++) need |= Set(1) << j | Set(1) << (c + j);
  for (int z = 1; z <= M; z++)
    if (has(below[c], z))
      contacts += (z + c > M && z + c <= M + R) || (z <= c && z - c > -L);
  if ((need & ~below[c]) || contacts != 1) return -1;
  return k;
}
// The label u of the main shape, or 0.
static int middle(const Tree& t, const Set* below) {
  for (int u = 2; u < M; u++) {
    if (!has(below[M - 1], u)) continue;
    if (t.x[M - 1] != u && t.x[M - 1] + M - 1 != u) continue;
    if (t.x[u - 1] == 1 && t.x[M - u] == u) return u;
  }
  return 0;
}
// A position of the edge of length M-1 that joins z to the root, or SIZE.
static int contact(int z) {
  if (z + M - 1 > M && z + M - 1 <= M + R) return z;
  if (z - M + 1 < 1 && z - M + 1 >= 1 - L) return z - M + 1;
  return SIZE;
}
// Replays slides, given as lengths and lower ends. Each of them has to be a
// slide, and F has to contain 1 or M at the end.
static void replay(const Tree& t, vector<pair<int, int>> path) {
  Tree s = t;
  for (auto [c, x] : path) {
    s.x[c] = x;
    if (!valid(s)) fail("FAILED escape", t);
  }
  if (!ends(branch(s))) fail("FAILED escape", t);
}
// The number of slides of a proved escape from the main shape, or 0.
static int escape(const Tree& t, const Set* below) {
  int u = middle(t, below), v = M + 1 - u;
  if (!u) return 0;
  Set f = below[M];
  if (has(f, v))
    for (int z = 2; z < M; z++) {
      bool left = has(below[u - 1], z), right = has(below[M - u], z);
      if ((!left && !right) || contact(z) == SIZE) continue;
      int c = left ? u - 1 : M - u;
      replay(t, {{M - 1, contact(z)}, {c, left ? v : 1}});
      return 2;
    }
  if (u <= L + 1 && (has(f, v) || (2 * u - 1 < M && has(f, 2 * u - 1)))) {
    int x = has(f, v) ? v : u;
    replay(t, {{u - 1, 2 - u}, {M - 1, 1}, {u - 1, x}});
    return 3;
  }
  if (u >= M - R && (has(f, v) || (2 * u > M + 1 && has(f, 2 * u - M)))) {
    int x = has(f, v) ? 1 : 2 * u - M;
    replay(t, {{M - u, M}, {M - 1, 1}, {M - u, x}});
    return 3;
  }
  return 0;
}
// The least number of slides of any lengths below M to a better tree.
static int distance(const Tree& start) {
  Set f = branch(start);
  unordered_set<Tree, Hash> seen = {start};
  vector<Tree> queue = {start};
  vector<int> depth = {0}, from = {-1};
  int result = -1;
  for (size_t i = 0; i < queue.size() && result == -1; i++) {
    if (queue.size() > MOST) return -2;
    Tree t = queue[i];
    Set below[SIZE];
    branches(t, below);
    slides(t, below, [&](const Tree& s, int, int, int) {
      if (!seen.insert(s).second) return false;
      queue.push_back(s);
      depth.push_back(depth[i] + 1);
      from.push_back(i);
      Set g = branch(s);
      if (!ends(g) && size(g) <= size(f)) return false;
      result = depth[i] + 1;
      for (int j = queue.size() - 1; j > 0; j = from[j])
        if (!valid(queue[j])) fail("FAILED path", start);
      return true;
    });
  }
  return result;
}

// The least number of slides to a better tree from any tree that slides keeping
// F reach.
static int classDistance(const Tree& start) {
  unordered_set<Tree, Hash> seen = {start};
  vector<Tree> queue = {start};
  int best = SIZE;
  for (size_t i = 0; i < queue.size() && queue.size() < 20000; i++) {
    Tree t = queue[i];
    int d = distance(t);
    if (d >= 0) best = min(best, d);
    Set below[SIZE];
    branches(t, below);
    Set f = below[M];
    slides(t, below, [&](const Tree& s, int c, int u, int v) {
      bool in = !(below[c] & ~f);
      if (in ? !has(f, u) || !has(f, v) : has(f, u) || has(f, v)) return false;
      if (seen.insert(s).second) queue.push_back(s);
      return false;
    });
  }
  return best;
}
// Chains that pull the label q inside F, which is M-1 or 2. The label y has to
// be in the branch of c, which is disjoint from the branches used before. Then
// q is pulled to all earlier labels, and there has to be an exchange or detour.
static bool chain(const Tree& t, const Set* below, int q, int y, Set used,
                  vector<int>& path, size_t most) {
  Set f = below[M];
  for (int c = 1; c < M; c++) {
    if ((below[c] & ~f) || !has(below[c], y) || (below[c] & used)) continue;
    Tree s = t;
    for (int z : path) {
      s.x[abs(q - z)] = min(q, z);
      if (!valid(s)) fail("FAILED chain", t);
    }
    Set now[SIZE];
    branches(s, now);
    if (now[M] != f || now[c] != (used | below[c])) fail("FAILED chain", t);
    if (exchanges(s, now) || detours(s, now)) return true;
    int z = q == 2 ? q + c : q - c;
    if (path.size() == most || z < 2 || z > M - 1 || !has(f, z)) continue;
    path.push_back(z);
    if (chain(t, below, q, z, used | below[c], path, most)) return true;
    path.pop_back();
  }
  return false;
}
// The length of a shortest chain, or -1.
static int pulls(const Tree& t, const Set* below) {
  if (exchanges(t, below) || detours(t, below)) return 0;
  for (size_t most = 1; most <= 4; most++)
    for (int q : {2, M - 1}) {
      vector<int> path;
      if (chain(t, below, q, q, 0, path, most)) return path.size();
    }
  return -1;
}

// A weighted number of growth slides, exchanges and simple detours.
static double moves(const Tree& t) {
  Set below[SIZE];
  branches(t, below);
  Set f = below[M];
  auto pairs = [](Set a, Set b, int c) { return size(a & b >> c) +
                                                size(b & a >> c); };
  double sum = 0;
  for (int c = 1; c < M; c++) {
    if (!(below[c] & ~f)) continue;
    sum += 4 * pairs(below[c], f, c);
    for (int b = 1; b < M; b++) {
      if ((below[b] & ~f) || !pairs(below[b], below[c], b)) continue;
      sum += pairs(below[b], f & ~below[b], c);
      bool root = false;
      for (int z = 1; z <= M; z++)
        if (has(below[b], z))
          root = root || (z + c > M && z + c <= M + R) ||
                 (z <= c && z - c > -L);
      if (root && ends(below[c]))
        sum += .5 * pairs(below[c], f & ~below[b], b);
    }
  }
  return sum;
}
struct Count {
  map<int, long> near, chains;
  map<int, long> grow, shapes, swap, away;
  map<int, long> ways;  // proved escapes from the main shape; 1: main shape
  map<int, long> hard;  // without growth: 1 if u is in the middle, otherwise 0
  map<string, long> left;
  void add(const Count& a) {
    for (auto& [d, n] : a.grow) grow[d] += n;
    for (auto& [d, n] : a.shapes) shapes[d] += n;
    for (auto& [d, n] : a.swap) swap[d] += n;
    for (auto& [d, n] : a.away) away[d] += n;
    for (auto& [d, n] : a.ways) ways[d] += n;
    for (auto& [d, n] : a.hard) hard[d] += n;
    for (auto& [d, n] : a.left) left[d] += n;
    for (auto& [d, n] : a.near) near[d] += n;
    for (auto& [d, n] : a.chains) chains[d] += n;
  }
  bool test(const Tree& t) {
    Set below[SIZE];
    branches(t, below);
    int u = middle(t, below), way = escape(t, below);
    if (u) ways[1]++;
    if (way) ways[way]++;
    int d = enlarge(t, false);
    grow[d]++;
    if (d != -1) return true;
    int k = shape(t);
    shapes[k]++;
    bool low = L + 2 <= u && u <= R + 1;
    bool high = M - L <= u && u <= M - R - 1;
    hard[u && (low || high)]++;
    if (u && has(below[M], 2) && has(below[M], M - 1))
      chains[pulls(t, below)]++;
    d = enlarge(t, true);
    swap[d]++;
    if (d != -1) return true;
    away[distance(t)]++;
    near[classDistance(t)]++;
    left["(" + to_string(L) + "," + to_string(R) + "," + to_string(M) + ")"]++;
    if (show-- > 0) print("no exchange or detour", t);
    return false;
  }
};
// The number of slides to a tree with the edge of length M at a staircase
// position, or without an edge at an extreme outer label of an interval with at
// least two labels.
static int outer(const Tree& start) {
  unordered_set<Tree, Hash> seen = {start};
  vector<Tree> queue = {start};
  vector<int> depth = {0};
  for (size_t i = 0; i < queue.size(); i++) {
    if (queue.size() > MOST) return -2;
    Tree t = queue[i];
    bool low = false, high = false;
    for (int c = 1; c <= M; c++)
      low = low || t.x[c] == 1 - L, high = high || t.x[c] + c == M + R;
    if (t.x[M] == 0 || t.x[M] == 1 || (L > 1 && !low) || (R > 1 && !high))
      return depth[i];
    Set below[SIZE];
    branches(t, below);
    for (int c = 1; c <= M; c++)
      for (int x = 1 - L; x + c <= M + R; x++) {
        if (has(below[c], node(x)) == has(below[c], node(x + c))) continue;
        Tree s = t;
        s.x[c] = x;
        if (!seen.insert(s).second) continue;
        queue.push_back(s);
        depth.push_back(depth[i] + 1);
      }
  }
  return -1;
}
static bool outerMode = false;
static map<int, int> pinned;  // fixed lower ends for `family` and `middle`
static Set inner = 0;         // for `family`, the labels of the other edges
static map<int, long> slidesOut[8];

static void list(int c, Tree& t, int* up, int thread, long& k, Count& count) {
  if (c == 0) {
    if (outerMode)
      slidesOut[thread][outer(t)]++;
    else if (!ends(branch(t)))
      count.test(t);
    return;
  }
  for (int x = 1 - L; x + c <= M + R; x++) {
    if (c == M && (x == 0 || x == 1)) continue;
    if (pinned.count(c) && pinned.at(c) != x) continue;
    int a = node(x), b = node(x + c);
    if (inner && !pinned.count(c) && (!has(inner, a) || !has(inner, b)))
      continue;
    while (up[a] != a) a = up[a];
    while (up[b] != b) b = up[b];
    if (a == b) continue;
    if (c == max(1, M - 7 + 3 * !pinned.size()) && k++ % 8 != thread) continue;
    t.x[c] = x;
    up[a] = b;
    list(c - 1, t, up, thread, k, count);
    up[a] = a;
  }
}

static mt19937_64 rng;
static int pick(int n) { return rng() % n; }
static bool randomTree(Tree& t) {
  int up[SIZE];
  memset(&t, 0, sizeof t);
  iota(up, up + M + 1, 0);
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
    t.x[c] = open[pick(open.size())];
    up[find(node(t.x[c]))] = find(node(t.x[c] + c));
  }
  return true;
}
// A random tree where 1,...,k and M-k+1,...,M hang on a label u, and u hangs on
// the root by length M-k.
static bool plantedTree(Tree& t, int k) {
  vector<int> centers;
  for (int u = k + 1; u <= M - k; u++)
    if (u <= R + k || u >= M - k + 1 - L) centers.push_back(u);
  if (centers.empty()) return false;
  int u = centers[pick(centers.size())], up[SIZE];
  bool used[SIZE] = {};
  memset(&t, 0, sizeof t);
  iota(up, up + M + 1, 0);
  auto find = [&](int y) {
    while (up[y] != y) y = up[y];
    return y;
  };
  auto put = [&](int c, int x) {
    int a = find(node(x)), b = find(node(x + c));
    if (c < 1 || used[c] || a == b) return false;
    used[c] = true, t.x[c] = x, up[a] = b;
    return true;
  };
  if (!put(M - k, u <= R + k ? u : u - M + k)) return false;
  for (int j = 1; j <= k; j++)
    if (!put(u - j, j) || !put(M + 1 - j - u, u)) return false;
  for (int c = M; c >= 1; c--) {
    if (used[c]) continue;
    vector<int> open;
    for (int x = 1 - L; x + c <= M + R; x++)
      if (!(c == M && (x == 0 || x == 1)) &&
          find(node(x)) != find(node(x + c)))
        open.push_back(x);
    if (open.empty() || !put(c, open[pick(open.size())])) return false;
  }
  return valid(t);
}
// One step up. Without a growing slide that keeps 1 and M outside, take a
// random slide that keeps F.
static bool climb(Tree& t) {
  Set below[SIZE];
  branches(t, below);
  Set f = below[M];
  vector<Tree> better, same;
  int least = 99;
  slides(t, below, [&](const Tree& s, int c, int u, int v) {
    bool in = !(below[c] & ~f);
    if (in) {
      if (has(f, u) && has(f, v)) same.push_back(s);
    } else if (!has(f, u) && !has(f, v)) {
      same.push_back(s);
    } else if (!ends(below[c])) {
      int n = size(below[c]);
      if (n < least) least = n, better.clear();
      if (n == least) better.push_back(s);
    }
    return false;
  });
  if (!better.empty()) {
    t = better[pick(better.size())];
    return true;
  }
  if (same.empty() || !pick(12)) return false;
  t = same[pick(same.size())];
  return true;
}

// A random slide that leaves 1 and M outside F and the edge of length M away
// from its staircase positions. Returns false if the first choice fails.
static bool step(Tree& t) {
  int c = 1 + pick(M), x = 1 - L + pick(M + R + L - c);
  if (x == t.x[c] || (c == M && (x == 0 || x == 1))) return false;
  Set below[SIZE];
  branches(t, below);
  if (has(below[c], node(x)) == has(below[c], node(x + c))) return false;
  Tree s = t;
  s.x[c] = x;
  if (ends(branch(s))) return false;
  t = s;
  return true;
}
// Looks for trees without growth that have few other moves.
template <class More>
static void walk(Tree t, Count& total, More more) {
  for (int i = 0; enlarge(t, false) != -1; i++)
    if (!more() || i == 300 || !climb(t) || ends(branch(t))) return;
  double old = moves(t);
  for (int i = 0; i < 3000 && more(); i++) {
    Tree s = t;
    if (!step(s)) continue;
    for (int j = pick(4); j > 0; j--) step(s);
    double now = moves(s), heat = max(.3, 3. * (1 - i / 2000.));
    if (now > old && exp((old - now) / heat) < pick(1000000) / 1e6) continue;
    if (enlarge(s, false) != -1) continue;
    t = s, old = now;
    if (now <= 6) total.test(t);
  }
}

int main(int argc, char** argv) {
  string mode = argc > 1 ? argv[1] : "";
  Count total;
  int plant = 0;
  bool walks = mode == "walk" || mode == "walkall";
  if ((mode == "planted" || walks) && argc > 7)
    plant = atoi(argv[2]), argv++, argc--;
  outerMode = mode == "outer";
  bool family = (mode == "family" || mode == "middle") && argc > 2;
  if (((mode == "all" || outerMode) && argc > 4) || family) {
    if (family) {
      L = 1, R = 2, M = atoi(argv[2]);
      pinned = {{2, 1}, {M - 3, 3}, {M - 2, 4}, {M - 1, 3}, {M, 2}};
      if (mode == "family")
        for (int y = 2; y < M; y++)
          if (y != 3 && y != 4) inner |= Set(1) << y;
    } else {
      L = atoi(argv[2]), R = atoi(argv[3]), M = atoi(argv[4]);
    }
    if (argc > (family ? 3 : 5)) show = atoi(argv[family ? 3 : 5]);
    vector<Count> count(8);
    vector<thread> threads;
    for (int i = 0; i < 8; i++)
      threads.emplace_back([&, i] {
        Tree t;
        int up[SIZE];
        long k = 0;
        memset(&t, 0, sizeof t);
        iota(up, up + M + 1, 0);
        list(M, t, up, i, k, count[i]);
      });
    for (auto& t : threads) t.join();
    for (auto& c : count) total.add(c);
    printf("L=%d R=%d M=%d:", L, R, M);
    if (outerMode) {
      for (int i = 1; i < 8; i++)
        for (auto& [d, n] : slidesOut[i]) slidesOut[0][d] += n;
      for (auto& [d, n] : slidesOut[0]) printf(" %d:%ld", d, n);
      puts("");
      return 0;
    }
  } else if (mode == "tree" && argc > 4 && argc == 5 + atoi(argv[4])) {
    L = atoi(argv[2]), R = atoi(argv[3]), M = atoi(argv[4]);
    Tree t;
    memset(&t, 0, sizeof t);
    for (int c = 1; c <= M; c++) t.x[c] = atoi(argv[4 + c]);
    if (!valid(t) || ends(branch(t))) fail("not a tree for this test", t);
    total.test(t);
    printf("L=%d R=%d M=%d:", L, R, M);
  } else if ((mode == "climb" || mode == "needed" || plant) && argc > 6) {
    rng.seed(atoi(argv[2]));
    int lo = atoi(argv[3]), hi = atoi(argv[4]), sum = atoi(argv[5]);
    double seconds = atof(argv[6]);
    if (argc > 7) show = atoi(argv[7]);
    set<array<int, 3>> cases;
    auto start = chrono::steady_clock::now();
    auto more = [&] {
      return chrono::duration<double>(chrono::steady_clock::now() - start)
                 .count() < seconds;
    };
    while (more()) {
      M = lo + pick(hi - lo + 1);
      int least = mode == "climb" || mode == "walkall" ? 3 : max(3, 26 - M);
      int k = mode == "climb" ? 3 + pick(sum - 2) : least + pick(sum + 1);
      L = 1 + pick(k - 1), R = k - L;
      if (mode != "climb" && (L > M - 2 || R > M - 2)) continue;
      Tree t;
      if (L > M || R > M) continue;
      if (plant ? !plantedTree(t, plant) : !randomTree(t)) continue;
      if (walks && ends(branch(t))) continue;
      cases.insert({L, R, M});
      if (walks) {
        walk(t, total, more);
        continue;
      }
      while (more() && !ends(branch(t)) && (total.test(t) || plant) &&
             climb(t)) {
      }
    }
    printf("%s %d<=M<=%d %d: %zu cases (L,R,M);", mode.c_str(), lo, hi, sum,
           cases.size());
  } else {
    puts("see the comment at the top of this file for the modes");
    return 1;
  }
  long n = 0;
  for (auto& [d, k] : total.grow) n += k;
  printf(" %ld trees; slides before growth", n);
  for (auto& [d, k] : total.grow)
    if (d != -1) printf(" %d:%ld", d, k);
  printf("; %ld without, K =", total.grow[-1]);
  for (auto& [d, k] : total.shapes) printf(" %d:%ld", d, k);
  printf("; slides before exchange or detour");
  for (auto& [d, k] : total.swap)
    if (d != -1) printf(" %d:%ld", d, k);
  printf("; %ld without, slides", total.swap[-1]);
  for (auto& [d, k] : total.away) printf(" %d:%ld", d, k);
  if (!total.near.empty()) printf("; from the class");
  for (auto& [d, k] : total.near) printf(" %d:%ld", d, k);
  if (!total.left.empty()) printf("; at");
  for (auto& [d, k] : total.left) printf(" %s:%ld", d.c_str(), k);
  printf("; main shape %ld, escapes 2:%ld 3:%ld", total.ways[1], total.ways[2],
         total.ways[3]);
  printf("; without growth, u between %ld, other %ld", total.hard[1],
         total.hard[0]);
  if (!total.chains.empty()) printf("; chains");
  for (auto& [d, k] : total.chains) printf(" %d:%ld", d, k);
  puts("");
}
