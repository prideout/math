// The top spoke claim for the graceful sliding conjecture.
// See workbook/graceful-sliding/unit-edge.md, "The next spoke at 0".
//
// Fix N = M + s and the spokes {0,j} for all j > M. Slides of lengths at most
// M and swaps of two leaves should always lead to the spoke {0,M}.
//
//   check_top_spoke claim M s [unit]    all trees: distance to {0,M}
//   check_top_spoke lemmas M s          run the proofs of the two lemmas
//   check_top_spoke random SEED LO HI SECONDS
//                                       the lemmas on random trees, M in LO..HI
//   check_top_spoke descend SEED LO HI SECONDS
//                                       lower (|S|,|U|) from random trees until
//                                       a lemma applies
//   check_top_spoke branches M s        the branches S that stay stuck while
//                                       M is the unit leaf
//
// With "unit", only swaps involving the unit edge are used. A label above M is
// written as 0, since the fixed spokes join them.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;
using Mask = uint64_t;
using Tree = vector<signed char>;  // t[d] = lower end of the edge of length d

static int M, s, N;

static int root(int x) { return x > M ? 0 : x; }

struct Shape {
  int parent[64], length[64], degree[64];
  Mask below[64];  // the branch at each label, with the tree rooted at 0
  bool tree;
};

static Shape shape(const Tree& t) {
  Shape r;
  static vector<pair<int, int>> adj[64];
  for (int y = 0; y <= M; y++) adj[y].clear();
  for (int d = 1; d <= M; d++) {
    int a = root(t[d]), b = root(t[d] + d);
    adj[a].push_back({b, d});
    adj[b].push_back({a, d});
  }
  int order[64], n = 0;
  Mask seen = 1;
  order[n++] = 0;
  r.parent[0] = -1;
  r.length[0] = 0;
  for (int i = 0; i < n; i++)
    for (auto [y, d] : adj[order[i]])
      if (!(seen >> y & 1)) {
        seen |= Mask(1) << y;
        r.parent[y] = order[i];
        r.length[y] = d;
        order[n++] = y;
      }
  r.tree = n == M + 1;
  for (int y = 0; y <= M; y++) {
    r.below[y] = Mask(1) << y;
    r.degree[y] = adj[y].size();
  }
  for (int i = n - 1; i > 0; i--)
    r.below[r.parent[order[i]]] |= r.below[order[i]];
  return r;
}

static bool in(Mask a, int y) { return a >> y & 1; }
static bool inRange(int d, int x) { return x >= 0 && x + d <= N; }
static bool done(const Tree& t) { return t[M] == 0; }

// The branch S below the edge of length M. Empty if that edge is {0,M}.
static Mask branchS(const Tree& t, const Shape& r) {
  return done(t) ? 0 : r.below[int(t[M])];
}

template <class F>
void forMoves(Tree t, bool unitOnly, F f) {
  Shape r = shape(t);
  int child[64];
  for (int y = 1; y <= M; y++) child[r.length[y]] = y;
  for (int d = 1; d <= M; d++) {
    Mask b = r.below[child[d]];
    int old = t[d];
    for (int x = 0; x + d <= N && x <= M; x++)
      if (x != old && in(b, root(x)) != in(b, root(x + d))) {
        t[d] = x;
        f(t);
      }
    t[d] = old;
  }
  vector<int> leaves;
  for (int y = 1; y <= M; y++)
    if (r.degree[y] == 1) leaves.push_back(y);
  for (size_t i = 0; i < leaves.size(); i++)
    for (size_t j = i + 1; j < leaves.size(); j++) {
      int x = leaves[i], y = leaves[j], d = r.length[x], e = r.length[y];
      if (unitOnly && d != 1 && e != 1) continue;
      int oldD = t[d], oldE = t[e];
      for (int a : {x - e, x})
        for (int b : {y - d, y}) {
          if (!inRange(e, a) || !inRange(d, b)) continue;
          if ((a == x ? x + e : a) == y || (b == y ? y + d : b) == x) continue;
          t[e] = a;
          t[d] = b;
          f(t);
        }
      t[e] = oldE;
      t[d] = oldD;
    }
}

// ---- all trees -----------------------------------------------------------

static uint64_t pack(const Tree& t) {
  uint64_t k = 0;
  for (int d = M; d >= 1; d--) k = k << 4 | uint64_t(t[d]);
  return k;
}

static Tree unpack(uint64_t k) {
  Tree t(M + 1);
  for (int d = 1; d <= M; d++, k >>= 4) t[d] = k & 15;
  return t;
}

static void enumerate(int d, Tree& t, const vector<Mask>& comp,
                      vector<uint64_t>& out) {
  if (!d) {
    out.push_back(pack(t));
    return;
  }
  for (int x = 0; x + d <= N && x <= M; x++) {
    int a = root(x), b = root(x + d);
    if (in(comp[a], b)) continue;
    // {0,d} and {d,N} differ as positions, even though both ends agree.
    Mask m = comp[a] | comp[b];
    vector<Mask> next = comp;
    for (int y = 0; y <= M; y++)
      if (in(m, y)) next[y] = m;
    t[d] = x;
    enumerate(d - 1, t, next, out);
  }
}

static vector<uint64_t> allTrees() {
  if (M > 15) {
    puts("M is too large for all trees");
    exit(2);
  }
  vector<Mask> comp(M + 1);
  for (int y = 0; y <= M; y++) comp[y] = Mask(1) << y;
  Tree t(M + 1);
  vector<uint64_t> out;
  enumerate(M, t, comp, out);
  sort(out.begin(), out.end());
  return out;
}

static bool claim(bool unitOnly) {
  vector<uint64_t> trees = allTrees();
  vector<int> dist(trees.size(), -1);
  vector<size_t> queue;
  for (size_t i = 0; i < trees.size(); i++)
    if (done(unpack(trees[i]))) {
      dist[i] = 0;
      queue.push_back(i);
    }
  for (size_t z = 0; z < queue.size(); z++)
    forMoves(unpack(trees[queue[z]]), unitOnly, [&](const Tree& t) {
      auto it = lower_bound(trees.begin(), trees.end(), pack(t));
      if (it == trees.end() || *it != pack(t)) {
        puts("BUG: a move left the set of trees");
        exit(2);
      }
      size_t j = it - trees.begin();
      if (dist[j] < 0) {
        dist[j] = dist[queue[z]] + 1;
        queue.push_back(j);
      }
    });
  map<int, long> count;
  for (int d : dist) count[d]++;
  printf("M=%d s=%d%s: %zu trees, by distance to {0,M}:", M, s,
         unitOnly ? " (unit swaps)" : "", trees.size());
  for (auto [d, n] : count) printf(" %d:%ld", d, n);
  printf(count.count(-1) ? "  STUCK\n" : "\n");
  return !count.count(-1);
}

// ---- the proofs of the two lemmas ------------------------------------------

[[noreturn]] static void fail(const char* why, const Tree& t) {
  printf("FAILED (%s) M=%d s=%d:", why, M, s);
  for (int d = 1; d <= M; d++) printf(" {%d,%d}", t[d], t[d] + d);
  puts("");
  exit(1);
}

static int moves;  // moves used since the last reset

static void slide(Tree& t, int d, int x) {
  if (t[d] == x) return;
  if (!inRange(d, x)) fail("slide out of range", t);
  t[d] = x;
  moves++;
  if (!shape(t).tree) fail("slide", t);
}

static void swapLeaves(Tree& t, int x, int y, int toX, int toY) {
  // Leaf x gets the length of y's edge, now ending at toX, and vice versa.
  Shape r = shape(t);
  int d = r.length[x], e = r.length[y];
  if (r.degree[x] != 1 || r.degree[y] != 1 || abs(toX - x) != e ||
      abs(toY - y) != d || toX == y || toY == x)
    fail("not a leaf swap", t);
  if (!inRange(e, min(x, toX)) || !inRange(d, min(y, toY)))
    fail("swap out of range", t);
  t[e] = min(x, toX);
  t[d] = min(y, toY);
  moves++;
  if (!shape(t).tree) fail("swap", t);
}

// S = {x} and M is a leaf.
static void lemmaTwoLeaves(Tree& t) {
  Shape r = shape(t);
  int x = t[M], k = r.length[M];
  if (branchS(t, r) != Mask(1) << x || r.degree[M] != 1)
    fail("two leaves: hypothesis", t);
  if (x + k != M) {
    swapLeaves(t, M, x, 0, x + k);
  } else {
    slide(t, k, x);
    slide(t, M, 0);
  }
  if (!done(t)) fail("two leaves", t);
}

static void finish(Tree& t) {
  Shape r = shape(t);
  if (in(branchS(t, r), M))
    slide(t, M, 0);
  else
    lemmaTwoLeaves(t);
}

// M is a leaf on the unit edge and S = {x,u}.
static void lemmaUnitLeaf(Tree& t) {
  Shape r = shape(t);
  Mask S = branchS(t, r);
  if (r.degree[M] != 1 || r.length[M] != 1 || __builtin_popcountll(S) != 2)
    fail("unit leaf: hypothesis", t);
  int x = __builtin_ctzll(S), u = 63 - __builtin_clzll(S), j = u - x;
  slide(t, M, x);
  if (M - j != u) {
    swapLeaves(t, M, u, M - j, u - 1);
    finish(t);
    return;
  }
  // The first edge from u+1 towards M+1, which is the parent edge of u+1.
  r = shape(t);
  int g = r.length[u + 1];
  Mask Y = r.below[u + 1];
  if (!in(Y, M - g)) {
    slide(t, j, u);      // {u,M}
    slide(t, 1, u);      // {u,u+1}
    slide(t, g, M - g);  // {M-g,M}
    slide(t, j, u + 1);  // {u+1,M+1}
  } else {
    slide(t, 1, M);      // {M,M+1}
    slide(t, g, M - g);  // {M-g,M}
    slide(t, 1, u);      // {u,u+1}
    if (!in(branchS(t, shape(t)), M)) fail("M should be in S", t);
  }
  finish(t);
}

static long used[2][16];

static void runLemmas(const Tree& start) {
  Shape r = shape(start);
  if (done(start) || r.degree[M] != 1) return;
  int size = __builtin_popcountll(branchS(start, r));
  Tree t = start;
  moves = 0;
  if (size == 1) {
    lemmaTwoLeaves(t);
    used[0][moves]++;
  } else if (size == 2 && r.length[M] == 1 && !in(branchS(start, r), M)) {
    lemmaUnitLeaf(t);
    used[1][moves]++;
  }
}

static void printLemmas(const string& what) {
  for (int k = 0; k < 2; k++) {
    printf("%s, %s:", what.c_str(),
           k ? "M the unit leaf, |S| = 2" : "M a leaf, |S| = 1");
    long total = 0;
    for (int i = 0; i < 16; i++) total += used[k][i];
    printf(" %ld trees, moves", total);
    for (int i = 0; i < 16; i++)
      if (used[k][i]) printf(" %d:%ld", i, used[k][i]);
    puts("");
  }
}

// Random trees meeting the hypotheses, built around a prescribed S.
static void randomLemmas(int seed, int lo, int hi, double seconds) {
  mt19937 rng(seed);
  auto start = chrono::steady_clock::now();
  while (chrono::duration<double>(chrono::steady_clock::now() - start).count() <
         seconds) {
    M = lo + rng() % (hi - lo + 1);
    s = 1 + rng() % (rng() % 2 ? 3 : M);
    N = M + s;
    int kind = rng() % 3, x = 1 + rng() % min(s, M - 1), u = 0, k = 1;
    if (kind == 0) {  // S = {x}, M a leaf on k
      k = 1 + rng() % (M - 1);
    } else {  // S = {x,u}
      if (kind == 1 && (M - x) % 2 == 0 && M - x >= 4)
        u = (M + x) / 2;
      else
        u = 1 + rng() % (M - 1);
      if (abs(u - x) < 2) continue;
    }
    Tree t(M + 1);
    vector<int> free;
    t[M] = x;
    if (u) t[abs(u - x)] = min(u, x);
    vector<int> at;
    for (int e : {M - k, M + k})
      if (e <= N && e != x && e != u) at.push_back(min(M, e));
    if (at.empty()) continue;
    t[k] = at[rng() % at.size()];
    for (int d = M - 1; d >= 1; d--)
      if (d != k && !(u && d == abs(u - x))) free.push_back(d);
    vector<Mask> comp(M + 1);
    for (int y = 0; y <= M; y++) comp[y] = Mask(1) << y;
    auto isolated = [&](int y) { return y == M || y == x || (u && y == u); };
    bool ok = true;
    for (int d : free) {
      vector<int> xs;
      for (int a = 0; a + d <= N && a <= M; a++) {
        int p = root(a), q = root(a + d);
        if (!isolated(p) && !isolated(q) && !in(comp[p], q)) xs.push_back(a);
      }
      if (xs.empty()) {
        ok = false;
        break;
      }
      t[d] = xs[rng() % xs.size()];
      Mask m = comp[root(t[d])] | comp[root(t[d] + d)];
      for (int y = 0; y <= M; y++)
        if (in(m, y)) comp[y] = m;
    }
    if (ok && shape(t).tree) runLemmas(t);
  }
  printLemmas("random M " + to_string(lo) + "-" + to_string(hi));
}

// ---- descending from random trees -------------------------------------------

// 0 if {0,M} is present or can be reached by the lemmas. Otherwise |S| and then
// |U|, where U is the branch at M.
static int rankOf(const Tree& t) {
  Shape r = shape(t);
  Mask S = branchS(t, r), U = r.below[M];
  if (done(t) || in(S, M)) return 0;
  int a = __builtin_popcountll(S), b = __builtin_popcountll(U);
  if (b == 1 && (a == 1 || (a == 2 && r.length[M] == 1))) return 0;
  return a * 64 + b;
}

static bool lower(Tree& t, int rank, int depth) {
  bool found = false;
  Tree best;
  forMoves(t, false, [&](const Tree& n) {
    if (!found && rankOf(n) < rank) {
      found = true;
      best = n;
    }
  });
  if (!found && depth > 1)
    forMoves(t, false, [&](const Tree& n) {
      if (found) return;
      Tree m = n;
      if (lower(m, rank, depth - 1)) {
        found = true;
        best = m;
      }
    });
  if (found) t = best;
  return found;
}

static void descend(int seed, int lo, int hi, double seconds) {
  mt19937 rng(seed);
  auto start = chrono::steady_clock::now();
  map<int, long> steps;
  long trees = 0, stuck = 0;
  while (chrono::duration<double>(chrono::steady_clock::now() - start).count() <
         seconds) {
    M = lo + rng() % (hi - lo + 1);
    s = 1 + rng() % (rng() % 2 ? 3 : M);
    N = M + s;
    Tree t(M + 1);
    vector<Mask> comp(M + 1);
    for (int y = 0; y <= M; y++) comp[y] = Mask(1) << y;
    bool ok = true;
    for (int d = M; d >= 1 && ok; d--) {
      vector<int> xs;
      for (int a = d == M; a + d <= N && a <= M; a++)
        if (!in(comp[root(a)], root(a + d))) xs.push_back(a);
      ok = !xs.empty();
      if (!ok) break;
      t[d] = xs[rng() % xs.size()];
      Mask m = comp[root(t[d])] | comp[root(t[d] + d)];
      for (int y = 0; y <= M; y++)
        if (in(m, y)) comp[y] = m;
    }
    if (!ok) continue;
    trees++;
    for (int rank; (rank = rankOf(t));) {
      int depth = 1;
      while (depth <= 3 && !lower(t, rank, depth)) depth++;
      if (depth > 3) {
        stuck++;
        break;
      }
      steps[depth]++;
    }
  }
  printf("descend M %d-%d: %ld trees, moves needed to lower (|S|,|U|):", lo, hi,
         trees);
  for (auto [d, n] : steps) printf(" %d:%ld", d, n);
  printf(", stuck %ld\n", stuck);
}

// ---- branches S with M the unit leaf ----------------------------------------

struct Branches {
  vector<array<int, 3>> edges;  // two ends and the length
  map<string, long> count;
  vector<string> shown;
  long total = 0;
  vector<char> forbidden = vector<char>(64 * 64, 0);

  // Can we shrink S, or join M to S, whatever the rest of the tree is?
  bool stuck(Mask S) {
    if (in(S, M - 1)) return false;  // slide the unit edge to {M-1,M}
    auto inS = [&](int c) { return c >= 1 && c < M && in(S, c); };
    auto usable = [&](int c) { return c >= 0 && c <= N && c != M; };
    Mask anchors = 0;
    for (int y = 1; y <= min(s, M - 1); y++)
      if (in(S, y)) anchors |= Mask(1) << y;
    vector<array<int, 3>> leaves;
    for (size_t i = 0; i < edges.size(); i++) {
      auto [a, b, j] = edges[i];
      Mask A = Mask(1) << a;
      for (bool grown = true; grown;) {
        grown = false;
        for (size_t k = 0; k < edges.size(); k++)
          if (k != i && in(A, edges[k][0]) != in(A, edges[k][1])) {
            A |= Mask(1) << edges[k][0] | Mask(1) << edges[k][1];
            grown = true;
          }
      }
      for (Mask Q : {A, S & ~A}) {
        if (!(S & ~Q & anchors)) continue;
        for (Mask m = Q; m; m &= m - 1) {
          int q = __builtin_ctzll(m);
          for (int c : {q - j, q + j})
            if (usable(c) && !inS(c)) return false;  // slide Q out of S
        }
        if (!(Q & (Q - 1))) {
          int u = __builtin_ctzll(Q);
          if (M - j != u && inS(M - j)) return false;  // swap u and M
          leaves.push_back({u, j, a == u ? b : a});
        }
      }
    }
    for (auto [u, i, p] : leaves)
      for (auto [v, j, q] : leaves) {  // swap u and v, one leaving S
        if (i >= j || v == p || u == q) continue;
        if (!(S & ~(Mask(1) << u) & ~(Mask(1) << v) & anchors)) continue;
        for (int c : {u - j, u + j})
          for (int d : {v - i, v + i})
            if (usable(c) && usable(d) && c != v && d != u &&
                (!inS(c) || !inS(d)))
              return false;
      }
    return true;
  }

  void visit(Mask S) {
    total++;
    if (!stuck(S)) return;
    int n = __builtin_popcountll(S);
    count["|S|=" + to_string(n)]++;
    if (n > 2 && shown.size() < 12) {
      string line;
      for (auto [a, b, j] : edges)
        line += " {" + to_string(min(a, b)) + "," + to_string(max(a, b)) + "}";
      shown.push_back(line);
    }
  }

  // Each connected set of edges is grown once, forbidding skipped edges.
  void grow(Mask S, Mask lengths) {
    if (S & (S - 1)) visit(S);
    vector<int> skipped;
    for (int v = 1; v < M; v++)
      for (int w = 1; w < M; w++) {
        int d = abs(v - w);
        if (!in(S, v) || in(S, w) || d < 2 || in(lengths, d)) continue;
        int id = d * 64 + min(v, w);
        if (forbidden[id]) continue;
        edges.push_back({v, w, d});
        grow(S | Mask(1) << w, lengths | Mask(1) << d);
        edges.pop_back();
        forbidden[id] = 1;
        skipped.push_back(id);
      }
    for (int id : skipped) forbidden[id] = 0;
  }

  void run() {
    for (int x = 1; x <= min(s, M - 1); x++) {
      grow(Mask(1) << x, 0);
      for (int d = 2; d < M; d++)
        for (int y : {x, x - d})
          if (y >= 1) forbidden[d * 64 + y] = 1;
    }
    printf("M=%d s=%d: %ld trees on S with |S| > 1, stuck", M, s, total);
    for (auto& [k, n] : count) printf(" %s:%ld", k.c_str(), n);
    puts("");
    for (auto& line : shown) printf("  %s\n", line.c_str());
  }
};

int main(int argc, char** argv) {
  string mode = argc > 1 ? argv[1] : "";
  if (mode == "random" && argc == 6) {
    if (atoi(argv[3]) < 3 || atoi(argv[4]) > 60) return 2;
    randomLemmas(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atof(argv[5]));
    return 0;
  }
  if (mode == "descend" && argc == 6) {
    if (atoi(argv[3]) < 3 || atoi(argv[4]) > 60) return 2;
    descend(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atof(argv[5]));
    return 0;
  }
  if (argc < 4) {
    puts("usage: see the comment at the top of the source");
    return 2;
  }
  M = atoi(argv[2]);
  s = atoi(argv[3]);
  N = M + s;
  if (mode == "claim")
    return claim(argc > 4 && string(argv[4]) == "unit") ? 0 : 1;
  if (mode == "lemmas") {
    for (uint64_t k : allTrees()) runLemmas(unpack(k));
    printLemmas("M=" + to_string(M) + " s=" + to_string(s));
    return 0;
  }
  if (mode == "branches") {
    Branches b;
    b.run();
    return 0;
  }
  return 2;
}
