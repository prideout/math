// Tests systems where some labels of [1,m] belong to the root.
//
// See workbook/graceful-sliding/staircases.md, "Systems with root labels".
//
//     c++ -std=c++20 -O3 -pthread check_root_systems.cpp -o /tmp/roots
//     /tmp/roots claim SEED M MOST LO HI SECONDS
//     /tmp/roots chain SEED M MOST LO HI SECONDS
//     /tmp/roots single M MOST SUM
//     /tmp/roots star SEED M MOST LO HI SECONDS
//     /tmp/roots moving SEED M MOST LO HI SECONDS
//     /tmp/roots fibre M LO HI
//
// A system divides [1,M] into U, X and Y, where M is in U. The root has the
// labels [1-L,0], X and [M+1,M+R]. C has |U| lengths in [1,M-1], and no c in C
// has M-c in X. The trees have the vertices {root} and U, and one edge of each
// length in C. F_c is the part without the root after removing length c. A tree
// grows if for some c a pair of length c joins F_c to Y.
//
// claim   Takes random systems with |U| <= MOST and LO <= L+R <= HI, builds all
//         of their trees, and looks for the shortest way to a tree that grows.
//         Trees that cannot grow are counted separately if M is a child of the
//         root.
// chain   The same systems, but sorts the trees that do not grow. First come the
//         two reductions of the lemma on minimal counterexamples, then the
//         cases of the lemma on shorter chains. For these the program makes the
//         slides and compares the chains. The rest is called blocked. From
//         these trees it looks for the shortest way to a tree that grows, has a
//         reduction or has a shorter chain.
// single  Takes all systems with L+R = SUM, |U| <= MOST, 1 in Y, no root labels
//         and just one length d in C with M-d in Y. Looks for the shortest way
//         to a tree that grows or has a hook.
// star    The same systems as for claim. A star edge is {M-c,M} with M-c in U. A
//         length c > R is bad if M-c is in U and its edge is not a star edge.
//         The program counts the trees that do not lead to growth, by their
//         number of bad lengths. For the trees with a bad length where M is a
//         child of the root, it keeps the star edges longer than the longest bad
//         length l fixed. It counts the slides to a tree that grows, or that has
//         a star edge of length l too and an edge of length at most R just above
//         the star. Such an edge can hang M on the root again.
// moving  Takes random systems with empty Y and any lengths below M. Looks for a
//         label x in F_c such that x-c is in U, R >= 2c, and no slides bring x-c
//         into F_c. Then it does the same for x+c and L >= 2c. If x cannot take
//         some length in C, this is counted separately and is no exception. That
//         happens only for L+R < M-2.
//         If R < 2c, it takes the trees where e_c hangs x on x-c, and the next
//         edge toward the root has length k with c < k <= L. Again it looks for
//         slides that bring x-c into F_c. For x+c it does the same with R for L.
// fibre   Lists all trees of the staircase fibres with LO <= L+R <= HI and L <= R,
//         and counts the components.
//
// Except for fibre, systems with more than 300000 trees are skipped and counted.
// M <= 24.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>

using namespace std;
using Set = uint32_t;
using Code = uint64_t;

const int kThreads = 6;
size_t mostTrees = 300000;

struct System {
  int L, R, M, K;
  Set U, X, Y;
  vector<int> C;
  vector<vector<int>> low;  // low[i]: the lower labels of the pairs of length C[i]
  vector<Code> trees;       // 5 bits per length, an index into low[i]
  vector<Set> below;        // below[j*K+i]: F_c for tree j and c = C[i]

  // The vertex of a label: 0 for the root, -1 for a label in Y or outside.
  int vertex(int z) const {
    if (z < 1 - L || z > M + R) return -1;
    if (z < 1 || z > M || (X >> z & 1)) return 0;
    return U >> z & 1 ? z : -1;
  }
  bool inY(int z) const { return 1 <= z && z <= M && (Y >> z & 1); }
  int lower(int j, int i) const { return low[i][trees[j] >> (5 * i) & 31]; }
  Set F(int j, int i) const { return below[size_t(j) * K + i]; }

  // Lists all trees. Returns false if there are none, or too many.
  bool build(bool &many) {
    K = C.size();
    Y = ((Set(2) << M) - 2) & ~U & ~X;
    low.assign(K, {});
    for (int i = 0; i < K; i++)
      for (int z = 1 - L; z + C[i] <= M + R; z++) {
        int a = vertex(z), b = vertex(z + C[i]);
        if (a < 0 || b < 0 || a == b) continue;
        bool known = false;
        for (int y : low[i])
          known |= vertex(y) == a && vertex(y + C[i]) == b;
        if (!known) low[i].push_back(z);
      }
    trees.clear();
    vector<int> up(M + 1);
    for (int v = 0; v <= M; v++) up[v] = v;
    Code code = 0;
    many = false;
    function<void(int)> add = [&](int i) {
      if (many) return;
      if (i == K) {
        many = trees.size() == mostTrees;
        if (!many) trees.push_back(code);
        return;
      }
      for (size_t p = 0; p < low[i].size(); p++) {
        int a = vertex(low[i][p]), b = vertex(low[i][p] + C[i]);
        while (up[a] != a) a = up[a];
        while (up[b] != b) b = up[b];
        if (a == b) continue;
        up[a] = b;
        code |= Code(p) << (5 * i);
        add(i + 1);
        code &= ~(Code(31) << (5 * i));
        up[a] = a;
      }
    };
    add(0);
    if (many || trees.empty()) return false;
    sort(trees.begin(), trees.end());
    below.assign(trees.size() * K, 0);
    for (size_t j = 0; j < trees.size(); j++)
      for (int i = 0; i < K; i++) {
        Set above = 1;
        for (bool more = true; more;) {
          more = false;
          for (int e = 0; e < K; e++) {
            int a = vertex(lower(j, e)), b = vertex(lower(j, e) + C[e]);
            if (e == i || (above >> a & 1) == (above >> b & 1)) continue;
            above |= Set(1) << a | Set(1) << b;
            more = true;
          }
        }
        below[j * K + i] = U & ~above;
      }
    return true;
  }

  template <class Function>
  void slides(int j, Function f) const {
    for (int i = 0; i < K; i++)
      for (size_t p = 0; p < low[i].size(); p++) {
        int a = vertex(low[i][p]), b = vertex(low[i][p] + C[i]);
        if ((F(j, i) >> a & 1) == (F(j, i) >> b & 1)) continue;
        Code other = (trees[j] & ~(Code(31) << (5 * i))) | Code(p) << (5 * i);
        if (other == trees[j]) continue;
        f(lower_bound(trees.begin(), trees.end(), other) - trees.begin());
      }
  }

  bool grows(int j) const {
    for (int i = 0; i < K; i++)
      if (((F(j, i) << C[i]) | (F(j, i) >> C[i])) & Y) return true;
    return false;
  }

  // A root edge of a length c with M-c in Y would follow from one slide.
  bool hook(int j) const {
    for (int i = 0; i < K; i++)
      for (int z = 1; z <= M; z++)
        if (inY(M - C[i]) && (F(j, i) >> z & 1) &&
            (vertex(z - C[i]) == 0 || vertex(z + C[i]) == 0))
          return true;
    return false;
  }

  // The number of slides to the nearest marked tree, or -1.
  vector<int> distance(const vector<char> &mark) const {
    vector<int> d(trees.size(), -1), queue;
    for (size_t j = 0; j < trees.size(); j++)
      if (mark[j]) d[j] = 0, queue.push_back(j);
    for (size_t q = 0; q < queue.size(); q++)
      slides(queue[q], [&](int j) {
        if (d[j] < 0) d[j] = d[queue[q]] + 1, queue.push_back(j);
      });
    return d;
  }
};

// The tree j as a rooted tree, with the chain of M.
struct Rooted {
  const System &s;
  vector<int> parent, edge;  // edge[v]: the index of the parent edge of v
  vector<int> chain;         // the lengths c_1, c_2, ...; only the last has M-c in Y
  Rooted(const System &s, int j) : s(s), parent(s.M + 1), edge(s.M + 1, -1) {
    for (int i = 0; i < s.K; i++) {
      int a = s.vertex(s.lower(j, i)), b = s.vertex(s.lower(j, i) + s.C[i]);
      if (a == 0 || !(s.F(j, i) >> a & 1)) swap(a, b);
      parent[a] = b, edge[a] = i;
    }
    for (int v = s.M;;) {
      int c = s.C[edge[v]];
      chain.push_back(c);
      v = s.M - c;
      if (s.inY(v)) return;
    }
  }
  vector<int> path(int v, int end) const {
    vector<int> w;
    for (; v != end; v = parent[v]) w.push_back(v);
    return w;
  }
  // The largest r such that M-c_r is in w, or 0.
  int last(const vector<int> &w) const {
    int r = 0;
    for (size_t i = 0; i + 1 < chain.size(); i++)
      if (find(w.begin(), w.end(), s.M - chain[i]) != w.end()) r = i + 1;
    return r;
  }
};

// Slides e_c, c = C[i], to a pair that joins a label in from to a vertex in to
// (bit 0 is the root). Returns the new tree, or -1.
int slide(const System &s, int j, int i, Set from, Set to) {
  from &= s.F(j, i), to &= ~s.F(j, i);
  for (size_t p = 0; p < s.low[i].size(); p++) {
    int a = s.vertex(s.low[i][p]), b = s.vertex(s.low[i][p] + s.C[i]);
    if (!((from >> a & 1) && (to >> b & 1)) && !((from >> b & 1) && (to >> a & 1)))
      continue;
    Code other = (s.trees[j] & ~(Code(31) << (5 * i))) | Code(p) << (5 * i);
    return lower_bound(s.trees.begin(), s.trees.end(), other) - s.trees.begin();
  }
  return -1;
}

// The case of a tree that does not grow.
string chainCase(const System &s, int j) {
  Rooted t(s, j);
  for (int i = 0; i < s.K; i++) {
    int a = s.vertex(s.lower(j, i)), b = s.vertex(s.lower(j, i) + s.C[i]);
    if (a && b) continue;
    if (s.inY(s.M - s.C[i])) return "reduction 1";
    int v = a + b;
    bool found = v == s.M;
    for (int e = 0; e < s.K; e++) found |= e != i && s.C[e] == s.M - v;
    if (!found) return "reduction 2";
  }
  const Set all = s.U | 1, top = Set(1) << s.M;
  int f = t.edge[s.M], x = s.M - s.C[f];
  // Slides e = c_{r+1} in the tree i, where M should be in F_e.
  auto shorter = [&](int i, int r) -> bool {
    int c = t.chain[r], e = find(s.C.begin(), s.C.end(), c) - s.C.begin();
    if (i < 0 || r == 0 || !(s.F(i, e) >> s.M & 1)) puts("WRONG tree"), exit(1);
    if (s.inY(s.M - c)) {
      if (!s.grows(i)) puts("WRONG growth"), exit(1);
      return true;
    }
    int n = slide(s, i, e, top, c <= s.R ? 1 : Set(1) << (s.M - c));
    if (n < 0 && c <= s.R) puts("WRONG slide"), exit(1);
    if (n < 0) return false;
    Rooted u(s, n);
    if (!equal(u.chain.begin(), u.chain.end(), t.chain.begin() + r, t.chain.end()))
      puts("WRONG chain"), exit(1);
    return true;
  };
  if (t.parent[s.M])
    return shorter(j, t.last(t.path(s.M, 0))) ? "case (a)" : "blocked below a label";
  Set A = s.F(j, f);
  if (!(A >> x & 1))
    return shorter(slide(s, j, f, top, Set(1) << x), t.last(t.path(x, 0)))
               ? "case (b)"
               : "blocked at the root";
  for (int z = 1; z < s.M; z++) {
    if (!(A >> z & 1)) continue;
    int i = slide(s, j, f, Set(1) << z, 1), r = t.last(t.path(z, s.M));
    if (i >= 0 && r > 0 && shorter(i, r)) return "case (c)";
  }
  int r = t.last(t.path(x, s.M));
  int e = t.edge[s.M - t.chain[r - 1]];
  int i = slide(s, j, e, all, all & ~A);
  if (i >= 0 && shorter(slide(s, i, f, top, Set(1) << x), r)) return "case (d)";
  return "blocked at the root";
}

bool starEdge(const System &s, int j, int i) {
  int y = s.M - s.C[i];
  return (s.U >> y & 1) && s.lower(j, i) == y;
}

// The bad lengths of a tree, as a set of indices.
Set badLengths(const System &s, int j) {
  Set bad = 0;
  for (int i = 0; i < s.K; i++)
    if (s.C[i] > s.R && (s.U >> (s.M - s.C[i]) & 1) && !starEdge(s, j, i))
      bad |= Set(1) << i;
  return bad;
}

// The index of the first edge above the star at M.
int aboveStar(const System &s, int j) {
  Rooted t(s, j);
  int v = s.M;
  while (starEdge(s, j, t.edge[v])) v = t.parent[v];
  return t.edge[v];
}

void print(const System &s, int j) {
  printf("  L=%d R=%d M=%d U={", s.L, s.R, s.M);
  for (int z = 1; z <= s.M; z++)
    if (s.U >> z & 1) printf("%d ", z);
  printf("} X={");
  for (int z = 1; z <= s.M; z++)
    if (s.X >> z & 1) printf("%d ", z);
  printf("}");
  for (int i = 0; i < s.K; i++)
    printf(" %d:%d,%d", s.C[i], s.lower(j, i), s.lower(j, i) + s.C[i]);
  puts("");
}

System randomSystem(mt19937 &rng, int M, int most, int lo, int hi) {
  for (;;) {
    System s;
    int sum = lo + rng() % (hi - lo + 1), n = 2 + rng() % (most - 1);
    s.M = M, s.L = 1 + rng() % (sum - 1), s.R = sum - s.L;
    vector<int> z(M - 1), c;
    for (int i = 1; i < M; i++) z[i - 1] = i;
    shuffle(z.begin(), z.end(), rng);
    s.U = Set(1) << M, s.X = 0;
    int px = rng() % 4, py = 1 + rng() % 4;
    for (int i = 0; i < M - 1; i++)
      if (i < n - 1) s.U |= Set(1) << z[i];
      else if (int(rng() % (px + py)) < px) s.X |= Set(1) << z[i];
    for (int i = 1; i < M; i++)
      if (!(s.X >> (M - i) & 1)) c.push_back(i);
    if (int(c.size()) < n) continue;
    shuffle(c.begin(), c.end(), rng);
    // Prefer the lengths M-u for u in U in half of the systems.
    if (rng() % 2)
      stable_partition(c.begin(), c.end(),
                       [&](int i) { return s.U >> (M - i) & 1; });
    c.resize(n);
    sort(c.begin(), c.end());
    s.C = c;
    return s;
  }
}

System randomWithoutY(mt19937 &rng, int M, int most, int lo, int hi) {
  System s;
  int sum = lo + rng() % (hi - lo + 1), n = 2 + rng() % (most - 1);
  s.M = M, s.L = 1 + rng() % (sum - 1), s.R = sum - s.L, s.U = 0;
  vector<int> z(M), c(M - 1);
  for (int i = 0; i < M; i++) z[i] = i + 1;
  for (int i = 0; i < M - 1; i++) c[i] = i + 1;
  shuffle(z.begin(), z.end(), rng);
  shuffle(c.begin(), c.end(), rng);
  for (int i = 0; i < n; i++) s.U |= Set(1) << z[i];
  s.X = ((Set(2) << M) - 2) & ~s.U;
  s.C.assign(c.begin(), c.begin() + n);
  sort(s.C.begin(), s.C.end());
  return s;
}

// The length of the first edge on the path from the label y to the root.
int parentLength(const System &s, int j, int y) {
  int best = -1, size = 99;
  for (int i = 0; i < s.K; i++) {
    Set f = s.F(j, i);
    int n = __builtin_popcount(f);
    if ((f >> y & 1) && n < size) best = s.C[i], size = n;
  }
  return best;
}

void table(const char *name, const map<int, long> &count) {
  printf("%s", name);
  for (auto [d, n] : count) printf(" %d:%ld", d, n);
  puts("");
}

int main(int argc, char **argv) {
  auto number = [&](int i) { return i < argc ? atoi(argv[i]) : 0; };
  string mode = argc > 1 ? argv[1] : "";
  mutex lock;
  vector<thread> threads;
  long systems = 0, skipped = 0, trees = 0, bad = 0, badRoot = 0;
  map<int, long> count;
  map<string, long> cases;
  auto join = [&] {
    for (thread &t : threads) t.join();
  };
  if (mode == "claim" || mode == "chain") {
    int seed = number(2), M = number(3), most = number(4);
    int lo = number(5), hi = number(6);
    auto end = chrono::steady_clock::now() + chrono::seconds(number(7));
    for (int t = 0; t < kThreads; t++)
      threads.emplace_back([&, t] {
        mt19937 rng(seed * 100 + t);
        while (chrono::steady_clock::now() < end) {
          System s = randomSystem(rng, M, most, lo, hi);
          bool many;
          if (!s.build(many)) {
            lock_guard<mutex> guard(lock);
            skipped += many;
            continue;
          }
          int n = s.trees.size();
          vector<char> grows(n), root(n);
          map<int, long> count1;
          map<string, long> cases1;
          for (int j = 0; j < n; j++) {
            grows[j] = s.grows(j);
            for (int i = 0; i < s.K; i++) {
              int a = s.vertex(s.lower(j, i)), b = s.vertex(s.lower(j, i) + s.C[i]);
              root[j] |= a + b == M && (a == 0 || b == 0);
            }
          }
          long bad1 = 0, badRoot1 = 0;
          int example = -1;
          if (mode == "claim") {
            vector<int> d = s.distance(grows);
            for (int j = 0; j < n; j++) {
              count1[d[j]]++;
              if (d[j] < 0) bad1++, badRoot1 += root[j], example = j;
            }
          } else {
            vector<int> length(n);  // 0 for trees that grow or have a reduction
            vector<string> name(n);
            for (int j = 0; j < n; j++) {
              name[j] = grows[j] ? "grows" : chainCase(s, j);
              cases1[name[j]]++;
              if (name[j][0] == 'b' || name[j][0] == 'c')
                length[j] = Rooted(s, j).chain.size() - 1;
            }
            vector<int> seen(n, -1), d(n), queue;
            for (int j = 0; j < n; j++) {
              if (name[j][0] != 'b') continue;
              queue.assign(1, j);
              seen[j] = j, d[j] = 0;
              int found = -1;
              for (size_t q = 0; q < queue.size() && found < 0; q++) {
                if (length[queue[q]] < length[j]) found = d[queue[q]];
                s.slides(queue[q], [&](int i) {
                  if (seen[i] == j) return;
                  seen[i] = j, d[i] = d[queue[q]] + 1, queue.push_back(i);
                });
              }
              count1[found]++;
              if (found < 0) bad1++, example = j;
            }
          }
          lock_guard<mutex> guard(lock);
          systems++, trees += n, bad += bad1, badRoot += badRoot1;
          for (auto [d, k] : count1) count[d] += k;
          for (auto [d, k] : cases1) cases[d] += k;
          if (example >= 0 && bad - bad1 < 3) print(s, example);
        }
      });
    join();
  } else if (mode == "single") {
    int M = number(2), most = number(3), sum = number(4);
    vector<System> jobs;
    for (int L = 1; L < sum; L++)
      for (Set U = Set(1) << M; U < Set(2) << M; U += 4) {
        int n = __builtin_popcount(U);
        if (n > most || n == M) continue;
        System s;
        s.L = L, s.R = sum - L, s.M = M, s.U = U, s.X = 0;
        for (int d = 1; d < M; d++) {
          if (U >> (M - d) & 1) continue;
          s.C.assign(1, d);
          for (int u = 2; u < M; u++)
            if (U >> u & 1) s.C.push_back(M - u);
          sort(s.C.begin(), s.C.end());
          jobs.push_back(s);
        }
      }
    atomic<size_t> next = 0;
    for (int t = 0; t < kThreads; t++)
      threads.emplace_back([&] {
        for (size_t a; (a = next++) < jobs.size();) {
          System s = jobs[a];
          bool many;
          if (!s.build(many)) {
            lock_guard<mutex> guard(lock);
            skipped += many;
            continue;
          }
          vector<char> mark(s.trees.size());
          for (size_t j = 0; j < mark.size(); j++) mark[j] = s.grows(j) || s.hook(j);
          vector<int> d = s.distance(mark);
          lock_guard<mutex> guard(lock);
          systems++, trees += mark.size();
          for (size_t j = 0; j < mark.size(); j++) {
            count[d[j]]++;
            if (d[j] < 0 && bad++ < 3) print(s, j);
          }
        }
      });
    join();
  } else if (mode == "star" || mode == "moving") {
    int seed = number(2), M = number(3), most = number(4);
    int lo = number(5), hi = number(6);
    auto end = chrono::steady_clock::now() + chrono::seconds(number(7));
    for (int t = 0; t < kThreads; t++)
      threads.emplace_back([&, t] {
        mt19937 rng(seed * 100 + t);
        while (chrono::steady_clock::now() < end) {
          System s = mode == "star" ? randomSystem(rng, M, most, lo, hi)
                                    : randomWithoutY(rng, M, most, lo, hi);
          bool many;
          if (!s.build(many)) {
            lock_guard<mutex> guard(lock);
            skipped += many;
            continue;
          }
          int n = s.trees.size();
          map<int, long> count1;
          map<string, long> cases1;
          long bad1 = 0, badRoot1 = 0;
          int example = -1;
          if (mode == "star") {
            vector<char> grows(n), root(n), near(n), mark(n);
            vector<Set> bads(n);
            for (int j = 0; j < n; j++) {
              grows[j] = s.grows(j), bads[j] = badLengths(s, j);
              root[j] = Rooted(s, j).parent[M] == 0;
              near[j] = s.C[aboveStar(s, j)] <= s.R;
            }
            int large = s.C.end() - upper_bound(s.C.begin(), s.C.end(), s.R);
            vector<int> d = s.distance(grows);
            for (int j = 0; j < n; j++) {
              string k = to_string(__builtin_popcount(bads[j])) + " bad lengths";
              cases1[k]++;
              if (large <= 1) cases1["at most one length above R"]++;
              if (d[j] >= 0) continue;
              cases1[k + ", stuck"]++;
              if (large <= 1) cases1["at most one length above R, stuck"]++;
              if (root[j]) cases1["M at the root, stuck"]++;
              if (!bads[j] || large <= 1 || root[j]) bad1++, example = j;
            }
            for (int i = 0; i < s.K; i++) {
              // The trees where all bad lengths are at most C[i].
              vector<int> e(n, -1), queue;
              for (int j = 0; j < n; j++)
                if (!(bads[j] >> i >> 1) && (grows[j] || (near[j] && !(bads[j] >> i))))
                  e[j] = 0, queue.push_back(j);
              for (size_t q = 0; q < queue.size(); q++)
                s.slides(queue[q], [&](int j) {
                  if (e[j] >= 0 || bads[j] >> i >> 1) return;
                  e[j] = e[queue[q]] + 1, queue.push_back(j);
                });
              for (int j = 0; j < n; j++)
                if (root[j] && bads[j] >> i == 1) {
                  count1[e[j]]++;
                  if (e[j] < 0) bad1++, badRoot1++, example = j;
                }
            }
          } else {
            for (int i = 0; i < s.K; i++)
              for (int sign : {-1, 1}) {
                int c = s.C[i], near = sign < 0 ? s.R : s.L, far = s.L + s.R - near;
                for (int x = 1; x <= M; x++) {
                  int y = x + sign * c;
                  if (!(s.U >> x & 1) || y < 1 || y > M || !(s.U >> y & 1)) continue;
                  vector<char> mark(n);
                  for (int j = 0; j < n; j++) mark[j] = s.F(j, i) >> y & 1;
                  vector<int> d = s.distance(mark);
                  // Can x take every length in C?
                  int top = s.C.back();
                  bool fits = x - top >= 1 - s.L || x + top <= M + s.R;
                  for (int j = 0; j < n; j++) {
                    if (!(s.F(j, i) >> x & 1)) continue;
                    if (near < 2 * c) {
                      // Only the lemma on the parent length applies.
                      if (s.lower(j, i) != min(x, y) || mark[j]) continue;
                      int k = parentLength(s, j, y);
                      if (k <= c || k > far) continue;
                      cases1["parent length at most L or R"]++;
                      if (d[j] < 0) bad1++, example = j;
                      continue;
                    }
                    if (!fits) {
                      cases1[d[j] < 0 ? "x cannot take a length, exceptions"
                                      : "x cannot take a length, others"]++;
                      continue;
                    }
                    count1[d[j]]++;
                    if (d[j] < 0) bad1++, example = j;
                  }
                }
              }
          }
          lock_guard<mutex> guard(lock);
          systems++, trees += n, bad += bad1, badRoot += badRoot1;
          for (auto [d, k] : count1) count[d] += k;
          for (auto [d, k] : cases1) cases[d] += k;
          if (example >= 0 && bad - bad1 < 3) print(s, example);
        }
      });
    join();
  } else if (mode == "fibre") {
    int M = number(2);
    mostTrees = 50000000;
    for (int sum = number(3); sum <= number(4); sum++)
      for (int L = 1; 2 * L <= sum; L++) {
        System s;
        s.L = L, s.R = sum - L, s.M = M, s.U = (Set(2) << M) - 2, s.X = 0;
        for (int c = 1; c <= M; c++) s.C.push_back(c);
        bool many;
        if (!s.build(many)) return puts("too many trees"), 1;
        int n = s.trees.size(), components = 0;
        vector<char> seen(n);
        vector<int> queue;
        for (int i = 0; i < n; i++) {
          if (seen[i]) continue;
          components++, seen[i] = 1, queue.assign(1, i);
          while (!queue.empty()) {
            int j = queue.back();
            queue.pop_back();
            s.slides(j, [&](int k) {
              if (!seen[k]) seen[k] = 1, queue.push_back(k);
            });
          }
        }
        printf("L=%d R=%d M=%d: %d trees, %d component%s\n", L, s.R, M, n, components,
               components == 1 ? "" : "s");
      }
    return 0;
  } else {
    puts("see the comment at the top of check_root_systems.cpp");
    return 1;
  }
  const char *what = mode == "star" || mode == "moving" ? "exceptions" : "stuck";
  printf("%ld systems (%ld skipped), %ld trees, %ld %s", systems, skipped, trees, bad,
         what);
  if (mode == "claim") printf(" (%ld with M a child of the root)", badRoot);
  puts("");
  for (auto [name, n] : cases) printf("  %s: %ld\n", name.c_str(), n);
  table("  trees by the number of slides needed:", count);
}
