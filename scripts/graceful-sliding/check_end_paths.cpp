// Slides along the paths from the two end labels to the root, for the graceful
// sliding conjecture. See workbook/graceful-sliding/staircases.md, "Slides
// along the paths of the end labels".
//
//   check_end_paths all ENDS L R M [SHOW]
//   check_end_paths random ENDS SEED LO HI SUM SECONDS [SHOW]
//   check_end_paths hard ENDS SEED LO HI SUM SECONDS [SHOW]
//
// The free labels are 1,...,M. The labels -L+1,...,0 and M+1,...,M+R belong to
// one root, which a staircase of longer edges connects. The tree has one edge
// of each length 1,...,M, and the edge of length M is at neither of its two
// staircase positions {0,M} and {1,M+1}.
//
// An end slide moves an edge that is on the path from M to the root or, for
// ENDS=2, on the path from 1 to the root. The program searches for the least
// number of end slides that bring M, or for ENDS=2 also 1, below the edge of
// length M. One more slide then puts this edge at a staircase position. Each
// path that it finds is replayed. For ENDS=0 it allows all slides instead,
// except those of length M, and looks for 1 or M below the edge of length M.
//
// A tree is stuck if its whole class under end slides has no such tree. In each
// such class the program checks the lemma on the largest branch at M, and for
// ENDS=2 also the reflected one at 1. It also counts the stuck trees that one
// slide of some other edge turns into a tree that is not stuck, and the stuck
// trees of the main shape: length M-1 joins a label to the root, and both 1 and
// M hang directly on this label. With ENDS=2 it also sorts the stuck trees by
// the first property that some tree of their class has: the main shape, the
// edge {1,M}, or 1 and M in one branch of the root. The others have them in
// different branches. In each class it looks for the tree where the longer one
// of the paths from 1 and M to the root has the fewest edges, and counts the
// stuck trees for each number of edges. It also checks the lemma on the largest
// joint branch.
//
// `all` tests all trees. `random` places the edges at random, longest first,
// with M between LO and HI, L,R>=1 and L+R=M+SUM+j, where j is 0, 1 or 2. Here
// SUM can be negative. `hard` changes such trees step by step to need many end
// slides, and can meet the same tree more than once. Both stop a search after
// 200,000 trees and count it as open. They use one thread each, and `all` uses
// eight.
#include <algorithm>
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
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
using namespace std;

typedef uint64_t Set;
const int SIZE = 48;
static int L, R, M, sides;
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

static void print(const char* what, const Tree& t) {
  static mutex lock;
  lock_guard<mutex> hold(lock);
  printf("  %s, L=%d R=%d M=%d:", what, L, R, M);
  for (int c = 1; c <= M; c++) printf(" %d-%d", t.x[c], t.x[c] + c);
  puts("");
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
static bool won(const Set* below) {
  return has(below[M], M) || (sides != 1 && has(below[M], 1));
}

static bool slidable(int c, Set b) {
  if (sides == 0) return c < M;
  return has(b, M) || (sides == 2 && has(b, 1));
}

// In a stuck class take the trees with the largest branch at the label z, which
// is 1 or M. For every length c on the path from z to the root, except the one
// at z, the label z has no free place at distance c outside the branch of c.
static void largest(const vector<Tree>& group, int z) {
  int size = 0;
  for (int pass = 0; pass < 2; pass++)
    for (const Tree& t : group) {
      Set below[SIZE], own = ~Set(0);
      branches(t, below);
      for (int c = 1; c <= M; c++)
        if (has(below[c], z)) own &= below[c];
      int n = __builtin_popcountll(own);
      if (pass == 0) size = max(size, n);
      if (pass == 0 || n < size) continue;
      for (int c = 1; c <= M; c++) {
        if (!has(below[c], z) || below[c] == own) continue;
        bool good = z == M ? c > R && has(below[c], M - c)
                           : c > L && has(below[c], 1 + c);
        if (!good) print("FAILED largest branch", t), exit(1);
      }
    }
}

// The lemma on both ends: among the trees of a class, take one where the
// branches at 1 and at M together are as large as possible.
static atomic<long> joints{0};
static void joint(const vector<Tree>& group) {
  int size = 0;
  for (int pass = 0; pass < 2; pass++)
    for (const Tree& t : group) {
      Set below[SIZE], a = ~Set(0), b = ~Set(0);
      branches(t, below);
      for (int c = 1; c <= M; c++) {
        if (has(below[c], 1)) a &= below[c];
        if (has(below[c], M)) b &= below[c];
      }
      Set both = a | b;
      int n = __builtin_popcountll(both);
      if (pass == 0) size = max(size, n);
      if (pass == 0 || n < size) continue;
      for (int c = 1; c <= M; c++) {
        if (!(below[c] & ~both)) continue;
        bool good = true;
        if (has(below[c], 1)) good = c > L && has(below[c], 1 + c);
        if (has(below[c], M))
          good = good && c > R && has(below[c], M - c);
        if (!good) print("FAILED joint branch", t), exit(1);
      }
      joints++;
    }
}
static bool mainShape(const Tree& t) {
  int u = max(node(t.x[M - 1]), node(t.x[M - 1] + M - 1));
  bool root = !node(t.x[M - 1]) || !node(t.x[M - 1] + M - 1);
  return root && u > 1 && u < M && t.x[u - 1] == 1 && t.x[M - u] == u;
}
// The fewest edges on the longer one of the two paths to the root, in a class.
static map<int, long> nearest;
static long kinds[4];
static void sortClass(const vector<Tree>& group) {
  static mutex lock;
  int best = SIZE, kind = 3;
  for (const Tree& t : group) {
    Set below[SIZE];
    branches(t, below);
    int a = 0, b = 0;
    bool both = false;
    for (int c = 1; c <= M; c++) {
      a += has(below[c], 1), b += has(below[c], M);
      both = both || (has(below[c], 1) && has(below[c], M));
    }
    best = min(best, max(a, b));
    if (both) kind = min(kind, mainShape(t) ? 0 : t.x[M - 1] == 1 ? 1 : 2);
  }
  lock_guard<mutex> hold(lock);
  nearest[best]++;
  kinds[kind]++;
}

// The number of end slides, -1 for a stuck tree, or -2 for an open one.
static atomic<long> replays{0};
static int search(const Tree& start, size_t most, bool sorted) {
  Set below[SIZE];
  branches(start, below);
  if (won(below)) return 0;
  vector<Tree> queue = {start};
  vector<int> from = {-1};
  unordered_map<Tree, int, Hash> seen;
  seen[start] = 0;
  for (size_t i = 0; i < queue.size(); i++) {
    if (queue.size() > most) return -2;
    Tree t = queue[i];
    branches(t, below);
    for (int c = 1; c <= M; c++) {
      Set b = below[c];
      if (!slidable(c, b)) continue;
      for (int x = 1 - L; x + c <= M + R; x++) {
        if (x == t.x[c] || has(b, node(x)) == has(b, node(x + c))) continue;
        Tree s = t;
        s.x[c] = x;
        if (!seen.emplace(s, queue.size()).second) continue;
        queue.push_back(s);
        from.push_back(i);
        Set after[SIZE];
        branches(s, after);
        if (!won(after)) continue;
        // Replay the path and the last slide.
        int n = 0;
        Tree last = s;
        last.x[M] = has(after[M], M) ? 0 : 1;
        bool good = valid(last);
        for (int j = queue.size() - 1; j >= 0; j = from[j]) {
          good = good && valid(queue[j]);
          if (from[j] < 0) break;
          int moved = 0;
          for (int d = 1; d <= M; d++)
            moved += queue[j].x[d] != queue[from[j]].x[d];
          good = good && moved == 1;
          n++;
        }
        if (!good) {
          print("FAILED replay", start);
          exit(1);
        }
        replays++;
        return n;
      }
    }
  }
  if (sides) largest(queue, M);
  if (sides == 2) largest(queue, 1);
  if (sides == 2) joint(queue);
  if (sides == 2 && sorted) sortClass(queue);
  return -1;
}
static atomic<long> freed{0}, shaped{0};
static bool oneMore(const Tree& t) {
  Set below[SIZE];
  branches(t, below);
  for (int c = 1; c <= M; c++)
    for (int x = 1 - L; x + c <= M + R; x++) {
      if (x == t.x[c] || (c == M && (x == 0 || x == 1)) ||
          has(below[c], node(x)) == has(below[c], node(x + c)))
        continue;
      Tree s = t;
      s.x[c] = x;
      if (search(s, 200000, false) >= 0) return true;
    }
  return false;
}

struct Count {
  map<int, long> n;
  void add(const Tree& t, int d) {
    n[d]++;
    if (d == -1) freed += oneMore(t), shaped += mainShape(t);
    if (d < 0 && show-- > 0) print(d == -1 ? "stuck" : "open", t);
  }
};
static void list(int c, Tree& t, int* up, int thread, long& k, Count& count) {
  if (c == 0) return count.add(t, search(t, 1 << 24, true));
  for (int x = 1 - L; x + c <= M + R; x++) {
    if (c == M && (x == 0 || x == 1)) continue;
    int a = node(x), b = node(x + c);
    while (up[a] != a) a = up[a];
    while (up[b] != b) b = up[b];
    if (a == b) continue;
    if (c == max(1, M - 4) && k++ % 8 != thread) continue;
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

int main(int argc, char** argv) {
  string mode = argc > 1 ? argv[1] : "";
  Count total;
  if (mode == "all" && argc > 5) {
    sides = atoi(argv[2]), L = atoi(argv[3]), R = atoi(argv[4]);
    M = atoi(argv[5]);
    if (argc > 6) show = atoi(argv[6]);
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
    for (auto& c : count)
      for (auto& [d, k] : c.n) total.n[d] += k;
    printf("ends=%d L=%d R=%d M=%d:", sides, L, R, M);
  } else if ((mode == "random" || mode == "hard") && argc > 7) {
    sides = atoi(argv[2]);
    rng.seed(atoi(argv[3]));
    int lo = atoi(argv[4]), hi = atoi(argv[5]), sum = atoi(argv[6]);
    double seconds = atof(argv[7]);
    if (argc > 8) show = atoi(argv[8]);
    auto start = chrono::steady_clock::now();
    auto more = [&] {
      return chrono::duration<double>(chrono::steady_clock::now() - start)
                 .count() < seconds;
    };
    while (more()) {
      M = lo + pick(hi - lo + 1);
      int k = max(3, M + sum + pick(3));
      L = 1 + pick(k - 1), R = k - L;
      if (L > M) L = M;
      if (R > M) R = M;
      Tree t;
      if (!randomTree(t)) continue;
      int d = search(t, 200000, true);
      total.add(t, d);
      if (mode == "random") continue;
      auto energy = [](int d) { return d < 0 ? 20. : double(d); };
      for (int i = 0; i < 400 && more() && d >= 0; i++) {
        double heat = max(.1, .6 * (1 - i / 300.));
        int c = 1 + pick(M), x = 1 - L + pick(M + R + L - c);
        Set below[SIZE];
        branches(t, below);
        if (x == t.x[c] || (c == M && (x == 0 || x == 1)) ||
            has(below[c], node(x)) == has(below[c], node(x + c)))
          continue;
        Tree s = t;
        s.x[c] = x;
        int e = search(s, 200000, true);
        total.add(s, e);
        if (energy(e) < energy(d) &&
            exp((energy(e) - energy(d)) / heat) <= pick(1000000) / 1e6)
          continue;
        t = s, d = e;
      }
    }
    printf("%s ends=%d %d<=M<=%d L+R>=M%+d:", mode.c_str(), sides, lo, hi, sum);
  } else {
    puts("see the comment at the top of this file for the modes");
    return 1;
  }
  long n = 0;
  for (auto& [d, k] : total.n) n += k;
  printf(" %ld trees, %ld stuck (%ld freed, %ld main shape), %ld open", n,
         total.n[-1], freed.load(), shaped.load(), total.n[-2]);
  printf("; slides");
  for (auto& [d, k] : total.n)
    if (d >= 0) printf(" %d:%ld", d, k);
  if (!nearest.empty())
    printf("; classes with main shape %ld, {1,M} %ld, one branch %ld, other %ld"
           "; longer path",
           kinds[0], kinds[1], kinds[2], kinds[3]);
  for (auto& [d, k] : nearest) printf(" %d:%ld", d, k);
  if (joints) printf("; %ld trees with largest joint branch", joints.load());
  printf("; %ld replays\n", replays.load());
}
