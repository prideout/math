// Staircase fibres with L + R = m - 2 - d and long outer intervals.
//
//   c++ -std=c++20 -O3 check_bounded_deficit.cpp -o /tmp/check_bounded_deficit
//   /tmp/check_bounded_deficit game S
//   /tmp/check_bounded_deficit replay d L R TRIALS [SEED]
//   /tmp/check_bounded_deficit second d L R TRIALS [SEED]
//
// `game` solves the block game on [0,S] by exhaustive search. `replay` takes
// random trees of a fibre and carries out all slides of the proof, until the
// longest free edge is at a staircase position. Each slide is checked, and so
// is each claim of the proof on the way. `second` does this for a single round
// that takes in the second label of a class, which is rare in full replays.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using std::max;
using std::min;
using std::set;
using std::vector;
typedef unsigned long long u64;

#define CHECK(ok) check((ok), #ok, __LINE__)
static std::string where;
static void check(bool ok, const char *text, int line) {
  if (ok) return;
  printf("FAILED line %d: %s %s\n", line, text, where.c_str());
  exit(1);
}

// ---------------------------------------------------------------------------
// The block game. A state is a tree on a set W in [0,S] that contains 0, with
// the lengths 1..f-1. Entry c-1 is the lower end of the edge of length c.

typedef vector<signed char> Block;
struct Hash {
  size_t operator()(const Block &t) const {
    u64 h = 1469598103934665603ull;
    for (auto x : t) h = (h ^ (unsigned char)(x + 1)) * 1099511628211ull;
    return h;
  }
};
struct Insert {  // slides (length, lower end) on W+g, and then e_f at low
  int g = -1, low = 0;
  vector<std::pair<int, int>> slides;
};

static u64 bit(int x) { return 1ull << x; }
static u64 labels(const Block &t) {
  u64 m = 1;
  for (size_t c = 1; c <= t.size(); c++)
    m |= bit(t[c - 1]) | bit(t[c - 1] + (int)c);
  return m;
}
// Labels that are joined to `s` when the edge `skip` is removed.
static u64 reach(const Block &t, int skip, u64 s) {
  for (bool more = true; more;) {
    more = false;
    for (int c = 1; c <= (int)t.size(); c++) {
      u64 p = bit(t[c - 1]) | bit(t[c - 1] + c);
      if (c != skip && (s & p) && (s & p) != p) s |= p, more = true;
    }
  }
  return s;
}

struct Game {
  int S;
  std::unordered_map<Block, bool, Hash> memo[40];
  long inserts = 0, lost = 0;

  // Take g into the block. First the edge e_f is at g and leaves the block.
  bool insert(const Block &t0, int g, Insert *out) {
    inserts++;
    int f = t0.size() + 1;
    u64 V = labels(t0) | bit(g);
    vector<Block> todo{t0};
    vector<int> from{-1}, len{0};
    std::unordered_set<Block, Hash> seen{t0}, tried;
    for (size_t i = 0; i < todo.size(); i++) {
      Block t = todo[i];
      u64 Q = reach(t, 0, bit(g)), P = V & ~Q;
      for (int s = 0; s + f <= S; s++) {
        u64 a = bit(s), b = bit(s + f);
        if (!(((Q & a) && (P & b)) || ((P & a) && (Q & b)))) continue;
        Block n = t;
        n.push_back(s);
        if (!tried.insert(n).second || !good(n)) continue;
        if (out) {
          out->g = g, out->low = s, out->slides.clear();
          for (int j = i; from[j] >= 0; j = from[j])
            out->slides.push_back({len[j], todo[j][len[j] - 1]});
          std::reverse(out->slides.begin(), out->slides.end());
        }
        return true;
      }
      for (int c = 1; c < f; c++) {
        u64 A = reach(t, c, 1 | bit(g));
        for (int s = 0; s + c <= S; s++) {
          if (!(V & bit(s)) || !(V & bit(s + c)) || s == t[c - 1]) continue;
          if (!(A & bit(s)) == !(A & bit(s + c))) continue;
          Block n = t;
          n[c - 1] = s;
          if (seen.insert(n).second)
            todo.push_back(n), from.push_back(i), len.push_back(c);
        }
      }
    }
    return false;
  }
  bool missed(const Block &t, int r, Insert *out) {
    int f = t.size() + 1;
    return insert(t, r, out) || (f >= 4 && r + f <= S && insert(t, r + f, out));
  }
  static Block hang(Block t, int low) {
    t.push_back(low);
    return t;
  }
  // Can we always go on until a new label is outside of [0,S]?
  bool good(const Block &t) {
    int f = t.size() + 1;
    auto it = memo[f].find(t);
    if (it != memo[f].end()) return it->second;
    u64 V = labels(t);
    bool ok = true;
    for (int r = 0; r < f && ok; r++) {
      vector<int> c;
      for (int p = r; p <= S; p += f)
        if (V & bit(p)) c.push_back(p);
      if (c.empty()) {
        ok = missed(t, r, nullptr);
        continue;
      }
      if (c[0] >= f) ok = good(hang(t, c[0] - f));
      for (size_t i = 0; i < c.size() && ok; i++) {
        bool top = i + 1 == c.size();
        if (c[i] + f > S || (!top && c[i + 1] == c[i] + f)) continue;
        ok = good(hang(t, c[i])) || (!top && good(hang(t, c[i + 1] - f)));
      }
    }
    lost += !ok;
    return memo[f][t] = ok;
  }
};

// ---------------------------------------------------------------------------
// Trees of a staircase fibre.

struct Progress {};
static std::mt19937_64 rng;
static int pick(int n) { return rng() % n; }
static std::map<std::string, long> count;

struct Tree {
  int L, R, m, n, d, J;
  vector<int> low;       // lower end of each free length
  set<int> fixed;        // contracted edges
  bool clearing = true;  // the slides must not bring a long edge nearer
  long slides = 0;

  int node(int x) const {
    CHECK(1 - L <= x && x <= n);
    return 1 <= x && x <= m ? x : 0;
  }
  bool range(int x) const { return 1 - L <= x && x <= n; }
  vector<vector<std::pair<int, int>>> graph() const {
    vector<vector<std::pair<int, int>>> a(m + 1);
    for (int c = 1; c <= m; c++) {
      int p = node(low[c]), q = node(low[c] + c);
      a[p].push_back({q, c}), a[q].push_back({p, c});
    }
    return a;
  }
  // parent label and parent length of every free label
  void parents(vector<int> &par, vector<int> &len, vector<int> &order) const {
    auto a = graph();
    par.assign(m + 1, -1), len.assign(m + 1, 0), order = {0};
    par[0] = 0;
    for (size_t i = 0; i < order.size(); i++)
      for (auto [q, c] : a[order[i]])
        if (par[q] < 0) par[q] = order[i], len[q] = c, order.push_back(q);
    CHECK((int)order.size() == m + 1);
  }
  vector<char> below(int c) const {
    auto a = graph();
    vector<char> up(m + 1, 0);
    vector<int> todo{0};
    up[0] = 1;
    for (size_t i = 0; i < todo.size(); i++)
      for (auto [q, e] : a[todo[i]])
        if (e != c && !up[q]) up[q] = 1, todo.push_back(q);
    for (auto &u : up) u = !u;
    return up;
  }
  bool in(int c, int x) const { return node(x) && below(c)[x]; }

  // The contact of the long edge of length m-j with the root, or 0.
  int home(int j) const {
    int p = low[m - j], q = p + m - j;
    return node(p) == 0 ? q : node(q) == 0 ? p : 0;
  }
  int twice(int w) const { return abs(2 * w - 2 * R - d - 3); }
  // Twice the distance from the centre, capped at d+7 (and not for e_m).
  vector<int> heights() const {
    vector<int> h;
    for (int j = 0; j <= J; j++) {
      int w = home(j), t = w ? twice(w) : d + 7;
      h.push_back(j ? min(t, d + 7) : t);
    }
    return h;
  }
  void slide(int c, int p, bool contracted = false) {
    CHECK(range(p) && range(p + c));
    CHECK(contracted || !fixed.count(c));
    auto F = below(c);
    int a = node(p), b = node(p + c);
    CHECK((a && F[a]) != (b && F[b]));
    auto before = heights();
    low[c] = p, slides++;
    auto after = heights();
    CHECK(after[0] >= before[0]);
    if (clearing)
      for (int j = 1; j <= J; j++) CHECK(after[j] >= before[j]);
    if (clearing && after != before) throw Progress();
    if (after[0] > before[0]) throw Progress();
  }
  void join(int x, int y, bool contracted = false) {
    slide(abs(x - y), min(x, y), contracted);
  }
  // Move a long edge to the root at the label x.
  void carry(int j, int x) {
    int k = m - j, p = x - k >= 1 - L ? x - k : x;
    CHECK(node(p) == 0 || node(p + k) == 0);
    slide(k, p, true);
  }
  void reflect() {
    for (int c = 1; c <= m; c++) low[c] = m + 1 - low[c] - c;
    std::swap(L, R);
    n = m + R;
  }

  // Gap lemma: bring z out of the branch below e_k. The labels of A include the
  // top of this branch, and all of them are on the same side of z.
  void gap(int k, const set<int> &A, int z) {
    while (in(k, z)) {
      vector<int> par, len, order;
      parents(par, len, order);
      auto path = [&](int to) {
        vector<int> p{to};
        while (p.back()) p.push_back(par[p.back()]);
        std::reverse(p.begin(), p.end());
        return p;
      };
      auto p = path(z);
      size_t i = 0;
      for (size_t j = 0; j < p.size(); j++)
        if (A.count(p[j])) i = j;
      int a = p[i], t = z - a;
      CHECK(A.count(a) && a != z);
      while (true) {
        int b = p[i + 1], c = len[b];
        if (!in(c, b + t)) {
          slide(c, min(p[i], b) + t);
          break;
        }
        p = path(b + t);
        i = std::find(p.begin(), p.end(), b) - p.begin();
        CHECK(i + 1 < p.size());
      }
    }
  }

  // Prune the branch B below e_c, which hangs at x. Afterwards B is a star at
  // x, or it has labels on both sides of x and each child q of x has at most
  // the label 2x-q below it.
  void prune(int c, int x) {
    int keep = J + 2;
    while (true) {
      vector<int> par, len, order;
      parents(par, len, order);
      CHECK(len[x] == c);
      auto B = below(c);
      int left = 0, right = 0, z = 0;
      for (int y = 1; y <= m; y++)
        if (B[y] && y != x) {
          (y < x ? left : right)++;
          if (y < x ? x - y <= L - keep : y - x <= R - keep) z = y;
        }
      if (z) {
        gap(c, {x}, z);
        continue;
      }
      bool again = false;
      if (left && right) {
        again = twoSides(c, x);
      } else if (right) {
        again = pruneRight(c, x);
      } else if (left) {  // reflect, so that x is the least label
        reflect();
        again = pruneRight(c, m + 1 - x);
        reflect();
      }
      if (!again) return;
    }
  }
  bool twoSides(int c, int x) {
    vector<int> par, len, order;
    parents(par, len, order);
    auto B = below(c);
    for (int z : order) {
      if (!z || !B[z] || z == x) continue;
      int q = z;
      while (par[q] != x) q = par[q];
      if (z == q || z == 2 * x - q) continue;
      int s = (z < x) == (q < x) ? z - (q - x) : z + (q - x);
      CHECK(range(s) && !(node(s) && B[s]));
      join(z, s);
      count["two-sided slides"]++;
      return true;
    }
    return false;
  }
  // Here x = min B. Make a slide toward a star at x, if there is one.
  bool pruneRight(int c, int x) {
    bool any = false;
    while (true) {
      vector<int> par, len, order;
      parents(par, len, order);
      auto B = below(c);
      auto under = [&](int z, int w) {  // is z in the subtree at w?
        while (z && z != w) z = par[z];
        return z == w;
      };
      bool moved = false;
      for (int y = 1; y <= m; y++)
        if (B[y] && y != x && y - x <= R - J - 2) return true;  // a new gap
      // Children of a long edge {x,q}.
      int longest = x + R - J - 2 + L + 1;
      for (int w : order) {
        if (!w || !B[w] || w == x || par[w] == x) continue;
        int q = par[w];
        if (par[q] != x || q - x < longest) continue;
        int h = q - x;
        if (w > q || w >= R + d + 6) {
          CHECK(range(w - h) && !(node(w - h) && B[w - h]));
          join(w - h, w);
        } else {
          int s = 2 * w - q;
          CHECK(range(s) && (s == x || !(node(s) && B[s])));
          join(s, w);
          count["midpoint or exit below a long edge"]++;
        }
        moved = true;
        break;
      }
      // Slides out of B, and slides to smaller labels.
      for (int z : order) {
        if (moved) break;
        if (!z || !B[z] || z == x) continue;
        for (int w = z; w != x && !moved; w = par[w]) {
          int h = len[w];
          if (par[w] == x && w - x >= longest) {
            CHECK(z == w);
            continue;
          }
          CHECK(range(z - h) && h < m - J);
          if (!(node(z - h) && B[z - h])) join(z - h, z), moved = true;
        }
      }
      for (int w : order) {
        if (moved) break;
        if (!w || !B[w] || w == x || len[w] + x >= x + longest) continue;
        int h = len[w];
        for (int z = x + 1; z < w && !moved; z++)
          if (B[z] && under(z, w)) {
            CHECK(par[w] < w && !under(z - h, w));
            join(z - h, z), moved = true;
          }
      }
      if (!moved) {
        for (int z = 1; z <= m; z++)
          if (B[z] && z != x) CHECK(par[z] == x);
        return any;
      }
      any = true;
    }
  }

  // Moving lemma. A path runs away from the root from u to x and ends with
  // e_c from `next` to x. The labels of A are joined to it and stay. Bring A
  // without x below e_c.
  void move(int c, int x, int next, int u, set<int> A) {
    vector<int> par, len, order;
    parents(par, len, order);
    CHECK(par[x] == next && len[x] == c);
    int k = len[u], other = 2 * x - next;
    CHECK(x - k >= 1 - L || x + k <= n);  // x is not bad for the length k
    if (k >= m - J) {
      // e_k is at the root or joins two end labels. Keep the block.
      int t = x - k >= 1 - L ? x - k : x + k;
      if (!in(k, t)) {
        CHECK(!in(c, t));
        join(x, t);
        CHECK(in(c, u));
        return;
      }
    }
    gap(k, A, other);
    prune(c, x);
    CHECK(!in(k, other));
    parents(par, len, order);
    CHECK(len[u] == k && par[x] == next);
    int t = x - k >= 1 - L ? x - k : x + k;
    if (x - k >= 1 - L && x + k <= n && pick(2)) t = x + k;
    CHECK(!in(c, t));
    if (in(k, t)) join(x, other), count["moving lemma, second case"]++;
    else count["moving lemma, first case"]++;
    join(x, t);
    for (int a : A)
      if (a != x) CHECK(in(c, a));
  }
  // Bring y = x +- c below e_c, where x is below e_c already.
  void step(int x, int y) {
    int c = abs(x - y);
    CHECK(in(c, x) && node(y));
    if (in(c, y)) return;
    vector<int> par, len, order;
    parents(par, len, order);
    if (len[x] != c || par[x] != y) join(x, y);
    move(c, x, y, y, {x, y});
    CHECK(in(c, y));
  }

  // ------------------------------------------------------------------------
  // The choice of the tree: move the long edge that is nearest to the centre.

  bool clear(std::map<int, Game> &games) {
    fixed.clear();
    int i = 0;
    for (int j = 1; j <= J; j++)
      if (home(j) && twice(home(j)) < twice(home(i))) i = j;
    int w = home(i), S = twice(w);
    if (S >= d + 7) return false;
    if (2 * w > 2 * R + d + 3) reflect(), w = m + 1 - w;
    for (int j = 0; j <= J; j++)
      if (home(j) == w + S) S--;  // a tie
    Game &G = games[S];
    G.S = S;
    CHECK(G.good({}));
    Block W;
    fixed.insert(m - i);
    while (true) {
      int f = W.size() + 1;
      u64 V = labels(W);
      auto has = [&](int x) { return 0 <= x && x <= S && (V & bit(x)); };
      auto F = below(f);
      vector<int> all;
      for (int x = 1; x <= m; x++)
        if (F[x]) all.push_back(x - w);
      int x = all[pick(all.size())];
      // Go to the window, or to a contact before it.
      while (x < 0 && !has(x + f)) step(w + x, w + x + f), x += f;
      while (x > S && !has(x - f)) step(w + x, w + x - f), x -= f;
      int r = (x % f + f) % f;
      vector<int> c;
      for (int p = r; p <= S; p += f)
        if (has(p)) c.push_back(p);
      if (c.size()) {
        int a = -1, b = -1;  // the neighbors of x in the block
        for (int p : c) {
          if (p < x) a = p;
          if (p > x && b < 0) b = p;
        }
        if (x < 0) CHECK(b == x + f);
        if (x > S) CHECK(a == x - f);
        bool up = a < 0;
        if (a >= 0 && b >= 0) up = !G.good(Game::hang(W, a));
        while (!has(up ? x + f : x - f)) {
          int y = up ? x + f : x - f;
          step(w + x, w + y), x = y;
        }
        int p = up ? x + f : x - f;
        join(w + x, w + p);
        if (x < 0 || x > S) {
          count[x < 0 ? "contact on the left" : "contact beyond the window"]++;
          carry(i, w + x);  // this throws
          CHECK(false);
        }
        count["new label at a contact"]++;
        W.push_back(min(x, p));
      } else {
        while (x > r) step(w + x, w + x - f), x -= f;
        take(G, W, r, i, w);
      }
      fixed.insert(f);
      CHECK(G.good(W));
      u64 now = labels(W);
      for (int p = 0; p <= S; p++)
        if (now & bit(p)) CHECK(in(m - i, w + p));
    }
  }
  // A label of the branch below the long edge lets this edge move there.
  void tryCarry(int i, int x) {
    if (in(m - i, x)) carry(i, x), CHECK(false);
  }
  // The block misses the class of r. Take in r or r+f.
  void take(Game &G, Block &W, int r, int i, int w, bool second = false) {
    int f = W.size() + 1, x = w + r, k = m - i;
    Insert how;
    CHECK(second ? G.insert(W, r + f, &how) : G.missed(W, r, &how));
    int g = w + how.g;
    bool late = false;
    if (in(k, x)) {
      tryCarry(i, x - f);
      join(x, x - f);
    }
    if (g == x) {
      count["first label of a class"]++;
    } else if (!in(f, g)) {
      vector<int> par, len, order;
      if (in(k, g)) {
        parents(par, len, order);
        if (len[x] != f || par[x] != g) join(x, g);
        prune(f, x);
        parents(par, len, order);
        int h = len[g], p = par[g];
        CHECK(p && h > f);
        bool window = w <= p && p <= w + G.S;
        if (!window && p > i && p <= m - i) tryCarry(i, p);
        int t = window ? x - h : p - f;
        CHECK(abs(t - x) == h && !in(f, t));
        if (node(t)) tryCarry(i, t);
        join(x, t);
        CHECK(in(f, g));
        count["second label, from below the block"]++;
      } else {
        late = true;
        count["second label, from outside"]++;
      }
    } else {
      count["second label, already there"]++;
    }
    CHECK(!in(k, g));
    Block T = W;
    for (auto [c, p] : how.slides) slide(c, w + p, true), T[c - 1] = p;
    if (late) {
      u64 Q = reach(T, 0, bit(how.g));
      set<int> A{x};
      for (int p = 0; p <= G.S; p++)
        if (Q & bit(p)) A.insert(w + p);
      vector<int> par, len, order;
      parents(par, len, order);
      if (len[x] != f || par[x] != g) join(x, g);
      move(f, x, g, g, A);
    }
    slide(f, w + how.low);
    T.push_back(how.low);
    W = T;
  }

  // ------------------------------------------------------------------------
  // All long edges are far from the centre. Move e_m toward the end.

  int v() const { return home(0); }
  void noUnit() {  // no label on the left of v is below the unit edge
    auto F = below(1);
    for (int x = 1; x < v(); x++)
      if (F[x]) {
        set<int> old = fixed;
        fixed = {m};
        while (x < v() - 1) step(x, x + 1), x++;
        join(x, v());
        carry(0, x);
        CHECK(false);
      }
  }
  void noTwo() {  // the same for e_2, while e_1 is at {v,v+1}
    auto F = below(2);
    for (int x = 1; x < v(); x++)
      if (F[x]) {
        while (x < v() - 2) step(x, x + 2), x += 2;
        if (x == v() - 1) {
          join(x, v() + 1);
          noUnit();
        } else {
          join(x, v());
          carry(0, x);
        }
        CHECK(false);
      }
  }
  void last() {  // the path a,b,p with lengths 2 and 1
    int a = v() - 1, b = v() + 1, p = v() + 2;
    vector<int> par, len, order;
    parents(par, len, order);
    CHECK(par[p] == b && par[b] == a && len[p] == 1 && len[b] == 2);
    move(1, p, b, a, {a, b, p});
    noUnit();
    CHECK(false);
  }
  void end() {
    int V = v(), a = V - 1, b = V + 1, p = V + 2, q = V + 3;
    CHECK(2 <= V && V <= R - 2);
    clearing = false;
    fixed = {m};
    auto some = [&](int c) {
      auto F = below(c);
      vector<int> all;
      for (int x = 1; x <= m; x++)
        if (F[x]) all.push_back(x);
      return all[pick(all.size())];
    };
    noUnit();
    for (int x = some(1); x > b; x--) step(x, x - 1), noUnit();
    join(b, V);
    fixed.insert(1);
    noTwo();
    int x = some(2);
    for (; x > q; x -= 2) step(x, x - 2), noTwo();
    fixed = {m};
    auto first = [&] {
      count["path through v+2"]++;
      join(p, V), join(p, b), join(a, b);
      last();
    };
    if (x == p) first();
    CHECK(x == q);
    join(q, b);
    fixed = {m, 1, 2};
    vector<int> par, len, order;
    while (in(1, p)) {
      if (in(2, p)) {
        fixed = {m};
        // F_2 hangs at q, and v is still the parent of b
        first();
      }
      parents(par, len, order);
      CHECK(par[p] != q);
      oneUp(b, q, p);
    }
    noUnit();
    parents(par, len, order);
    gap(len[p], {p}, a);
    noUnit();
    fixed = {m};
    count["path through v+3"]++;
    join(p, q), join(a, b);
    fixed = {m, 2};
    move(1, q, p, p, {p, q});
    noUnit();
    fixed = {m};
    join(b, p);
    last();
  }
  // One translation by 1 that takes p = b+1 away from b.
  void oneUp(int b, int q, int p) {
    vector<int> par, len, order;
    parents(par, len, order);
    auto path = [&](int to) {
      vector<int> s{to};
      while (s.back()) s.push_back(par[s.back()]);
      std::reverse(s.begin(), s.end());
      return s;
    };
    auto s = path(p);
    size_t i = std::find(s.begin(), s.end(), b) - s.begin();
    CHECK(s[i + 1] != q);
    while (in(len[s[i + 1]], s[i + 1] + 1)) {
      int c = s[i + 1];
      s = path(c + 1);
      i = std::find(s.begin(), s.end(), c) - s.begin();
      CHECK(i + 1 < s.size());
    }
    slide(len[s[i + 1]], min(s[i], s[i + 1]) + 1);
  }

  void run(std::map<int, Game> &games) {
    while (v() != 1 && v() != m) {
      try {
        clearing = true;
        if (clear(games)) CHECK(false);
        fixed.clear();
        if (2 * v() > 2 * R + d + 3) reflect();
        end();
      } catch (Progress &) {
        count["rounds of the extremal choice"]++;
      }
    }
  }
};

// A random tree. Some long edges start close to the centre. The edges in
// `given` (length, lower end) form a tree on the root and some labels. Then
// the other long edges start far from the centre, and these edges stay.
typedef vector<std::pair<int, int>> Edges;
static void mix(Tree &T, int s, int lengths, const Edges &given) {
  set<int> stay;
  for (auto [c, p] : given) stay.insert(c);
  for (; s > 0; s--) {
    int c = 1 + pick(lengths);
    if (stay.count(c)) continue;
    auto F = T.below(c);
    vector<int> all;
    for (int x = 1; x <= T.m; x++)
      if (F[x]) all.push_back(x);
    int x = all[pick(all.size())], y = x + (pick(2) ? c : -c);
    if (T.range(y) && !(T.node(y) && F[y])) T.low[c] = min(x, y);
  }
}
static bool randomTree(Tree &T, const Edges &given = {}) {
  int m = T.m;
  T.low.assign(m + 1, 1000000);
  vector<int> owner(m + 1, 0), use(m + 1, 0);
  for (auto [c, p] : given) {
    T.low[c] = p, use[c] = 1;
    for (int x : {p, p + c})
      if (1 <= x && x <= m) owner[x] = c;
  }
  for (int j = 0; j <= T.J; j++)
    for (int tries = 0; tries < 200 && !use[m - j]; tries++) {
      int k = m - j, half = (T.d + 9) / 2 + (pick(3) ? 0 : pick(T.R));
      int x = T.R + (T.d + 3) / 2 - half + pick(2 * half + 2);
      if (given.size()) x = 1 + pick(m);
      if (x < 1 || x > m || owner[x]) continue;
      if (given.size() && T.twice(x) < T.d + 7) continue;
      if (x - k >= 1 - T.L && x - k <= 0) T.low[k] = x - k;
      else if (x + k > m && x + k <= T.n) T.low[k] = x;
      else continue;
      owner[x] = k, use[k] = x;
    }
  for (int j = 0; j <= T.J; j++)
    if (!use[m - j]) return false;
  // Hang all other labels on the root.
  vector<int> match(m + 1, 0);
  std::function<bool(int, vector<char> &)> place = [&](int x, vector<char> &s) {
    vector<int> order;
    for (int c = 1; c < m - T.J; c++) order.push_back(c);
    std::shuffle(order.begin(), order.end(), rng);
    for (int c : order) {
      if (s[c] || use[c]) continue;
      bool down = x - c <= 0 && x - c >= 1 - T.L;
      bool up = x + c > m && x + c <= T.n;
      if (!down && !up) continue;
      s[c] = 1;
      if (!match[c] || place(match[c], s)) {
        match[c] = x;
        return true;
      }
    }
    return false;
  };
  for (int x = 1; x <= m; x++) {
    vector<char> s(m + 1, 0);
    if (!owner[x] && !place(x, s)) return false;
  }
  for (int c = 1; c < m - T.J; c++) {
    int x = match[c];
    if (use[c]) continue;
    T.low[c] = x - c <= 0 && x - c >= 1 - T.L ? x - c : x;
  }
  static const int amounts[] = {0, 50, 500, 3000};
  bool keep = given.size() || pick(4);
  mix(T, amounts[pick(4)], keep ? m - T.J - 1 : m, given);
  return T.home(0) != 0;
}

// One round that takes in the second label r+f of a class missed by a block.
static void second(Tree &T, Game &G, const vector<std::pair<Block, int>> &all) {
  auto [W, r] = all[pick(all.size())];
  int i = pick(T.J + 1), w = (2 * T.R + T.d + 3 - G.S) / 2, f = W.size() + 1;
  int k = T.m - i, g = w + r + f;
  if (w > T.R + i || w <= i) return;
  Edges given{{k, w}};
  for (int c = 1; c < f; c++) given.push_back({c, w + W[c - 1]});
  while (!randomTree(T, given)) {}
  T.fixed.clear();
  for (auto [c, p] : given) T.fixed.insert(c);
  bool under = pick(4);  // try to get g below the block
  for (int tries = 0; tries < 300 && under && !T.in(k, g); tries++)
    mix(T, 10, T.m - T.J - 1, given);
  for (int tries = 0; tries < 3000; tries++) {
    auto F = T.below(f);
    for (int x = 1; x <= T.m; x++)
      if (F[x] && ((x - w - r) % f) == 0) {
        try {
          while (x < w + r) T.step(x, x + f), x += f;
          while (x > w + r) T.step(x, x - f), x -= f;
          T.take(G, W, r, i, w, true);
        } catch (Progress &) {
          count["the long edge could move"]++;
          return;
        }
        u64 now = labels(W);
        for (int p = 0; p <= G.S; p++)
          if (now & bit(p)) CHECK(T.in(k, w + p));
        CHECK(now & bit(r + f));
        count["rounds completed"]++;
        return;
      }
    mix(T, 1, T.m - T.J - 1, given);
  }
  count["class not reached"]++;
}

int main(int argc, char **argv) {
  std::string mode = argc > 1 ? argv[1] : "";
  if (mode == "game" && argc == 3) {
    Game G;
    G.S = atoi(argv[2]);
    bool ok = G.good({});
    long states = 0;
    for (auto &x : G.memo) states += x.size();
    printf("S=%d: %s, %ld states, %ld lost, %ld insertions\n", G.S,
           ok ? "always won" : "LOST", states, G.lost, G.inserts);
    return !ok;
  }
  if ((mode == "replay" || mode == "second") && argc >= 6) {
    int d = atoi(argv[2]), L = atoi(argv[3]), R = atoi(argv[4]);
    long trials = atol(argv[5]), slides = 0, longest = 0;
    unsigned long seed = argc > 6 ? atol(argv[6]) : 1;
    std::map<int, Game> games;
    vector<std::pair<Block, int>> blocks;
    if (mode == "second") {
      Game &G = games[d + 5];
      G.S = d + 5;
      CHECK(G.good({}));
      for (int f = max(4, (d + 1) / 2); 2 * f < 40; f++)
        for (auto &[W, ok] : std::unordered_map<Block, bool, Hash>(G.memo[f]))
          for (int r = 0; ok && r < f && r + f <= G.S; r++) {
            bool met = false;
            for (int p = r; p <= G.S; p += f) met |= (labels(W) & bit(p)) != 0;
            if (!met && G.insert(W, r + f, nullptr)) blocks.push_back({W, r});
          }
      printf("%zu blocks with a missed class\n", blocks.size());
    }
    for (long i = 0; i < trials; i++) {
      rng.seed(seed * 1000003 + i);
      Tree T;
      T.L = L, T.R = R, T.d = d, T.m = L + R + 2 + d;
      T.n = T.m + R, T.J = (d + 1) / 2;
      where = "trial " + std::to_string(i);
      if (mode == "second") {
        second(T, games[d + 5], blocks);
        continue;
      }
      while (!randomTree(T)) {}
      T.run(games);
      slides += T.slides, longest = max(longest, T.slides);
    }
    printf("d=%d L=%d R=%d m=%d: %ld trees", d, L, R, L + R + 2 + d, trials);
    if (slides) printf(", %ld slides, at most %ld", slides, longest);
    puts("");
    for (auto &[name, k] : count) printf("  %-40s %ld\n", name.c_str(), k);
    return 0;
  }
  puts("usage: game S | replay|second d L R TRIALS [SEED]");
  return 2;
}
