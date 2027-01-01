// Exchanging a leaf with a branch, for the graceful sliding conjecture.
// See workbook/graceful-sliding/unit-edge.md, "Exchanging a leaf with a branch".
//
// The edge of length d hangs the branch W, with top x, from the rest of the
// tree, and m is a leaf on length k outside W. The goal is a tree with m a leaf
// on length d. A clean exchange also keeps the edges in W and hangs W by length
// k at another label than m. Only the edges in W and those of lengths d and k
// move, so all other labels are merged into one vertex, written as 0 below.
//
//   check_exchange paths M s            run the proof of the path lemma on all
//                                       paths S hanging by an end, M a unit leaf
//   check_exchange randpaths SEED LO HI SECONDS          the same, random, M<=60
//   check_exchange stars M s            the star lemma on all stars S centered
//                                       at the top, M a unit leaf
//   check_exchange unit M s             two unit-edge swaps for S={x}
//   check_exchange split N [k]          run the recursion of the proof on all
//                                       branches W, making every move
//   check_exchange randsplit SEED LO HI SIZE SECONDS [k] the same, random
//   check_exchange search N [k]         search for the exchange from every W
//   check_exchange randsearch SEED LO HI SIZE SECONDS [k]
//   check_exchange clean N [k]          search for a clean exchange
//   check_exchange randclean SEED LO HI SIZE SECONDS [k]
//   check_exchange unitsearch N         the same with k=1 and with unit-edge
//                                       swaps as the only swaps
//   check_exchange randunitsearch SEED LO HI SIZE SECONDS
//   check_exchange generic N            run the proof for unblocked leaves
//   check_exchange randgeneric SEED LO HI SIZE SECONDS [k]
//   check_exchange short N [k]          run the proof for lengths that all labels
//                                       of W take; d is arbitrary
//   check_exchange randshort SEED LO HI SIZE SECONDS [k]
//   check_exchange examples             a stuck case where m cannot take a
//                                       length in W, one with no clean exchange
//   check_exchange first N              locks of the first kind: k=1, d=m, with
//                                       some length in W that m cannot take
//   check_exchange randfirst SEED LO HI SIZE SECONDS
//
// Always k is less than all lengths in W, and some label of W has a neighbor at
// distance k outside W and m. For "generic", k only has to be less than the
// lengths at the leaves of W, and for "short" it is arbitrary. Except for
// "first" and "examples", m can take every length in W.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Mask = uint64_t;
using Pos = map<int, int>;  // length -> lower end of its edge

static int N;
static map<int, long> moveCount;
static long stuckWhole;  // stuck branches that occur in a whole tree
static bool clean;       // search for clean exchanges only
static bool unitOnly;    // search with unit-edge swaps only
static bool generic;     // lengths in W may be less than k
static Mask inner;  // W and m; every other label belongs to the fixed part

static bool has(Mask a, int y) { return y >= 0 && y < 64 && (a >> y & 1); }
static bool inside(int y) { return 0 <= y && y <= N; }
static int root(int y) { return has(inner, y) ? y : 0; }

static void fail(const char* what) {
  printf("FAILED: %s (N=%d)\n", what, N);
  exit(1);
}

static bool isTree(const Pos& t) {
  int up[64];
  for (int y = 0; y <= N; y++) up[y] = y;
  auto find = [&](int y) {
    while (up[y] != y) y = up[y] = up[up[y]];
    return y;
  };
  for (auto [e, a] : t) {
    if (!inside(a) || !inside(a + e)) return false;
    int p = find(root(a)), q = find(root(a + e));
    if (p == q) return false;
    up[p] = q;
  }
  return (int)t.size() == __builtin_popcountll(inner);
}

static vector<int> lengthsAt(const Pos& t, int y) {
  vector<int> r;
  for (auto [e, a] : t)
    if (a == y || a + e == y) r.push_back(e);
  return r;
}

// The labels cut off from the fixed part when length e is deleted.
static Mask below(const Pos& t, int e) {
  Mask seen = 1;
  for (bool more = true; more;) {
    more = false;
    for (auto [f, a] : t) {
      if (f == e) continue;
      Mask u = Mask(1) << root(a), v = Mask(1) << root(a + f);
      if (((seen & u) != 0) != ((seen & v) != 0)) seen |= u | v, more = true;
    }
  }
  return inner & ~seen;
}

struct Run {
  Pos t;
  int moves = 0;
  void slide(int e, int a, int b) {
    if (abs(a - b) != e || !t.count(e)) fail("slide");
    if (t[e] == min(a, b)) return;
    t[e] = min(a, b);
    if (!isTree(t)) fail("slide leaves the trees");
    moves++;
  }
  // The leaves u, v trade their edges; u goes to a and v goes to b.
  void swap(int u, int a, int v, int b) {
    auto lu = lengthsAt(t, u), lv = lengthsAt(t, v);
    if (lu.size() != 1 || lv.size() != 1 || lu == lv) fail("swap of non-leaves");
    if (a == v || b == u) fail("swap joins the leaves");
    if (abs(u - a) != lv[0] || abs(v - b) != lu[0]) fail("swap lengths");
    t[lv[0]] = min(u, a);
    t[lu[0]] = min(v, b);
    if (!isTree(t)) fail("swap leaves the trees");
    if (lengthsAt(t, u).size() != 1 || lengthsAt(t, v).size() != 1)
      fail("swap makes non-leaves");
    moves++;
  }
};

// ---------------------------------------------------------------- path lemma

// M is a leaf on length h, w is a leaf on length i. Gives h to w at c and i to M.
static void exchangeStep(Run& r, int M, int w, int c) {
  int h = lengthsAt(r.t, M)[0], i = lengthsAt(r.t, w)[0];
  if (abs(w - c) != h) fail("contact");
  if (M + i <= N)
    r.swap(w, c, M, M + i);
  else if (M - i != w)
    r.swap(w, c, M, M - i);
  else
    r.slide(i, w, M), r.slide(h, w, c);
}

static int runPath(int M, const vector<int>& a) {
  Run r;
  int n = a.size();
  inner = Mask(1) << M;
  for (int y : a) inner |= Mask(1) << y;
  r.t[1] = M;
  r.t[M] = a[0];
  for (int c = 1; c < n; c++) r.t[abs(a[c] - a[c - 1])] = min(a[c], a[c - 1]);
  if (!isTree(r.t)) fail("start");
  auto len = [&](int c) { return abs(a[c] - a[c - 1]); };
  auto won = [&] {  // M in S: slide the edge of length M
    if (!has(below(r.t, M), M)) return false;
    r.slide(M, 0, M);
    return true;
  };
  if (has(inner, M - 1)) r.slide(1, M - 1, M);
  if (won()) return r.moves;
  // P = {a_0..a_c} is on the edge of length M; H = {a_(c+1)..} is on length 1.
  auto moveH = [&](int c) {  // move H away from a_c; true if this wins
    Mask H = 0;
    for (int j = c + 1; j < n; j++) H |= Mask(1) << a[j];
    if (!H || !(has(below(r.t, M), a[c + 1]))) return false;
    int q0 = -1, t0 = -1;
    for (int j = c + 1; j < n; j++)
      for (int t : {a[j] - 1, a[j] + 1})
        if (!has(H, t) && (q0 < 0 || !has(inner & ~(Mask(1) << M), t)))
          if (t != a[c]) q0 = a[j], t0 = t;
    if (q0 < 0) fail("H has no second neighbor");
    r.slide(1, q0, t0);
    if (t0 == M) {
      r.slide(len(c + 1), a[c], a[c + 1]);
      if (!has(below(r.t, M), M)) fail("H at M");
    }
    return won();
  };
  for (int c = n - 1; c >= 1; c--) {
    if (moveH(c)) return r.moves;
    int to;
    if (c == n - 1) {
      to = a[c] - 1;
      if (has(inner, to)) to = a[c] + 1;
      if (to == M) fail("M-1 in S");
    } else {
      to = a[c + 1];
    }
    exchangeStep(r, M, a[c], to);
    if (won()) return r.moves;
  }
  if (moveH(0)) return r.moves;
  r.swap(a[0], n > 1 ? a[1] : a[0] - 1, M, 0);
  if (r.t[M] != 0) fail("no spoke");
  return r.moves;
}

// legs: the leaves of the star, in order of increasing distance from x.
static int runStar(int M, int x, const vector<int>& legs) {
  Run r;
  inner = Mask(1) << M | Mask(1) << x;
  for (int y : legs) inner |= Mask(1) << y;
  r.t[1] = M;
  r.t[M] = x;
  for (int y : legs) r.t[abs(y - x)] = min(x, y);
  if (!isTree(r.t)) fail("start");
  auto won = [&] {
    if (!has(below(r.t, M), M)) return false;
    r.slide(M, 0, M);
    return true;
  };
  if (has(inner, M - 1)) r.slide(1, M - 1, M);
  if (won()) return r.moves;
  for (int y : legs) {
    int h = lengthsAt(r.t, M)[0], c = y < x ? y + h : y - h;
    if ((c - x) * (c - y) >= 0) fail("not between");
    if (has(below(r.t, M), c)) fail("lands in S");
    exchangeStep(r, M, y, c);
    if (won()) return r.moves;
    if (has(below(r.t, M), y)) fail("leaf stays in S");
  }
  r.swap(x, legs.empty() ? x - 1 : legs.back(), M, 0);
  return r.moves;
}

// S={x}, M on length k, b a unit leaf that takes length k at c.
static void runUnit(int M, int x, int k, int b, int c) {
  inner = Mask(1) << M | Mask(1) << x | Mask(1) << b;
  for (int b1 : {b - 1, b + 1})
    for (int c1 : {M - k, M + k}) {
      if (!inside(c1) || b1 == M || b1 == x || c1 == b || c1 == x) continue;
      Run r;
      r.t = {{1, min(b, b1)}, {k, min(M, c1)}, {M, x}};
      if (r.t.size() != 3 || !isTree(r.t)) fail("start");
      r.swap(b, c, M, M + 1);
      r.swap(x, x - 1, M, 0);
      moveCount[r.moves]++;
    }
}

// ------------------------------------------------------- the exchange statement

struct Case {
  int m, k, d, x;
  Mask W;
  Pos t;  // edges in W and the edge of length d
};
static long openCases, openBySize[20];
static long needed[4];  // cases by the strongest rule needed

static bool accepts(int y, int e) { return y - e >= 0 || y + e <= N; }

// A neighbor of y at distance e outside "avoid", or -1.
static int contact(int y, int e, Mask avoid) {
  for (int c : {y - e, y + e})
    if (inside(c) && !has(avoid, c)) return c;
  return -1;
}

static bool freeContact(Mask A, int e, Mask avoid, int& y, int& c) {
  for (y = 1; y < N; y++)
    if (has(A, y) && (c = contact(y, e, avoid)) >= 0) return true;
  return false;
}

// The recursion of the proof. A set S stands for a connected part of W that
// hangs by length D, while m is a leaf on length K. "plan" decides whether the
// rules move m to length D. If "weak" is false they also hang S, with its old
// edges, by length K at a label outside S and m. "perform" makes the moves.
struct Plan {
  int m, rules;     // rules: 0 splitting, 1 also leaf pairs, 2 also inner moves
  Pos tree;         // the edges in W
  map<array<long, 4>, bool> memo;

  Mask with(Mask S) const { return S | Mask(1) << m; }
  bool meets(Mask A, int e, Mask avoid) const {
    int y, c;
    return freeContact(A, e, avoid, y, c);
  }
  // The part of T[S] on the side of y after deleting the edge of length e.
  Mask side(Mask S, int e, int y) const {
    Mask seen = Mask(1) << y;
    for (bool more = true; more;) {
      more = false;
      for (auto [f, a] : tree) {
        if (f == e || !has(S, a) || !has(S, a + f)) continue;
        if (has(seen, a) != has(seen, a + f))
          seen |= Mask(1) << a | Mask(1) << (a + f), more = true;
      }
    }
    return seen;
  }
  // The leaves of T[S] with the lengths of their edges.
  vector<pair<int, int>> leaves(Mask S) const {
    vector<pair<int, int>> r;
    for (int y = 1; y < N; y++) {
      if (!has(S, y)) continue;
      int degree = 0, len = 0;
      for (auto [e, a] : tree)
        if (has(S, a) && has(S, a + e) && (a == y || a + e == y))
          degree++, len = e;
      if (degree == 1) r.push_back({y, len});
    }
    return r;
  }

  // Tries all rules. With r == nullptr it only decides.
  bool apply(Mask S, int K, int D, bool weak, Run* r) {
    int y, c;
    if (!meets(S, K, with(S)) || !meets(S, D, with(S))) return false;
    // Three slides: one of the neighbors of m is in S, the other is not.
    for (int first : {K, D}) {
      int second = first == K ? D : K;
      int w = contact(m, first, ~S), g = contact(m, second, S);
      if (w < 0 || g < 0) continue;
      if (!r) return true;
      r->slide(K, m, first == K ? w : g);
      r->slide(D, m, first == K ? g : w);
      freeContact(S, K, with(S), y, c);
      r->slide(K, y, c);
      return true;
    }
    if (__builtin_popcountll(S) == 1) {
      if (!r) return true;
      freeContact(S, K, with(S), y, c);
      int g = contact(m, D, with(S));
      if (g >= 0)
        r->swap(y, c, m, g);
      else  // y is the only neighbor of m at distance D
        r->slide(D, y, m), r->slide(K, y, c);
      return true;
    }
    for (auto [e, a] : tree) {
      if (!has(S, a) || !has(S, a + e)) continue;
      for (int end : {a, a + e}) {
        Mask B = side(S, e, end), A = S & ~B;
        if (!meets(A, D, with(S))) continue;
        if (meets(B, K, with(S)) && can(A, e, D, weak) && can(B, K, e, false)) {
          if (!r) return true;
          freeContact(A, D, with(S), y, c);
          r->slide(D, y, c);
          apply(B, K, e, false, r);
          freeContact(B, K, with(S), y, c);
          r->slide(K, y, c);
          perform(A, e, D, weak, r);
          if (!weak) r->slide(e, a, a + e);
          return true;
        }
        if (meets(B, e, with(S)) && (weak || meets(A, K, with(S))) &&
            can(A, K, D, weak)) {
          if (!r) return true;
          freeContact(A, D, with(S), y, c);
          r->slide(D, y, c);
          freeContact(B, e, with(S), y, c);
          r->slide(e, y, c);
          perform(A, K, D, weak, r);
          if (weak) return true;
          freeContact(A, K, with(S), y, c);
          r->slide(K, y, c);
          r->slide(e, a, a + e);
          return true;
        }
      }
    }
    auto ends = leaves(S);
    if (rules >= 1)
      for (auto [u, eu] : ends)
        for (auto [v, ev] : ends) {
          Mask pair = Mask(1) << u | Mask(1) << v, A = S & ~pair;
          if (u >= v || eu == ev || !meets(A, D, with(S))) continue;
          int cu = contact(u, ev, with(S)), cv = contact(v, eu, with(S));
          int mk = contact(m, K, pair), md = contact(m, D, pair);
          if (cu < 0 || cv < 0 || mk < 0) continue;
          if (!weak && (md < 0 || !meets(A, K, with(S)))) continue;
          if (!can(A, K, D, weak)) continue;
          if (!r) return true;
          int pu = tree[eu] == u ? u + eu : u - eu;
          int pv = tree[ev] == v ? v + ev : v - ev;
          freeContact(A, D, with(S), y, c);
          r->slide(D, y, c);
          r->slide(K, m, mk);
          r->swap(u, cu, v, cv);
          perform(A, K, D, weak, r);
          if (weak) return true;
          freeContact(A, K, with(S), y, c);
          r->slide(K, y, c);
          r->slide(D, m, md);
          r->swap(u, pu, v, pv);
          return true;
        }
    if (rules >= 2 && weak)
      for (auto [w, ew] : ends)
        for (int t : {w - K, w + K}) {
          Mask rest = S & ~(Mask(1) << w);
          if (!has(rest, t)) continue;
          for (auto [e, a] : tree) {
            if (!has(rest, a) || !has(rest, a + e)) continue;
            Mask B = side(rest, e, t), A = rest & ~B;
            int o = contact(w, e, with(S));
            if (o < 0 || !meets(A, D, with(S)) || !can(A, ew, D, true)) continue;
            if (!r) return true;
            freeContact(A, D, with(S), y, c);
            r->slide(D, y, c);
            leafStep(*r, w, ew, K, t);
            r->slide(e, w, o);
            perform(A, ew, D, true, r);
            return true;
          }
        }
    return false;
  }
  // Hangs the leaf w of T[S] by length K from t and puts m on the length ew.
  void leafStep(Run& r, int w, int ew, int K, int t) {
    int g = contact(m, ew, Mask(1) << w), mk = contact(m, K, Mask(1) << w);
    if (mk >= 0) r.slide(K, m, mk);
    if (mk < 0)  // m hangs from w
      r.slide(ew, m, g), r.slide(K, w, t);
    else if (g >= 0)
      r.swap(w, t, m, g);
    else
      r.slide(ew, w, m), r.slide(K, w, t);
  }
  bool can(Mask S, int K, int D, bool weak) {
    array<long, 4> key{long(S), K, D, weak};
    auto it = memo.find(key);
    if (it != memo.end()) return it->second;
    bool ok = (weak && can(S, K, D, false)) || apply(S, K, D, weak, nullptr);
    return memo[key] = ok;
  }
  void perform(Mask S, int K, int D, bool weak, Run* r) {
    if (weak && can(S, K, D, false)) weak = false;
    if (!apply(S, K, D, weak, r)) fail("no rule applies");
    auto at = lengthsAt(r->t, m);
    if (at.size() != 1 || at[0] != D) fail("m is not on the new length");
    if (weak) return;
    for (auto [e, a] : tree)
      if (has(S, a) && has(S, a + e) && r->t[e] != a) fail("S has changed");
    int a = r->t[K];
    if (has(S, a) == has(S, a + K) || a == m || a + K == m) fail("S by K");
  }
};

// The proof when every label of W and m takes k and all lengths in W. Here S and
// T are a part of W and its tree. They hang by length D, and m is on length K.
struct Short {
  int m;
  Run& r;
  bool swingFirst;  // try the rarer rules before "leave"
  long used[5] = {};  // three slides, one label, split, leave, swing

  Mask with(Mask S) const { return S | Mask(1) << m; }
  int out(int y, int e, Mask S) const { return contact(y, e, with(S)); }
  Mask contacts(Mask S, int e) const {
    Mask found = 0;
    for (int y = 1; y < N; y++)
      if (has(S, y) && out(y, e, S) >= 0) found |= Mask(1) << y;
    return found;
  }
  static int lowest(Mask A) { return __builtin_ctzll(A); }
  void hang(Mask A, int e, Mask S) {  // slide e to a contact of A outside S, m
    int y = lowest(contacts(S, e) & A);
    r.slide(e, y, out(y, e, S));
  }
  static Mask side(const Pos& T, int e, int y) {
    return Plan{0, 0, T, {}}.side(~Mask(0), e, y);
  }
  static Pos part(const Pos& T, Mask A) {
    Pos t;
    for (auto [e, a] : T)
      if (has(A, a) && has(A, a + e)) t[e] = a;
    return t;
  }
  // Whether some label of B has a neighbor at distance e in A.
  static bool touch(Mask B, int e, Mask A) { return (B << e | B >> e) & A; }

  bool basic(Mask S, int K, int D) {  // three slides, or a single label
    for (int first : {K, D}) {
      int second = first == K ? D : K;
      int w = contact(m, first, ~S), g = contact(m, second, S);
      if (w < 0 || g < 0) continue;
      r.slide(K, m, first == K ? w : g);
      r.slide(D, m, first == K ? g : w);
      hang(S, K, S);
      used[0]++;
      return true;
    }
    if (S & (S - 1)) return false;
    int x = lowest(S), g = contact(m, D, S), o = out(x, K, S);
    if (g >= 0)
      r.swap(x, o, m, g);
    else
      r.slide(D, x, m), r.slide(K, x, o);
    used[1]++;
    return true;
  }
  // An edge {a,a+e} of T on the path from y to g, as a pair of sides.
  static pair<int, Mask> between(const Pos& T, int y, int g) {
    for (auto [e, a] : T) {
      Mask B = side(T, e, y);
      if (!has(B, g)) return {e, B};
    }
    fail("no edge between the contacts");
    return {};
  }
  // Exchanges m and S when K and D have contacts at y and g, in this order.
  void split(Mask S, const Pos& T, int K, int D, int y, int g, bool weak) {
    auto [e, B] = between(T, y, g);
    Mask A = S & ~B;
    B &= S;
    r.slide(D, g, out(g, D, S));
    full(B, part(T, B), K, e);
    r.slide(K, y, out(y, K, S));
    if (weak) return arbitrary(A, part(T, A), e, D);
    full(A, part(T, A), e, D);
    r.slide(e, T.at(e), T.at(e) + e);
  }
  void check(Mask S, const Pos& T, int K, int D, bool weak) {
    if (lengthsAt(r.t, m) != vector<int>{K}) fail("m is not on length K");
    for (auto [e, a] : T)
      if (r.t.at(e) != a) fail("the tree on S");
    if ((int)T.size() != __builtin_popcountll(S) - 1) fail("the size of T");
    if (has(S, r.t.at(D)) == has(S, r.t.at(D) + D)) fail("S does not hang by D");
    auto all = T;
    all[K];
    if (!weak) all[D];
    for (int y = 1; y < N; y++)
      for (auto [e, a] : all)
        if (has(with(S), y) && !accepts(y, e)) fail("a length is not taken");
    if (!contacts(S, K) || !contacts(S, D)) fail("no contact");
  }
  // A clean exchange. All labels also take D.
  void full(Mask S, Pos T, int K, int D) {
    check(S, T, K, D, false);
    clean_(S, T, K, D);
    check(S, T, D, K, false);
  }
  void clean_(Mask S, const Pos& T, int K, int D) {
    if (basic(S, K, D)) return;
    Mask ck = contacts(S, K), cd = contacts(S, D);
    if (ck != cd || (ck & (ck - 1))) {
      int y = lowest(ck), g = lowest(cd);
      if (y == g && (cd & (cd - 1))) g = lowest(cd & (cd - 1));
      if (y == g) y = lowest(ck & (ck - 1));
      used[2]++;
      return split(S, T, K, D, y, g, false);
    }
    int f = lowest(ck), fk = out(f, K, S), fd = out(f, D, S);
    r.slide(D, f, fd);
    for (int pass = 0; pass < 2; pass++)
      if ((pass == 0) != swingFirst ? leave(S, T, K, D, f, fk)
                                    : swing(S, T, K, D, f, fk))
        return;
    fail("no rule for a clean exchange");
  }
  // B leaves S by length e and returns.
  bool leave(Mask S, const Pos& T, int K, int D, int f, int fk) {
    for (auto [e, a] : T) {
      Mask A = side(T, e, f) & S, B = S & ~A;
      if (!(contacts(S, e) & B)) continue;
      used[3]++;
      hang(B, e, S);
      full(A, part(T, A), K, D);
      r.slide(K, f, fk);
      r.slide(e, a, a + e);
      return true;
    }
    return false;
  }
  // B hangs from A by length K, then by D. Meanwhile A hangs by length e.
  bool swing(Mask S, const Pos& T, int K, int D, int f, int fk) {
    for (auto [e, a] : T) {
      Mask A = side(T, e, f) & S, B = S & ~A;
      Mask c = contacts(S, e) & A & ~(Mask(1) << f);
      if (!c || !touch(B, K, A) || !touch(B, D, A)) continue;
      used[4]++;
      int x = lowest(c);
      Pos TB = part(T, B);
      auto join = [&](int L) {  // T with length L in place of e
        for (int y = 1; y < N; y++)
          for (int z : {y - L, y + L})
            if (has(B, y) && has(A, z)) {
              r.slide(L, y, z);
              Pos t = T;
              t.erase(e);
              t[L] = min(y, z);
              return t;
            }
        fail("B does not touch A");
        return T;
      };
      full(B, TB, K, e);
      Pos T1 = join(K);
      split(S, T1, e, D, x, f, false);
      r.slide(e, x, out(x, e, S));
      full(B, TB, D, K);
      Pos T2 = join(D);
      split(S, T2, K, e, f, x, false);
      r.slide(K, f, fk);
      full(B, TB, e, D);
      r.slide(e, a, a + e);
      return true;
    }
    return false;
  }
  // Only m has to take D, and the edges in S may change.
  void arbitrary(Mask S, Pos T, int K, int D) {
    check(S, T, K, D, true);
    if (basic(S, K, D)) return;
    Mask ck = contacts(S, K), cd = contacts(S, D);
    if (ck != cd || (ck & (ck - 1))) {
      int g = lowest(cd), y = lowest(ck);
      if (y == g) (ck & (ck - 1)) ? y = lowest(ck & (ck - 1))
                                  : g = lowest(cd & (cd - 1));
      used[2]++;
      return split(S, T, K, D, y, g, true);
    }
    int g = lowest(cd);
    r.slide(D, g, out(g, D, S));
    for (int pass = 0; pass < 2; pass++)
      if ((pass == 0) != swingFirst ? leaveOnly(S, T, K, D, g)
                                    : swingOnly(S, T, K, D, g))
        return;
    fail("no rule for an arbitrary length d");
  }
  bool leaveOnly(Mask S, const Pos& T, int K, int D, int g) {
    for (auto [e, a] : T) {
      Mask A = side(T, e, g) & S, B = S & ~A;
      if (!(contacts(S, e) & B)) continue;
      used[3]++;
      hang(B, e, S);
      arbitrary(A, part(T, A), K, D);
      return true;
    }
    return false;
  }
  bool swingOnly(Mask S, const Pos& T, int K, int D, int g) {
    Mask ck = Mask(1) << g;
    for (auto [e, a] : T) {
      Mask A = side(T, e, g) & S, B = S & ~A, c = contacts(S, e);
      if (!touch(B, K, A) || !(c & ~ck)) continue;
      used[4]++;
      full(B, part(T, B), K, e);
      Pos T1 = T;
      T1.erase(e);
      for (int y = 1; y < N && !T1.count(K); y++)
        for (int b : {y - K, y + K})
          if (has(B, y) && has(A, b) && !T1.count(K))
            r.slide(K, y, b), T1[K] = min(y, b);
      split(S, T1, e, D, lowest(c & ~ck), g, true);
      return true;
    }
    return false;
  }
};

// Starts with m on length k, at a label outside W if possible.
static bool start(const Case& c, Run& r) {
  inner = c.W | Mask(1) << c.m;
  r.t = c.t;
  int a = contact(c.m, c.k, inner);
  if (a < 0) a = contact(c.m, c.k, Mask(1) << c.m);
  if (a < 0) return false;
  r.t[c.k] = min(a, c.m);
  if (!isTree(r.t)) fail("start");
  return true;
}

static bool reached(const Case& c, const Pos& t) {
  auto at = lengthsAt(t, c.m);
  if (at.size() != 1 || at[0] != c.d) return false;
  if (!clean) return true;
  for (auto [e, a] : c.t)
    if (e != c.d && t.at(e) != a) return false;
  return !has(c.W, t.at(c.k)) || !has(c.W, t.at(c.k) + c.k);
}

static long stuck;
static bool firstKind;  // k=1, d=m and m cannot take all lengths in W

static void splitCase(const Case& c) {
  Run r;
  if (!start(c, r)) return;
  Plan plan{c.m, 0, c.t, {}};
  plan.tree.erase(c.d);
  bool weak = false, ok = false;
  for (int level = 0; level < 3 && !ok; level++) {
    plan.rules = level, weak = level == 2;
    plan.memo.clear();
    ok = plan.can(c.W, c.k, c.d, weak);
    if (ok) needed[level]++;
  }
  if (!ok) {
    openCases++;
    openBySize[__builtin_popcountll(c.W)]++;
    return;
  }
  plan.perform(c.W, c.k, c.d, weak, &r);
  clean = !weak;
  if (!reached(c, r.t)) fail("goal");
  moveCount[r.moves]++;
}

// The proof for unblocked leaves: leaves w of W leave one after another, each by
// a swap with m, and slides restore the edges in W.
static long blocked;
static void genericCase(const Case& c) {
  Pos tree = c.t;
  tree.erase(c.d);
  Plan plan{c.m, 0, tree, {}};
  auto leafEdges = [&](Mask S) {
    auto r = plan.leaves(S);
    erase_if(r, [&](auto p) { return p.first == c.x; });
    return r;
  };
  bool ok = true;
  for (auto [y, e] : leafEdges(c.W)) ok = ok && c.k < e;
  Mask all = c.W | Mask(1) << c.m;
  for (int a = 1; a < N && ok; a++)
    for (int b = a + 1; b < N; b++) {
      if (!has(all, a) || !has(all, b)) continue;
      auto it = tree.find(b - a);
      if (b - a == c.k || (it != tree.end() && it->second != a)) ok = false;
    }
  if (!ok) {
    blocked++;
    return;
  }
  Run r;
  if (!start(c, r)) fail("generic start");
  Mask S = c.W;
  int K = c.k;
  vector<int> order;  // the lengths at the labels in the order they leave
  auto parent = [&](int y, int e) { return tree[e] == y ? y + e : y - e; };
  while (__builtin_popcountll(S) > 1) {
    auto ends = leafEdges(S);
    auto [y, e] = *min_element(ends.begin(), ends.end(), [](auto a, auto b) {
      return a.second < b.second;
    });
    if (e <= K) fail("K is not less than the lengths at the leaves");
    // The chain of labels that become leaves, up to its least length.
    vector<pair<int, int>> chain{{y, e}};
    Mask rest = S & ~(Mask(1) << y);
    for (int p = parent(y, e); p != c.x; p = parent(p, chain.back().second)) {
      auto now = plan.leaves(rest);
      auto it = find_if(now.begin(), now.end(),
                        [&](auto q) { return q.first == p; });
      if (it == now.end()) break;
      chain.push_back(*it);
      rest &= ~(Mask(1) << p);
    }
    int last = 0;
    for (int i = 0; i < (int)chain.size(); i++)
      if (chain[i].second < chain[last].second) last = i;
    for (int i = 0; i <= last; i++) {
      auto [w, f] = chain[i];
      int to = i ? chain[i - 1].first : w < parent(w, f) ? w + K : w - K;
      if (has(S | Mask(1) << c.m, to)) fail("a leaf is blocked");
      int g = contact(c.m, f, S);
      if (g < 0) fail("m has no neighbor outside S");
      r.swap(w, to, c.m, g);
      S &= ~(Mask(1) << w);
      order.push_back(f);
      K = f;
    }
  }
  int to = contact(c.x, K, S | Mask(1) << c.m), g = contact(c.m, c.d, S);
  if (to < 0) fail("x has no neighbor");
  if (g >= 0)
    r.swap(c.x, to, c.m, g);
  else
    r.slide(c.d, c.x, c.m), r.slide(K, c.x, to);
  for (int i = (int)order.size() - 1; i >= 0; i--)
    r.slide(order[i], tree[order[i]], tree[order[i]] + order[i]);
  clean = true;
  if (!reached(c, r.t)) fail("generic goal");
  if (r.moves > 2 * __builtin_popcountll(c.W)) fail("too many moves");
  moveCount[r.moves]++;
}

static long shortUsed[5], notShort;
static void shortCase(const Case& c) {
  Run r;
  Pos tree = c.t;
  tree.erase(c.d);
  bool ok = true, all = true;
  for (int y = 1; y < N; y++) {
    if (!has(c.W, y)) continue;
    ok = ok && accepts(y, c.k), all = all && accepts(y, c.d);
    for (auto [e, a] : tree) ok = ok && accepts(y, e);
  }
  if (!ok || !start(c, r)) {
    notShort++;
    return;
  }
  static bool turn = false;
  Short proof{c.m, r, turn = !turn};
  if (all)
    proof.full(c.W, tree, c.k, c.d);
  else
    proof.arbitrary(c.W, tree, c.k, c.d);
  clean = all;
  if (!reached(c, r.t)) fail("short goal");
  for (int i = 0; i < 5; i++) shortUsed[i] += proof.used[i];
  moveCount[r.moves]++;
}

// Whether the lengths missing from t fit on the labels outside W and m.
static bool extends(const Pos& t, int k, int e, vector<int> up) {
  while (e > 0 && (t.count(e) || e == k)) e--;
  if (e == 0) return true;
  auto find = [&](int y) {
    while (up[y] != y) y = up[y];
    return y;
  };
  for (int a = 0; a + e <= N; a++) {
    if (has(inner, a) || has(inner, a + e)) continue;
    int p = find(a), q = find(a + e);
    if (p == q) continue;
    auto next = up;
    next[p] = q;
    if (extends(t, k, e - 1, next)) return true;
  }
  return false;
}

static void searchCase(const Case& c) {
  Run r;
  if (!start(c, r)) return;
  set<Pos> seen{r.t};
  vector<Pos> now{r.t}, next;
  for (int dist = 0; !now.empty(); dist++) {
    for (auto& t : now)
      if (reached(c, t)) {
        moveCount[dist]++;
        return;
      }
    next.clear();
    auto add = [&](const Pos& t) {
      if (isTree(t) && seen.insert(t).second) next.push_back(t);
    };
    for (auto& t : now) {
      for (auto [e, a] : t)
        for (int b = 0; b + e <= N; b++)
          if (b != a && (root(b) || root(b + e))) {
            Pos u = t;
            u[e] = b;
            add(u);
          }
      vector<pair<int, int>> leaves;
      for (int y = 1; y < N; y++)
        if (has(inner, y)) {
          auto at = lengthsAt(t, y);
          if (at.size() == 1) leaves.push_back({y, at[0]});
        }
      for (auto [u, eu] : leaves)
        for (auto [v, ev] : leaves)
          if (u < v && eu != ev && (!unitOnly || eu == 1 || ev == 1))
            for (int a : {u - ev, u + ev})
              for (int b : {v - eu, v + eu})
                if (inside(a) && inside(b) && a != v && b != u) {
                  Pos w = t;
                  w[ev] = min(u, a);
                  w[eu] = min(v, b);
                  add(w);
                }
    }
    now.swap(next);
  }
  stuck++;
  vector<int> up(N + 1);
  for (int y = 0; y <= N; y++) up[y] = y;
  if (!extends(c.t, c.k, N, up)) return;
  if (++stuckWhole > 20) return;
  printf("STUCK N=%d m=%d k=%d d=%d x=%d:", N, c.m, c.k, c.d, c.x);
  for (auto [e, a] : c.t) printf(" {%d,%d}", a, a + e);
  puts("");
}

static bool valid(const Case& c) {
  if (!accepts(c.m, c.d) || !accepts(c.m, c.k) || c.k == c.d) return false;
  bool all = true;
  for (auto [e, a] : c.t) {
    if (e != c.d && (generic ? e == c.k : e <= c.k)) return false;
    all = all && accepts(c.m, e);
  }
  if (firstKind ? all || c.k != 1 || c.d != c.m : !all) return false;
  int y, o;
  return freeContact(c.W, c.k, c.W | Mask(1) << c.m, y, o);
}

// All (m,k,d) for a branch W with top x.
template <class F>
static void allCases(int x, Mask W, const Pos& t, int onlyK, F f) {
  for (int m = 1; m < N; m++)
    for (int k = 1; k <= N; k++)
      for (int d = 1; d <= N; d++) {
        if (has(W, m) || (onlyK && k != onlyK) || t.count(d)) continue;
        int r = contact(x, d, W | Mask(1) << m);
        if (r < 0) continue;
        Case c{m, k, d, x, W, t};
        c.t[d] = min(x, r);
        if (valid(c)) f(c);
      }
}

template <class F>
static void allBranches(int onlyK, F f) {
  for (int x = 1; x < N; x++) {
    set<Pos> layer{Pos()};
    while (!layer.empty()) {
      set<Pos> next;
      for (auto& t : layer) {
        Mask W = Mask(1) << x;
        for (auto [e, a] : t) W |= Mask(1) << a | Mask(1) << (a + e);
        allCases(x, W, t, onlyK, f);
        for (int p = 1; p < N; p++)
          for (int y = 1; y < N; y++)
            if (has(W, p) && !has(W, y) && !t.count(abs(p - y))) {
              Pos u = t;
              u[abs(p - y)] = min(p, y);
              next.insert(u);
            }
      }
      layer.swap(next);
    }
  }
}

template <class F>
static void randomCase(mt19937& rng, int lo, int hi, int size, int onlyK, F f) {
  N = lo + rng() % (hi - lo + 1);
  Case c;
  c.x = 1 + rng() % (N - 1);
  c.m = 1 + rng() % (N - 1);
  c.k = onlyK ? onlyK : 1 + rng() % (N / 2);
  if (c.m == c.x) return;
  vector<int> w{c.x};
  c.W = Mask(1) << c.x;
  int n = 1 + rng() % size;
  bool close = rng() % 2;  // prefer labels at distance k from W
  for (int tries = 0; tries < 80 && (int)w.size() < n; tries++) {
    int p = w[rng() % w.size()], y = 1 + rng() % (N - 1);
    if (close && rng() % 3)
      y = w[rng() % w.size()] + (rng() % 2 ? c.k : -c.k);
    int e = abs(y - p);
    if (y < 1 || y >= N || y == c.m || has(c.W, y) || c.t.count(e) ||
        (generic ? e == c.k : e <= c.k))
      continue;
    c.t[e] = min(y, p);
    c.W |= Mask(1) << y;
    w.push_back(y);
  }
  c.d = firstKind ? c.m : 1 + rng() % N;
  if (c.t.count(c.d)) return;
  int r = contact(c.x, c.d, c.W | Mask(1) << c.m);
  if (r < 0) return;
  c.t[c.d] = min(c.x, r);
  if (valid(c)) f(c);
}

// W is x and labels from full residue classes modulo k. Here it happens more often
// that k and d only join x to labels outside W and m.
template <class F>
static void residueCase(mt19937& rng, int lo, int hi, int size, F f) {
  N = lo + rng() % (hi - lo + 1);
  Case c;
  c.k = 2 + rng() % (N / 2);
  c.x = 1 + rng() % (N - 1);
  c.d = rng() % 2 ? c.k * (1 + rng() % (N / c.k)) : 1 + rng() % N;
  vector<int> w, rest;
  Mask P = 0;
  for (int i = 1 + rng() % 3; i > 0; i--) {
    int b = 1 + rng() % (c.k - 1);
    if (b == c.x % c.k || b == N % c.k || has(P, b)) continue;
    for (int y = b; y < N; y += c.k) P |= Mask(1) << y, rest.push_back(y);
  }
  if (rest.empty() || (int)rest.size() > size) return;
  shuffle(rest.begin(), rest.end(), rng);
  c.m = 1 + rng() % (N - 1);
  if (rng() % 2) c.m = rest.back();
  if (c.m == c.x) return;
  if (has(P, c.m)) rest.erase(find(rest.begin(), rest.end(), c.m));
  w.push_back(c.x);
  for (int tries = 0; tries < 60 && !rest.empty(); tries++) {
    int y = rest[rng() % rest.size()], p = w[rng() % w.size()], e = abs(y - p);
    if (e == c.k || e == c.d || c.t.count(e)) continue;
    c.t[e] = min(y, p);
    w.push_back(y);
    rest.erase(find(rest.begin(), rest.end(), y));
  }
  if (!rest.empty() || w.size() < 2) return;
  c.W = 0;
  for (int y : w) c.W |= Mask(1) << y;
  int r = contact(c.x, c.d, c.W | Mask(1) << c.m);
  if (r < 0) return;
  c.t[c.d] = min(c.x, r);
  if (valid(c)) f(c);
}

static void report() {
  long total = 0;
  for (auto [moves, count] : moveCount) total += count;
  printf("  finished: %ld, by moves:", total);
  for (auto [moves, count] : moveCount) printf(" %d:%ld", moves, count);
  puts("");
}

int main(int argc, char** argv) {
  string mode = argc > 1 ? argv[1] : "";
  auto arg = [&](int i) { return argc > i ? atoi(argv[i]) : 0; };
  auto begin = chrono::steady_clock::now();
  auto within = [&](double seconds) {
    return chrono::duration<double>(chrono::steady_clock::now() - begin)
               .count() < seconds;
  };
  if (mode == "first" || mode == "randfirst") {
    firstKind = true;
    mode = mode == "first" ? "search" : "randsearch";
  }
  if (mode == "clean" || mode == "randclean") {
    clean = true;
    mode = mode == "clean" ? "search" : "randsearch";
  }
  if (mode == "unitsearch" || mode == "randunitsearch") {
    unitOnly = true;
    mode = mode == "unitsearch" ? "search" : "randsearch";
  }
  bool isShort = mode == "short" || mode == "randshort";
  generic = mode == "generic" || mode == "randgeneric" || isShort;
  bool random = mode.starts_with("rand");
  int onlyK = firstKind || unitOnly ? 1 : arg(random ? 7 : 3);
  if (mode == "paths") {
    int M = arg(2), s = arg(3);
    N = M + s;
    int excess = -99;
    vector<int> a;
    Mask used = 0, lengths = 2;
    auto grow = [&](auto&& self) -> void {
      int moves = runPath(M, a);
      moveCount[moves]++;
      excess = max(excess, moves - 3 * (int)a.size());
      for (int y = 1; y < M; y++) {
        int e = abs(y - a.back());
        if (has(used, y) || has(lengths, e)) continue;
        used ^= Mask(1) << y, lengths ^= Mask(1) << e, a.push_back(y);
        self(self);
        used ^= Mask(1) << y, lengths ^= Mask(1) << e, a.pop_back();
      }
    };
    for (int x = 1; x <= min(s, M - 1); x++) {
      a = {x};
      used = Mask(1) << x;
      grow(grow);
    }
    printf("paths M=%d s=%d, max(moves-3|S|) = %d\n", M, s, excess);
    report();
  } else if (mode == "stars") {
    int M = arg(2), s = arg(3);
    N = M + s;
    int excess = -99;
    for (int x = 1; x <= min(s, M - 1); x++) {
      // Choose at most one leg of each length 2, 3, ..., M-1.
      vector<int> legs;
      auto grow = [&](auto&& self, int e) -> void {
        if (e >= M) {
          int moves = runStar(M, x, legs);
          moveCount[moves]++;
          excess = max(excess, moves - 2 * (int)(legs.size() + 1));
          return;
        }
        self(self, e + 1);
        for (int y : {x - e, x + e})
          if (1 <= y && y < M) {
            legs.push_back(y);
            self(self, e + 1);
            legs.pop_back();
          }
      };
      grow(grow, 2);
    }
    printf("stars M=%d s=%d, max(moves-2|S|) = %d\n", M, s, excess);
    report();
  } else if (mode == "unit") {
    int M = arg(2), s = arg(3);
    N = M + s;
    for (int x = 1; x <= min(s, M - 1); x++)
      for (int k = 2; k < M; k++)
        for (int b = 1; b < M; b++)
          for (int c : {b - k, b + k})
            if (b != x && inside(c) && c != x && c != M) runUnit(M, x, k, b, c);
    printf("unit-edge swaps M=%d s=%d\n", M, s);
    report();
  } else if (mode == "examples") {
    N = 13;
    searchCase({8, 1, 4, 11, Mask(1) << 1 | Mask(1) << 11, {{4, 7}, {10, 1}}});
    Case c{11, 5, 11, 2, 0, {{7, 2}, {8, 4}, {10, 2}, {11, 2}}};
    for (int y : {2, 4, 9, 12}) c.W |= Mask(1) << y;
    searchCase(c);
    clean = true;
    searchCase(c);
  } else if (mode == "randpaths") {
    mt19937 rng(arg(2));
    int excess = -99;
    while (within(arg(5))) {
      int M = arg(3) + rng() % (arg(4) - arg(3) + 1);
      int s = 1 + rng() % min(M - 1, 62 - M);
      N = M + s;
      vector<int> a{1 + int(rng() % s)};
      Mask used = Mask(1) << a[0], lengths = 2;
      int n = 1 + rng() % (M - 1);
      for (int tries = 0; tries < 200 && (int)a.size() < n; tries++) {
        int y = 1 + rng() % (M - 1), e = abs(y - a.back());
        if (rng() % 2) y = a[rng() % a.size()] + (rng() % 2 ? 1 : -1);
        e = abs(y - a.back());
        if (y < 1 || y >= M || has(used, y) || has(lengths, e)) continue;
        used |= Mask(1) << y, lengths |= Mask(1) << e, a.push_back(y);
      }
      int moves = runPath(M, a);
      moveCount[moves]++;
      excess = max(excess, moves - 3 * (int)a.size());
    }
    printf("random paths M=%d..%d, max(moves-3|S|) = %d\n", arg(3), arg(4),
           excess);
    report();
  } else if (mode == "split" || mode == "search") {
    N = arg(2);
    allBranches(onlyK, mode == "split" ? splitCase : searchCase);
  } else if (mode == "generic") {
    N = arg(2);
    allBranches(onlyK, genericCase);
  } else if (mode == "short") {
    N = arg(2);
    allBranches(onlyK, shortCase);
  } else if (mode == "randshort") {
    mt19937 rng(arg(2));
    while (within(arg(6)))
      if (rng() % 2 || onlyK)
        randomCase(rng, arg(3), arg(4), arg(5), onlyK, shortCase);
      else
        residueCase(rng, arg(3), arg(4), arg(5), shortCase);
  } else if (mode == "randgeneric") {
    mt19937 rng(arg(2));
    while (within(arg(6)))
      randomCase(rng, arg(3), arg(4), arg(5), onlyK, genericCase);
  } else if (mode == "randsplit" || mode == "randsearch") {
    mt19937 rng(arg(2));
    while (within(arg(6)))
      randomCase(rng, arg(3), arg(4), arg(5), onlyK,
                 mode == "randsplit" ? splitCase : searchCase);
  } else {
    puts("see the comment at the top for the modes");
    return 1;
  }
  if (mode == "split" || mode == "randsplit") {
    printf("%s N=%d: splitting %ld, leaf pairs %ld, inner moves %ld, open %ld, "
           "open by size:",
           mode.c_str(), N, needed[0], needed[1], needed[2], openCases);
    for (int n = 2; n < 20; n++) printf(" %ld", openBySize[n]);
    puts("");
    report();
  }
  if (isShort) {
    printf("%s N=%d: outside the hypotheses %ld; rules: three slides %ld, one "
           "label %ld, split %ld, leave %ld, swing %ld\n",
           mode.c_str(), N, notShort, shortUsed[0], shortUsed[1], shortUsed[2],
           shortUsed[3], shortUsed[4]);
    report();
  } else if (generic) {
    printf("%s N=%d: outside the hypotheses %ld\n", mode.c_str(), N, blocked);
    report();
  }
  if (mode == "search" || mode == "randsearch") {
    printf("%s N=%d: stuck %ld, in a whole tree %ld\n", mode.c_str(), N, stuck,
           stuckWhole);
    report();
  }
}
