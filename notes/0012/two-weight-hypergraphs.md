---
date: 2026-12-21
pdf: true
abstract: >-
  Kalkowski, Karoński, and Pfender conjectured that for all sufficiently large
  $r$, every finite twin-free $r$-uniform hypergraph admits a weak edge
  weighting from $\{1, 2\}$, meaning that no edge is monochromatic in the vertex
  sums of incident edge labels. We prove this conjecture in two regimes. First,
  under bounded maximum vertex degree $d \ge 2$, even arbitrary two-element real
  lists per edge suffice whenever
  $d - 1 \le r / (20 \lceil 3\log_2 r \rceil^2)$, as well as under an explicit
  rank bound from the symmetric Lovász local lemma. Second, with no bound on
  vertex degrees, a weak weighting from $\{1, 2\}$ exists for all sufficiently
  large $r$ whenever distinct edges intersect in at most $1 + (r - 2) / 4096$
  vertices; for linear hypergraphs, $r \ge 256$ suffices explicitly even when
  twins are allowed, provided no edge is isolated. The bounded-degree argument
  combines incidence-matrix rank with iterative deletion of low-weight columns,
  while the small-intersection proof reserves disjointly isolated private labels
  and proves a simultaneous conditional probability bound by induction on
  constraint counts and minimum degrees.
---

# Two-Weight Weak Weightings for Twin-Free Hypergraphs

- [Introduction](#introduction)
- [Proof sketch](#proof-sketch)
- [Bounded degree via incidence-matrix rank](#bounded-degree-via-incidence-matrix-rank)
- [Small intersections with arbitrary degrees](#small-intersections-with-arbitrary-degrees)
- [Explicit bounds for linear hypergraphs](#explicit-bounds-for-linear-hypergraphs)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

Let $`H = (V, E)`$ be a finite simple $`r`$-uniform hypergraph ($`r \ge 2`$).
Given edge labels $`x : E \to \mathbb{R}`$, each vertex $`v \in V`$ receives
the sum $`s(v) = \sum_{e \ni v} x_e`$. A labeling is a **weak weighting** if no
edge is monochromatic—that is, every edge contains two vertices with distinct
sums. Two distinct vertices are *twins* if they belong to exactly the same
edges, and $`H`$ is *twin-free* if it has no pair of twins.

On general $`r`$-uniform hypergraphs without isolated edges, three labels
$`\{1, 2, 3\}`$ are necessary because of twin constructions (such as replacing
alternate vertices of a $`6`$-cycle by groups of $`r - 1`$ twins). It was
conjectured in [[1, Conjecture 12]][ref] that eliminating twins allows dropping
the third weight for large uniformity: *for all sufficiently large $`r`$, every
twin-free $`r`$-uniform hypergraph has a weak weighting from $`\{1, 2\}`$.*

We prove this conjecture in two broad regimes: bounded vertex degree (even for
arbitrary two-element real lists per edge), and arbitrary unbounded vertex
degrees under a linear upper bound on pairwise edge intersections.

**Theorem 1** (Bounded degree, two-element real lists). *Let $`H`$ be a finite
twin-free $`r`$-uniform hypergraph with maximum vertex degree $`d \ge 2`$.
Arbitrary lists of two distinct real numbers per edge suffice for a weak
weighting whenever either:*

1. $`2^K \ge \mathrm{e}\bigl(1 + r^2(d - 1)^2\bigr)`$, *where $`K`$ is the
   smallest nonnegative integer with $`\sum_{j=0}^{d-1}\binom{K}{j} \ge r`$;
   or*
2. $`d - 1 \le r / (20 K^2)`$, *where $`K = \lceil 3 \log_2 r \rceil`$ (for
   $`r \ge 2`$; e.g. $`d`$ may grow almost linearly in $`r`$, as
   $`\Omega(r / \log^2 r)`$).*

For example, part 1 already applies at $`r = 200, d = 3`$, where $`K = 20`$
and $`2^{20} = 1{,}048{,}576 > \mathrm{e} \cdot 160{,}001`$.

**Theorem 2** (Small intersections, arbitrary degrees). *For all sufficiently
large $`r`$, every finite twin-free $`r`$-uniform hypergraph in which distinct
edges intersect in at most*

```math
c = 1 + \frac{r - 2}{4096}
```

*vertices admits a weak weighting from $`\{1, 2\}`$, with no bound on vertex
degrees. Moreover, for linear hypergraphs (where distinct edges share at most
one vertex)—and more generally whenever edges share at most
$`1 + (r - 2)/(8\lceil 20 \log_2 r \rceil)`$ vertices and no edge is isolated,
even allowing twins—every $`r \ge 256`$ suffices.*

In the special case where every vertex has degree $`2`$, forming the dual
graph (one vertex per hyperedge, one edge per original vertex) yields a simple
$`r`$-regular graph, since parallel edges would correspond to twins. Because a
hyperedge's own label adds equally to all its vertices, a weak weighting from
$`\{1, 2\}`$ becomes a $`2`$-coloring of the vertices of an $`r`$-regular
graph in which every open neighborhood sees both colors (Figure 1), connecting
the problem to Thomassen's theorem for $`r \ge 4`$ [[1]][ref].

![Dual 3-regular interpretation of twin-free 2-weight weak weightings](figure1.svg)

*Figure 1. When every vertex has degree $`2`$, twin-freeness makes the dual a
simple $`r`$-regular graph; a $`\{1, 2\}`$-weak weighting is a $`2`$-coloring
whose open neighborhoods are all bichromatic.*

## Proof sketch

1. **Incidence-matrix rank and the local lemma (Theorem 1).** For an edge $`e`$,
   subtract one row from all others in the vertex-edge incidence matrix of $`e`$
   against $`E \setminus \{e\}`$. Twin-freeness ensures distinct original rows,
   forcing high rank $`k`$. Reserving $`k`$ pivot columns gives conditional bad
   probability at most $`2^{-k}`$, so the symmetric Lovász local lemma
   [[2]][ref] yields part 1. To handle degrees up to $`r / (20 K^2)`$, we test
   equality on a shrunken subset $`U_e \subseteq e`$ obtained by deleting rows
   hitting low-weight columns, reducing the number of tests sharing a label,
   and prove an inductive conditional probability bound in the style of the
   local lemma.
2. **Candidate filtering and reserved labels (Theorem 2).** Under uniform
   random $`\{1, 2\}`$ labels, an edge $`e`$ can only be monochromatic if
   $`\min_{v \in e} \deg(v) \ge 2`$ and
   $`\max_{v \in e} \deg(v) \le 2 \min_{v \in e} \deg(v)`$, because
   $`\deg(v) \le s(v) \le 2\deg(v)`$. Put $`t_e = \min_{v \in e}\deg(v) - 1`$.
   Small candidates ($`t_e \le r^{1/4}`$) reuse the low-degree test of
   Theorem 1. For large candidates ($`t_e > r^{1/4}`$), the intersection bound
   lets us pick $`M = 512`$ vertices of $`e`$ each with $`\ge t_e / 2`$ private
   incident edges, and reserve $`h = \lfloor t_e^{1/16} \rfloor`$ labels at
   each vertex whose low-degree dependency closures $`B_t(f)`$ are pairwise
   disjoint.
3. **Inductive conditional bound (Theorem 2).** Removing high-degree
   constraints on the reserved labels costs at most a factor of $`2`$.
   Revealing all unreserved labels renders the reserved labels conditionally
   independent (each forced or fair). Either every chosen vertex retains
   $`\ge h/2`$ fair labels (giving anticoncentration $`(2 t^{-1/32})^{511}`$),
   or some vertex has $`\ge h/2`$ forced labels, each witnessed by an active
   low-degree constraint whose flipped event holds on disjoint dependency sets
   and is bounded by induction. For linear hypergraphs and $`r \ge 256`$,
   treating every candidate as large with $`M = \lceil 20\log_2 r \rceil`$
   yields explicit constants throughout.

## Bounded degree via incidence-matrix rank

### Proof of Theorem 1, part 1

For each edge $`e \in E`$, consider the $`r \times (|E| - 1)`$ binary
incidence matrix $`M_e`$ with rows indexed by $`v \in e`$ and columns indexed
by edges $`f \in E \setminus \{e\}`$. Because $`H`$ is twin-free, the $`r`$
rows of $`M_e`$ are pairwise distinct. Subtract the first row from every row,
and let $`k`$ be the real rank of the resulting difference matrix. Pick $`k`$
columns that span its column space. The original rows of $`M_e`$ must remain
pairwise distinct when restricted to those $`k`$ columns: if two rows agreed
there, their difference would vanish on the spanning columns and hence on all
columns. Each original row has at most $`d - 1`$ ones (its degree minus $`1`$
for $`e`$), so there are at most $`\sum_{j=0}^{d-1} \binom{k}{j}`$ distinct
binary vectors of length $`k`$ and weight at most $`d - 1`$. By definition of
$`K`$, this forces $`k \ge K`$.

Choose every label $`x_f \in L(f)`$ independently and uniformly at random from
its two-element list. For a fixed edge $`e`$, condition on all choices outside
the $`k`$ selected pivot columns. Making $`e`$ monochromatic imposes a linear
system of rank $`k`$ on those $`k`$ remaining labels, which has at most one
solution; hence the probability that $`e`$ is monochromatic is at most
$`2^{-k} \le 2^{-K}`$.

Because $`x_e`$ adds equally to every vertex of $`e`$, the monochromatic event
for $`e`$ depends only on the at most $`r(d - 1)`$ edges $`f \ne e`$ meeting
$`e`$. Each edge $`f`$ participates in at most $`r(d - 1)`$ such events.
Joining events that share a variable yields a dependency graph of maximum
degree at most $`r^2(d - 1)^2`$. Since
$`2^{-K} \cdot \mathrm{e}\bigl(1 + r^2(d - 1)^2\bigr) \le 1`$, the symmetric
Lovász local lemma [[2, Theorem 6.1.7]][ref] guarantees a labeling with no
monochromatic edge. $`\square`$

### Proof of Theorem 1, part 2

Set $`K = \lceil 3 \log_2 r \rceil`$ and assume $`d - 1 \le r / (20 K^2)`$.
For each edge $`e \in E`$, we test equality of vertex sums on a chosen subset
$`U_e \subseteq e`$. Let $`W_e`$ be the set of edges $`f \in E`$ meeting a
proper nonempty subset of $`U_e`$ (precisely the labels on which the test on
$`U_e`$ depends), and let $`B(e)`$ be the bad event that all sums on $`U_e`$
are equal. We also designate a subset of at most $`K`$ *undecided* labels in
$`W_e`$ according to two cases:

- **High rank.** If the difference matrix of $`M_e`$ has rank at least $`K`$,
  set $`U_e = e`$, leave $`K`$ independent pivot columns undecided, and set
  $`q_e = 2 r^{-3}`$.
- **Low rank.** Otherwise the difference matrix has rank less than $`K`$. As
  long as some column has between $`1`$ and $`r / (2K)`$ ones on the currently
  surviving rows, delete all rows containing a $`1`$ in that column. Before
  each of the first $`K`$ deletions, more than
  $`r - K \cdot \frac{r}{2K} = \frac{r}{2}`$ rows survive, so the column also
  has a $`0`$ on some surviving row. Hence the deletion strictly lowers the
  rank of the difference matrix: every remaining difference vanishes on that
  column, whereas before the deletion some difference was nonzero there. Thus
  fewer than $`K`$ deletions occur, leaving a set $`U_e \subseteq e`$ of size
  $`|U_e| > \frac{r}{2}`$. Let $`k < K`$ be the rank of the remaining
  difference matrix on $`U_e`$. Distinctness of the
  original rows on $`k`$ pivot columns forces $`2^k \ge |U_e| > r / 2`$, so
  $`2^{-k} < 2 / r`$. Leave those $`k`$ pivot labels undecided and set
  $`q_e = 4 / r`$.

In both cases, conditioning on all labels outside the undecided labels of $`e`$
gives $`\Pr[B(e)] \le q_e / 2`$ (since $`2^{-K} \le r^{-3} = q_e / 2`$ in the
first case and $`2^{-k} < 2 / r = q_e / 2`$ in the second).

Now bound the total weight of tests depending on a fixed edge $`f \in E`$:

- At most $`r(d - 1)`$ edges $`e \ne f`$ intersect $`f`$, bounding the
  high-rank tests with $`f \in W_e`$.
- In any low-rank test with $`f \in W_e`$, the column for $`f`$ survived the
  deletion loop while meeting a proper nonempty subset of $`U_e`$, so it must
  have more than $`r / (2K)`$ ones on $`U_e`$. Since $`f`$ has only $`r`$
  vertices, each of degree at most $`d`$, there are at most $`r(d - 1)`$
  incidences between $`f`$ and other edges, allowing at most $`2K(d - 1)`$
  low-rank tests with $`f \in W_e`$.

Summing gives

```math
\rho = \max_{f \in E} \sum_{e :\, f \in W_e} q_e
     \le r(d - 1) \cdot \frac{2}{r^3} + 2K(d - 1) \cdot \frac{4}{r}
     = (d - 1)\left(\frac{2}{r^2} + \frac{8K}{r}\right)
     \le \frac{1}{2K},
```

using $`d - 1 \le r / (20 K^2)`$ and $`2 / r \le 2K`$ for $`r \ge 2`$.

We prove by induction on $`|S|`$ that for every set $`S \subseteq E`$,
$`\Pr\bigl[\bigcap_{g \in S} \overline{B(g)}\bigr] > 0`$ and, for every
$`e \notin S`$,

```math
\Pr\biggl[B(e) \;\Big|\; \bigcap_{g \in S} \overline{B(g)}\biggr] \le q_e.
```

The base case $`S = \varnothing`$ is immediate. For the inductive step, adding
one edge $`g`$ to a smaller set $`S_0`$ multiplies the avoidance probability
by at least $`1 - q_g > 0`$ (using $`q_g \le 4 / r < 1`$ for $`r \ge 5`$,
while $`r \le 4`$ has $`d - 1 < 1`$, which is vacuous). For the conditional
bound on $`B(e)`$, let $`S' \subseteq S`$ be obtained by dropping all tests
$`g \in S`$ whose $`W_g`$ contains one of the at most $`K`$ undecided labels
of $`e`$. Under conditioning on $`S'`$, the undecided labels of $`e`$ remain
independent and uniformly distributed, so
$`\Pr[B(e) \mid \overline{B(S')}] \le q_e / 2`$. If $`S' \ne S`$, induction
and a union bound over the dropped tests give

```math
\Pr\biggl[\bigcup_{g \in S \setminus S'} B(g) \;\Big|\; \overline{B(S')}\biggr]
  \le \sum_{g \in S \setminus S'} q_g \le K \rho \le \frac{1}{2}.
```

Hence reinstating $`S \setminus S'`$ divides the conditional probability by at
least $`1 - 1/2 = 1/2`$, yielding $`\Pr[B(e) \mid \overline{B(S)}] \le q_e`$.
Taking $`S = E`$ gives a labeling avoiding every $`B(e)`$. $`\square`$

## Small intersections with arbitrary degrees

We now prove the first assertion of Theorem 2. Let $`r`$ be sufficiently large
and suppose any two distinct edges of $`H`$ intersect in at most
$`c = 1 + (r - 2) / 4096`$ vertices. Choose all labels independently and
uniformly from $`\{1, 2\}`$.

### Candidate edges and weight bounds

Because every label lies in $`\{1, 2\}`$, each vertex $`v`$ satisfies
$`\deg(v) \le s(v) \le 2\deg(v)`$. An edge $`e`$ containing a vertex of degree
$`1`$ cannot be monochromatic (some other vertex has degree at least $`2`$ by
twin-freeness, hence strictly larger sum), and an edge cannot be monochromatic
if $`\max_{v \in e} \deg(v) > 2 \min_{v \in e} \deg(v)`$. Call an edge $`e`$
a *candidate* if

```math
2 \le \min_{v \in e} \deg(v)
\qquad \text{and} \qquad
\max_{v \in e} \deg(v) \le 2 \min_{v \in e} \deg(v).
```

For each candidate $`e`$, set $`t_e = \min_{v \in e} \deg(v) - 1 \ge 1`$. Then
every vertex $`v \in e`$ satisfies
$`t_e \le \deg(v) - 1 \le 2(t_e + 1) - 1 = 2t_e + 1 \le 3t_e`$. Define two
classes of candidates and their test events $`B(e)`$ (with variable sets
$`W_e`$ and thresholds $`q_e`$):

- **Small candidates ($`t_e \le r^{1/4}`$):** Use the shrunken-set test
  $`U_e \subseteq e`$ from Theorem 1, part 2, with at most
  $`K = \lceil 3 \log_2 r \rceil`$ reserved labels and
  $`q_e \in \{2 r^{-3}, 4 / r\}`$.
- **Large candidates ($`t_e > r^{1/4}`$):** Take $`U_e = e`$ and set
  $`q_e = r^{-3} t_e^{-2}`$.

For every candidate $`e`$, summing $`\deg(v) - 1 \le 3 t_e`$ over $`v \in e`$
gives $`|W_e| \le 3 r t_e`$. Conversely, for any fixed edge $`f \in E`$,

```math
\sum_{g :\, f \in W_g} \frac{1}{t_g} \le 3r.
```

Indeed, at each vertex $`v \in f`$ of degree $`D + 1`$ (with $`D \ge 1`$),
there are at most $`D`$ other candidates $`g`$ through $`v`$, and each
satisfies $`D = \deg(v) - 1 \le 3 t_g`$, contributing at most $`3 / D`$ to the
sum; summing over all $`r`$ vertices of $`f`$ gives at most $`3r`$. In
particular, at most $`3 r u`$ candidates $`g`$ with $`t_g \le u`$ satisfy
$`f \in W_g`$.

Every vertex of a small candidate has degree at most $`1 + 3 r^{1/4}`$, so the
small-candidate estimate from Theorem 1 (with $`d - 1`$ replaced by
$`3 r^{1/4}`$) together with the large-candidate bound
$`\sum_{\text{large}} r^{-3} t_g^{-2} \le r^{-3} \cdot 3r = 3 r^{-2}`$ gives

```math
\rho = \max_{f \in E} \sum_{g :\, f \in W_g} q_g
     \le 3 r^{1/4}\left(\frac{2}{r^2} + \frac{8K}{r}\right) + 3 r^{-2}
     = O\!\left(r^{-3/4} \log r\right).
```

### Reserving disjointly isolated labels for a large candidate

Fix a large candidate $`e`$ and write $`t = t_e > r^{1/4}`$. Set $`M = 512`$.
We first select $`M`$ vertices of $`e`$ each having at least $`t / 2`$
incident edges other than $`e`$ that touch none of the other $`M - 1`$ chosen
vertices. Sample $`2M`$ vertices of $`e`$ uniformly without replacement.
Conditioned on $`v \in e`$ being sampled, any other edge $`f \ne e`$ through
$`v`$ contains at most $`c - 1`$ other vertices of $`e`$, so the probability
that $`f`$ hits another sampled vertex is at most

```math
\frac{(2M - 1)(c - 1)}{r - 1}
  < \frac{1024 \cdot (r - 2) / 4096}{r - 1}
  < \frac{1}{4}.
```

By linearity of expectation and Markov's inequality, the expected number of
sampled vertices losing more than half of their incident edges to collisions
with other sampled vertices is strictly less than
$`2M \cdot \frac{1/4}{1/2} = M`$. Hence some sample contains at least $`M`$
vertices that keep at least half of their edges other than $`e`$, and so have at
least $`t / 2`$ private incident edges each; keep $`M`$ such vertices.

Set $`h = \lfloor t^{1/16} \rfloor`$ and $`L(t) = t^{1/8} / (3r)`$. We want to
reserve $`h`$ private edges at each of the $`M`$ chosen vertices so that their
low-degree dependency closures do not interact. Define recursively, for any
edge $`f \in E`$ and threshold $`t \ge 1`$,

```math
B_t(f) = \{f\} \cup \bigcup_{g :\, f \in W_g,\; t_g \le L(t)} D_g,
\qquad
D_g = \bigcup_{j \in W_g} B_{t_g}(j).
```

Since $`L(t) < t`$, this recursion terminates. We claim that for every edge
$`f`$ and every $`t \ge 1`$, both $`|B_t(f)|`$ and the number of edges $`f'`$
whose $`B_t(f')`$ contains $`f`$ are at most $`t^{1/3}`$. Write $`L = L(t)`$.
If $`L < 1`$, no candidate has $`t_g \le L`$, so $`B_t(f) = \{f\}`$ has size
$`1 \le t^{1/3}`$. If $`L \ge 1`$, then $`t \ge (3r)^8`$; by induction on $`t`$,

```math
1 + (3rL) \cdot (3rL) \cdot L^{1/3}
  = 1 + t^{1/4} \left(\frac{t^{1/8}}{3r}\right)^{1/3}
  \le 1 + t^{7/24}
  \le t^{1/3}.
```

Going forward from $`f`$, there are at most $`3rL`$ choices of candidate $`g`$
with $`f \in W_g`$ and $`t_g \le L`$, at most $`3rL`$ choices of $`j \in W_g`$,
and at most $`L^{1/3}`$ elements in $`B_{t_g}(j)`$. Going backward from a
target label $`x`$, first pick $`j`$ with $`x \in B_{\lfloor L \rfloor}(j)`$
(at most $`L^{1/3}`$ choices, using monotonicity of $`B_u`$ in $`u`$), then
$`g`$ with $`j \in W_g`$ and $`t_g \le L`$ (at most $`3rL`$ choices), then
$`f \in W_g`$ (at most $`3rL`$ choices).

We now greedily reserve $`h`$ private labels at each of the $`M`$ chosen
vertices so that all $`Mh`$ sets $`B_t(f)`$ are pairwise disjoint. If $`L < 1`$,
the sets $`B_t(f)`$ are singletons and any $`h \le \lfloor t / 2 \rfloor`$
distinct private labels per vertex work. If $`L \ge 1`$, each previously
reserved label $`f_0`$ forbids only labels $`f`$ with
$`B_t(f) \cap B_t(f_0) \ne \varnothing`$, of which there are at most
$`|B_t(f_0)| \cdot t^{1/3} \le t^{2/3}`$. Since
$`M h t^{2/3} \le r t^{19/24} < t / 2`$ for $`t \ge (3r)^8`$ and large $`r`$,
greedy selection always succeeds.

### The inductive conditional bound

For any set $`S`$ of candidates, write $`\Pr_S`$ for probability conditioned
on $`\bigcap_{g \in S} \overline{B(g)}`$. A *target* $`A_e`$ for a candidate
$`e`$ is either $`B(e)`$ itself or the event that $`B(e)`$ holds after
flipping one specified edge label (exchanging $`1`$ and $`2`$). We prove by
induction—first on $`|S|`$, then on $`\sum_{e \in T} t_e`$—that the
conditioning event has positive probability and that whenever $`T`$ is a
family of candidates whose sets $`D_e`$ ($`e \in T`$) are pairwise disjoint,

```math
\Pr_S\!\left(\bigcap_{e \in T} A_e\right) \le \prod_{e \in T} q_e.
```

Positivity of the conditioning event follows by adding one candidate at a time
and applying the singleton bound ($`|T| = 1`$) on the smaller set. The case
$`T = \varnothing`$ is trivial.

Take $`e \in T`$ and write $`Q = \prod_{g \in T \setminus \{e\}} q_g`$. By
disjointness of the sets $`D_g`$, none of the other targets in
$`T \setminus \{e\}`$ uses any reserved label of $`e`$.

**Case 1: $`e`$ is small.** Drop from $`S`$ all candidates $`g`$ whose $`W_g`$
contains one of the at most $`K`$ reserved labels of $`e`$, obtaining $`S'`$.
Under $`\Pr_{S'}`$, the reserved labels of $`e`$ are independent of the other
targets and remain uniformly distributed (even if one is flipped), so the
intersection has probability at most $`(q_e / 2) \cdot Q`$ by induction on
$`T \setminus \{e\}`$. If $`S' \ne S`$, induction on $`S'`$ and a union bound
show that the dropped constraints fail with probability at most
$`K \rho = o(1) \le 1/2`$. Reinstating them costs at most a factor of $`2`$,
giving $`\le Q q_e`$.

**Case 2: $`e`$ is large.** Write $`t = t_e`$ and $`L = L(t)`$. Drop from $`S`$
every candidate $`g`$ with $`t_g > L`$ whose $`W_g`$ contains one of the $`Mh`$
reserved labels of $`e`$, leaving $`S'`$. If $`S' \ne S`$, induction on $`S'`$
bounds the probability that any dropped constraint fails by the sum of their
$`q_g`$, which is uniformly $`o(1)`$:

- If $`L \le r^{1/4}`$, then
  $`h \le t^{1/16} = (3rL)^{1/2} \le \sqrt{3}\,r^{5/8}`$, so the sum is at
  most $`M h \rho = O(r^{-1/8} \log r) = o(1)`$.
- If $`L > r^{1/4}`$, every dropped candidate is large, so per reserved label
  $`\sum_{g :\, t_g > L} r^{-3} t_g^{-2} \le (r^{-3} / L) \sum_g t_g^{-1} \le 3 r^{-2} / L`$,
  giving at most $`M h \cdot 3 r^{-2} / L \le 9M / r = o(1)`$.

Thus reinstating $`S \setminus S'`$ costs at most a factor of $`2`$. It
remains to bound $`\Pr_{S'}\bigl(\bigcap_{g \in T} A_g\bigr)`$ by splitting
according to the outcome of all *unreserved* labels.

Reveal all labels outside the $`Mh`$ reserved labels of $`e`$. Every
remaining constraint $`g \in S'`$ touching a reserved label $`f`$ satisfies
$`t_g \le L`$, so $`W_g \subseteq D_g \subseteq B_t(f)`$. Because the sets
$`B_t(f)`$ are pairwise disjoint, each constraint in $`S'`$ involves at most
one reserved label! Therefore, conditioned on the unreserved labels and $`S'`$,
the $`Mh`$ reserved labels are mutually independent, and each is either
*forced* (only one value avoids all constraints in $`S'`$ touching it) or
*fair* (both values $`1`$ and $`2`$ remain legal, each with probability
$`1/2`$). Moreover, all targets $`A_g`$ for $`g \in T \setminus \{e\}`$ are
determined by the unreserved labels.

**Subcase 2a (Enough free labels).** Every one of the $`M = 512`$ chosen
vertices of $`e`$ has at least $`h / 2`$ fair reserved labels. On a fair
binomial sum of $`n \ge 1`$ independent $`\{1, 2\}`$ trials, every point
probability is at most $`1 / \sqrt{n}`$. Since $`h \ge t^{1/16} / 2`$, each
chosen vertex's sum has maximum point probability at most
$`\sqrt{2 / h} \le 2 t^{-1/32}`$. Because the $`M`$ sets of reserved labels
are disjoint, the $`M`$ vertex sums are conditionally independent; after the
first sum is fixed, all $`M - 1 = 511`$ remaining sums must equal it.
Integrating over the unreserved labels and applying induction on
$`T \setminus \{e\}`$ bounds this subcase by

```math
Q \cdot \bigl(2 t^{-1/32}\bigr)^{511} = o(Q q_e),
```

since $`t > r^{1/4}`$ gives $`1 / q_e = r^3 t^2 < t^{14}`$ while
$`511 / 32 > 15.9 > 14`$.

**Subcase 2b (Many forced labels).** Some chosen vertex $`v`$ has at least
$`h / 2`$ forced reserved labels. For each forced label $`f`$, some witness
constraint $`g \in S'`$ with $`f \in W_g`$ and $`t_g \le L`$ would fail if
$`f`$ took the opposite value—meaning the flipped target $`A_g`$ (flipping
$`f`$) holds. Because $`D_g \subseteq B_t(f)`$, the witnesses for distinct
forced labels have pairwise disjoint $`D_g`$'s, all contained in $`D_e`$ and
hence also disjoint from $`D_{e'}`$ for all $`e' \in T \setminus \{e\}`$.
Moreover, replacing $`e`$ by these at most $`h`$ witnesses strictly lowers the
induction parameter $`\sum t_g`$, because
$`h L \le t^{1/16} \cdot t^{1/8} / (3r) < t`$. Summing over the $`M`$ choices
of vertex $`v`$, the at most $`2^h`$ subsets of forced labels at $`v`$, and
all witness tuples (each forced label summing to at most $`\rho`$ over its
possible witnesses) gives a bound of at most

```math
Q \cdot M \cdot 2^h \cdot \rho^{h/2} = o(Q q_e),
```

since $`h = \lfloor t^{1/16} \rfloor \to \infty`$, $`4\rho \to 0`$, and
$`1 / q_e < t^{14}`$ grows only polynomially in $`t`$.

Adding the two subcases yields at most $`Q q_e / 2`$ under $`\Pr_{S'}`$, and
reinstating $`S \setminus S'`$ gives at most $`Q q_e`$ under $`\Pr_S`$. Taking
$`S`$ to be all candidates shows that avoiding every bad event has positive
probability. $`\square`$

## Explicit bounds for linear hypergraphs

*Proof of Theorem 2, second part.* Assume $`r \ge 256`$, no edge is isolated,
and distinct edges intersect in at most
$`1 + (r - 2) / (8M)`$ vertices, where $`M = \lceil 20 \log_2 r \rceil`$.
Twin-freeness is no longer needed: because no edge is isolated, any edge
containing a degree-$`1`$ vertex still contains a vertex of degree at least
$`2`$, so the same candidate definition applies.

Treat *every* candidate $`e`$ as large, with $`U_e = e`$,
$`h = \lfloor t_e^{1/8} \rfloor`$, $`L(t) = t^{1/8} / (3r)`$, and
$`q_e = r^{-5} t_e^{-2}`$. We again need $`M`$ vertices of $`e`$ with at least
$`t_e / 2`$ private edges each. Sampling $`2M`$ vertices of $`e`$ requires
$`2M \le r`$, which fails for small $`r`$ (at $`r = 256`$, $`2M = 320`$), so
there are two cases.

If $`r < 8M + 2`$, then the intersection bound is less than $`2`$, so $`H`$ is
linear. Every edge $`f \ne e`$ contains at most one vertex of $`e`$, so any
$`M`$ vertices of $`e`$ have at least $`t_e`$ private edges each. There are
enough vertices, since $`M \le r`$ for $`r \ge 256`$.

If $`r \ge 8M + 2`$, then $`2M \le r`$, and we sample $`2M`$ vertices of $`e`$
as before. The collision bound becomes

```math
\frac{(2M - 1) \cdot (r - 2)/(8M)}{r - 1} < \frac{1}{4},
```

producing $`M`$ vertices with at least $`t_e / 2`$ private edges each.

In both cases, the same recursive bound $`|B_t(f)| \le t^{1/3}`$ holds when
$`L \ge 1`$, and $`M h t^{2/3} < t / 2`$ for $`t \ge (3r)^8`$.

Now check the three numerical bounds explicitly for all $`r \ge 256`$ (where
$`M \ge 160`$):

1. **Global weight and omitted constraints.** Since $`t_g \ge 1`$,
   $`\rho \le r^{-5} \sum_g t_g^{-1} \le 3 r^{-4}`$. When removing
   constraints with $`t_g > L`$ from $`S`$, their total weight is at most
   $`M h \cdot r^{-5} (3r / L) \le 9 M / r^3 \le 9 / r^2 < 1/2`$, so
   reinstating them costs at most a factor of $`2`$.
2. **Enough free labels.** On a fair binomial sum of $`n \ge \max(1, h / 2)`$
   trials, every point probability is at most
   $`\min(1/2, 2 t^{-1/16}) \le 2^{-1/2} t^{-1/64}`$. Raising this to the
   power $`M - 1 \ge 159`$ gives at most
   $`2^{-(M-1)/2} t^{-(M-1)/64} \le \frac{1}{4} r^{-5} t^{-2} = q_e / 4`$,
   using $`(M - 1)/2 \ge 10 \log_2 r - 1/2 \ge 5 \log_2 r + 2`$ and
   $`(M - 1)/64 > 2`$.
3. **Many forced labels.** A witness requires $`L \ge 1`$, hence
   $`h \ge 3r`$. The union bound contributes at most
   $`Q \cdot M \cdot 2^h \cdot (3 r^{-4})^{h/2} \le Q r (12 r^{-4})^{h/2}`$.
   Using $`t^2 < (h + 1)^{16} \le 2^{8h} \le r^h`$ and
   $`4 r^6 \le (r^2 / 12)^{h/2}`$ (both comfortable for $`r \ge 256`$ and
   $`h \ge 3r`$), this is at most $`Q q_e / 4`$.

Together the two subcases give at most $`Q q_e / 2`$ under $`\Pr_{S'}`$,
completing the induction for every $`r \ge 256`$. $`\square`$

## References

1. Maciej Kalkowski, Michał Karoński, and Florian Pfender,
   "[The 1-2-3 conjecture for hypergraphs][kkp],"
   *Journal of Graph Theory* **85** (2017), 706–715. Numbering follows the
   arXiv version.
2. Yufei Zhao, [*Probabilistic Methods in Combinatorics*][lll], Chapter 6,
   Theorem 6.1.7.

[ref]: #references
[kkp]: https://arxiv.org/pdf/1308.0611#page=11
[lll]: https://yufeizhao.com/pm/6.pdf#page=3

## Lean formalization

**Status:** Complete (verified end-to-end with no `sorry`).

[`lean/TwoWeight.lean`](../../lean/TwoWeight.lean) proves both parts of
Theorem 1 (`boundedDegreeRank` and `boundedDegreeLog`) and both parts of
Theorem 2 (`smallIntersections`, for all $`r \ge 2^{1024}`$, and
`nearlyLinear`, for all $`r \ge 256`$). The statements are in
[`lean/TwoWeight/Basic.lean`](../../lean/TwoWeight/Basic.lean); for example:

```lean
/-- Edge labels form a weak weighting if no edge is monochromatic. -/
def IsWeakWeighting (x : H.edgeSet → ℝ) : Prop :=
  ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, color H x u ≠ color H x v

/-- Theorem 1, part 2. -/
def BoundedDegreeLog : Prop :=
  ∀ (α : Type) [Fintype α] (H : Hypergraph α) (r d : ℕ), 2 ≤ r → 2 ≤ d →
    (∀ e ∈ H.edgeSet, e.ncard = r) → TwinFree H → (∀ v, degree H v ≤ d) →
    (d : ℝ) - 1 ≤ r / (20 * (⌈3 * Real.logb 2 r⌉₊ : ℝ) ^ 2) →
    ∀ L : H.edgeSet → Finset ℝ, (∀ e, #(L e) = 2) →
      ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧ IsWeakWeighting H x

/-- Theorem 2, second part. -/
def NearlyLinear : Prop :=
  ∀ r ≥ 256, ∀ (α : Type) [Fintype α] (H : Hypergraph α),
    (∀ e ∈ H.edgeSet, e.ncard = r) → (∀ e ∈ H.edgeSet, ∃ f, e ≠ f ∧ H.EAdj e f) →
    InterAtMost H (1 + ((r : ℝ) - 2) / (8 * ⌈20 * Real.logb 2 r⌉₊)) →
      ∃ x : H.edgeSet → ℝ, (∀ e, x e = 1 ∨ x e = 2) ∧ IsWeakWeighting H x
```
