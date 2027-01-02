---
abstract: >-
  A weak weighting of a hypergraph labels its edges so that no edge is
  monochromatic in the vertex sums of incident edge labels. We prove a
  conjecture of Kalkowski, Karoński, and Pfender: for all sufficiently large
  $r$, every finite $r$-uniform hypergraph without twins (two distinct vertices
  in the exact same edges) has a weak weighting from $\{1, 2\}$, with no
  restriction on degrees or intersections. We also prove two list versions: one
  for arbitrary two-element real lists in a fixed interval $[1, C]$ with gaps
  bounded below, and one for arbitrary two-element real lists with vertex
  offsets when degrees are bounded by a fixed power of $r$. In the proof, each
  balanced edge is replaced by a test on a subset of its vertices—having either
  many private edges or nearly identical incidence rows—and edge labels are
  assigned in stages via a nested chain of sparse undecided edge sets. Stage 1
  uses an inductive local lemma and incidence-matrix rank arguments; stage 2
  separates close pairs via Bang's sign lemma and Beck–Fiala rounding; and later
  stages settle high-degree separated sets by anticoncentration and the local
  lemma.
---

# Two Weights Suffice for Twin-Free Hypergraphs

- [Introduction](#introduction)
- [Proof sketch](#proof-sketch)
- [Choosing the tests](#choosing-the-tests)
- [Keeping few tests](#keeping-few-tests)
- [Undecided edges](#undecided-edges)
- [The first stage](#the-first-stage)
- [The pair tests](#the-pair-tests)
- [The separated sets](#the-separated-sets)
- [Lists of two labels](#lists-of-two-labels)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

Let $`H = (V, E)`$ be a finite $`r`$-uniform hypergraph, meaning that every edge
in $`E`$ is a set of $`r`$ distinct vertices. Given an edge labeling
$`x : E \to \{1, 2\}`$, each vertex $`v \in V`$ receives the sum of the labels
on its incident edges,

```math
s(v) = \sum_{e \ni v} x_e.
```

The labeling is a *weak weighting* if no edge is monochromatic, that is, if
every edge contains at least two vertices with distinct sums. Two distinct
vertices are *twins* if they belong to the exact same set of edges. Twins
necessarily receive identical sums under every labeling. We call $`H`$
*twin-free* if it contains no pair of twins.

**Theorem 1.** There exists an $`r_0`$ such that for every $`r \ge r_0`$, every
finite twin-free $`r`$-uniform hypergraph has a weak weighting with labels in
$`\{1, 2\}`$.

This proves Conjecture 12 of [[1]][ref]. In other words, once the uniformity
$`r`$ is sufficiently large, twins are the only obstruction to weakly weighting
an $`r`$-uniform hypergraph with two labels; no restriction on vertex degrees or
edge intersections is needed.

As a simple example, let the vertices be the cells of an $`r \times r`$ array,
and let the edges be its rows and columns. Each cell lies in one row and one
column, so no two cells are twins, and the sum at cell $`(i, j)`$ is the label
of row $`i`$ plus the label of column $`j`$. A row is monochromatic only if all
columns share the same label, and a column is monochromatic only if all rows
share the same label. Hence any labeling that uses both $`1`$ and $`2`$ among
the rows and both among the columns is a weak weighting (Figure 1).

![A 4 by 4 array with labeled rows and columns](figure1.svg)

*Figure 1. A weak weighting of the array hypergraph for $`r = 4`$.*

**Why twins must be excluded.** Take a cycle of six edges
$`e_1, e_2, e_3, e_4, e_5, e_6`$, and replace every second vertex around the
cycle by a group of $`r - 1`$ twins. Each edge then contains one single vertex
and one group of $`r - 1`$ twins, giving an $`r`$-uniform hypergraph. Consider
$`e_2`$: its $`r - 1`$ twins lie only in $`e_1`$ and $`e_2`$ (sum
$`x_1 + x_2`$), while its remaining vertex lies only in $`e_2`$ and $`e_3`$ (sum
$`x_2 + x_3`$). Thus $`e_2`$ avoids being monochromatic only if
$`x_1 \ne x_3`$. Repeating this at $`e_4`$ and $`e_6`$ forces $`x_1`$, $`x_3`$,
and $`x_5`$ to be pairwise distinct, so two labels do not suffice.

**Why $`r`$ must be large.** For $`r = 2`$, the previous construction has no
twins (each group has size $`r - 1 = 1`$) and is simply the graph $`C_6`$. For
$`r = 3`$, take the Heawood graph, the bipartite incidence graph of the seven
points and seven lines of the Fano plane. Let the $`21`$ graph edges be the
vertices of $`H`$, and let the $`14`$ edges of $`H`$ be the sets of three graph
edges incident to each point or each line. Every vertex of $`H`$ belongs to one
point-edge and one line-edge, so $`H`$ is twin-free. The three vertices inside a
line-edge $`\ell`$ receive sums $`x_\ell + x_{p_1}`$, $`x_\ell + x_{p_2}`$, and
$`x_\ell + x_{p_3}`$, where $`p_1, p_2, p_3`$ are the three points on $`\ell`$.
Making every line-edge non-monochromatic therefore amounts to $`2`$-coloring the
seven points of the Fano plane with no monochromatic line, which is impossible.
Our proof is asymptotic and gives no practical value for $`r_0`$.

**List extensions.** The same framework handles the *list* setting, where each
edge $`e`$ must take its label from a prescribed two-element set
$`L(e) \subset \mathbb{R}`$, under either of two additional hypotheses.

**Theorem 2** (bounded lists). Let $`C > 1`$ and $`\delta > 0`$. If $`r`$ is
large enough (depending on $`C`$ and $`\delta`$), then every finite twin-free
$`r`$-uniform hypergraph has a weak weighting from any lists of two real numbers
in $`[1, C]`$ at distance at least $`\delta`$.

**Theorem 3** (bounded degrees). Let $`D \ge 1`$. If $`r`$ is large enough
(depending on $`D`$), then every finite twin-free $`r`$-uniform hypergraph with
vertex degrees at most $`r^D`$ has a weak weighting from any lists of two
distinct real numbers. This remains true if a prescribed real offset $`b_v`$ is
added to each vertex sum $`s(v)`$.

Theorem 1 is the special case $`C = 2`$, $`\delta = 1`$ of Theorem 2. It remains
open whether Theorem 3 holds without the polynomial bound on vertex degrees.

## Proof sketch

Identify each vertex $`v`$ with its $`\{0, 1\}`$-incidence row indexed by $`E`$.
The difference $`s(u) - s(v)`$ depends only on the columns (edges) where the
rows of $`u`$ and $`v`$ disagree. Two difficulties stand in the way of a single
probabilistic argument: vertex degrees can be arbitrarily large (creating huge
dependencies between edges), and two vertices of an edge can share almost all of
their incident edges (leaving them few private edges to distinguish their sums).

First, because every label lies in $`\{1, 2\}`$, each vertex satisfies
$`d_v \le s(v) \le 2 d_v`$. Any edge whose minimum and maximum vertex degrees
differ by more than a factor of $`2`$ is automatically non-monochromatic, so we
need only consider *balanced* edges whose vertices all have comparable degree.

For each balanced edge $`e`$, rather than testing all $`r`$ vertices, we pick a
subset $`U \subseteq e`$ as a *test*; the test *passes* if the sums on $`U`$ are
not all equal. Every balanced edge falls into one of three regimes:

1. **Pair tests.** Call two vertices *close* if they share a constant fraction
   of their incident edges. Whenever two close vertices still differ in at least
   $`r^{75}`$ edges, we require $`s(u) \ne s(v)`$ directly as a *pair test*.
   Every edge affects only $`O(r^2)`$ pair tests, independent of vertex degrees.
2. **First-stage tests (classes A–D).** Every remaining edge of degree below
   $`r^{100}`$, or without a large *separated* (pairwise non-close) subset,
   contains a test $`U`$ whose *support* (the edges meeting some but not all of
   $`U`$) has size at most $`r^{101}`$, again independent of the maximum degree
   of $`H`$. Applying a repeated-columns lemma (Lemma 1) sorts these tests into
   four structural classes A–D: either many vertices with low incidence rank, or
   high rank, or many linearly independent blocks of identical columns. Pruning
   redundant tests ensures that every edge lies in few supports (Lemma 2).
3. **High-degree separated sets.** Every remaining edge has minimum degree at
   least $`r^{100}`$ and contains a large separated set of vertices, each with
   many *private* edges belonging to no other vertex of the set (Figure 2).

We assign the edge labels in stages. Before labeling anything, we carve out a
nested chain of sparse, evenly distributed sets of *undecided* edges
$`E \supset R_1 \supset R_2 \supset \cdots`$ (Lemmas 3 and 4). At each stage,
every settled test passes with enough margin that later choices on the remaining
undecided edges can never undo it:

4. **Stage 1** (Lemma 5) fixes $`E \setminus R_1`$ and settles classes A–D via
   an inductive conditional probability bound in the style of the Lovász local
   lemma. Because class-A tests fail with probability as large as $`O(1/r)`$,
   classes C and D cannot simply drop nearby class-A constraints; instead, they
   reserve edges with disjoint class-A neighborhoods.
5. **Stage 2** (Lemmas 6 and 7) fixes $`R_1 \setminus R_2`$ and settles all pair
   tests at once: a sign lemma [[5]][ref] yields fractional labels in $`[1, 2]`$
   with large separation, and rounding [[3]][ref] converts them to $`\{1, 2\}`$.
6. **Later stages** (Lemma 8) fix $`R_j \setminus R_{j+1}`$ for
   $`j = 2, 3, \ldots`$, settling separated sets in doubly exponential degree
   bands by anticoncentration and the Lovász local lemma.

![Rows with private edges, and rows that are almost equal](figure2.svg)

*Figure 2. Five vertices of one edge as rows; columns are edges of $`H`$.*

```mermaid
flowchart TD
    L1[Lemma 1: repeated columns] --> C[Choice of the tests]
    C --> L2[Lemma 2: few tests]
    L2 --> L4[Lemma 4: undecided edges]
    L3[Lemma 3: rounding] --> L4
    L2 --> L5[Lemma 5: first stage]
    L4 --> L5
    L4 --> L7[Lemma 7: pair tests]
    L6[Lemma 6: signs] --> L7
    L3 --> L7
    L4 --> L8[Lemma 8: separated sets]
    L5 --> T[Theorem 1]
    L7 --> T
    L8 --> T
```

*Figure 3. Dependencies among the lemmas in the proof of Theorem 1.*

## Choosing the tests

Fix $`M = 20000`$ and $`K = \lceil 400 \log_2 r \rceil`$. Throughout the proof
of Theorem 1 we assume that $`r`$ is sufficiently large. The letter $`c`$ and
the notation $`O(\cdot)`$ denote positive constants depending only on $`M`$, and
never on $`H`$ or $`r`$.

For each vertex $`v \in V`$, let $`I_v = \{e \in E : v \in e\}`$ be its set of
incident edges, and let $`d_v = |I_v|`$ be its degree. For two vertices $`u`$
and $`v`$, put

```math
a(u, v) = |I_u \cap I_v|, \qquad b(u, v) = |I_u \mathbin{\triangle} I_v|.
```

Thus $`b(u, v)`$ counts the edges whose labels affect $`s(u) - s(v)`$. As the
Hamming distance between the indicator vectors of $`I_u`$ and $`I_v`$, it
satisfies the triangle inequality. For an edge $`e \in E`$, let
$`t_e = \min_{v \in e} d_v`$ be the smallest degree among its vertices.

**Edges that need no test.** Since every label is $`1`$ or $`2`$, we have
$`d_v \le s(v) \le 2 d_v`$ for every vertex $`v`$. If an edge $`e`$ contains a
vertex with degree strictly greater than $`2 t_e`$, its sum strictly exceeds the
sum of a minimum-degree vertex in $`e`$, so $`e`$ can never be monochromatic. We
therefore restrict attention to edges satisfying

```math
t_e \le d_v \le 2 t_e \qquad \text{for all } v \in e. \tag{1}
```

### Pair tests

Call two distinct vertices $`u`$ and $`v`$ *close* if

```math
a(u, v) \ge \frac{\max(d_u, d_v)}{100 M} \qquad \text{and} \qquad a(u, v) > 0.
```

For any fixed vertex $`v`$, double-counting pairs $`(e, u)`$ with
$`u \in e \setminus \{v\}`$ gives
$`\sum_{u \ne v} a(u, v) = (r - 1) d_v`$. Since each vertex close to $`v`$
contributes at least $`d_v / (100 M)`$, every vertex is close to at most
$`100 M (r - 1) < 100 M r`$ other vertices.

A **pair test** is an unordered pair $`\{u, v\}`$ of close vertices with
$`b(u, v) \ge r^{75}`$. An edge $`f \in E`$ affects $`s(u) - s(v)`$ only if it
contains exactly one of $`u`$ and $`v`$. Choosing that vertex in $`f`$ ($`r`$
options) and a close neighbor outside $`f`$ (at most $`100 M r`$ options) shows
that every edge affects at most $`100 M r^2`$ pair tests. Once all pair tests
pass, every edge containing a tested pair is automatically non-monochromatic, so
we set all such edges aside.

### Difference matrices and supports

Let $`U`$ be a nonempty subset of vertices of an edge, and pick a base vertex
$`v_0 \in U`$. Identifying each set $`I_v`$ with its $`\{0, 1\}`$-indicator
vector indexed by $`E`$, the *difference matrix* of $`U`$ has rows
$`I_v - I_{v_0}`$ for $`v \in U \setminus \{v_0\}`$. Its row space (and hence
its rank over $`\mathbb{R}`$) does not depend on the choice of $`v_0`$, because
switching to another base vertex $`v_1 \in U`$ merely subtracts the row
$`I_{v_1} - I_{v_0}`$ from the others and negates it.

The *support* $`W(U)`$ is the set of nonzero columns of the difference matrix.
Equivalently, $`W(U)`$ consists of all edges $`f \in E`$ that contain some, but
not all, vertices of $`U`$. The condition that the sums on $`U`$ are not all
equal depends solely on the labels of edges in $`W(U)`$.

If every two vertices in $`U`$ have Hamming distance at most $`\ell`$ and the
difference matrix of $`U`$ has rank $`k`$, then

```math
|W(U)| \le k \ell. \tag{2}
```

Indeed, pick $`k`$ rows forming a basis of the row space. Every row is a linear
combination of these $`k`$ rows, so any column that vanishes in all $`k`$ basis
rows vanishes everywhere. Each basis row $`I_v - I_{v_0}`$ has
$`b(v, v_0) \le \ell`$ nonzero entries, yielding (2).

### Separated sets versus clusters

Now let $`e`$ be a remaining edge, so it satisfies (1) and contains no tested
pair. Call a set of vertices *separated* if no two of its vertices are close.

**Case 1: $`t_e \ge r^{75}`$, and $`e`$ contains a separated set $`U`$ of size
$`M + 1`$.** We attach $`U`$ as the test for $`e`$. For each $`v \in U`$, every
other vertex $`u \in U \setminus \{v\}`$ is not close to $`v`$, so by (1) it
shares fewer than $`2 t_e / (100 M)`$ edges with $`v`$. Together, the $`M`$
other vertices of $`U`$ cover fewer than
$`M \cdot 2 t_e / (100 M) = 0.02\, t_e`$ edges of $`I_v`$. Thus every
$`v \in U`$ has at least $`0.98\, t_e`$ *private* edges in $`I_v`$ that contain
no other vertex of $`U`$.

- If $`t_e < r^{100}`$, we place $`U`$ in **class D** of the first-stage tests.
- If $`t_e \ge r^{100}`$, we defer $`U`$ to the later stages (Lemma 8).

**Case 2: all other edges.** We claim that $`e`$ contains a subset
$`U^{(0)} \subseteq e`$ of at least $`r / M`$ vertices with pairwise Hamming
distances at most $`4 r^{75}`$.

- If $`t_e < r^{75}`$, take $`U^{(0)} = e`$. By (1), every vertex $`v \in e`$
  has $`d_v \le 2 t_e < 2 r^{75}`$, so $`b(u, v) \le d_u + d_v < 4 r^{75}`$.
- If $`t_e \ge r^{75}`$, then $`e`$ contains no separated set of size $`M + 1`$.
  Let $`S \subseteq e`$ be a maximal separated subset; then $`|S| \le M`$, and
  every vertex of $`e`$ is either in $`S`$ or close to some vertex of $`S`$. By
  pigeonhole, some vertex $`w \in S`$ is equal or close to a set
  $`U^{(0)} \subseteq e`$ of at least $`r / M`$ vertices. Because $`e`$ contains
  no tested pair, every $`v \in U^{(0)}`$ satisfies $`b(v, w) < r^{75}`$. By the
  triangle inequality, any two vertices in $`U^{(0)}`$ are at distance less than
  $`2 r^{75} < 4 r^{75}`$.

### Repeated columns and classes A, B, C

To refine a clustered set $`U^{(0)}`$ into clean test structures, we use the
following dichotomy. A *block* in a difference matrix is a set of edges whose
columns in that matrix are identical, and we call blocks *independent* if their
column vectors are linearly independent over $`\mathbb{R}`$.

**Lemma 1** (repeated columns). Let $`U^{(0)}`$ be a set of $`n \ge 1`$
vertices, and let $`L \ge 1`$ be an integer. At least one of the following
holds:

- Some $`M + 1`$ vertices in $`U^{(0)}`$ have a difference matrix containing
  $`M`$ independent blocks, each of size at least $`L`$.
- Some subset of at least $`n / 2^M`$ vertices in $`U^{(0)}`$ has pairwise
  Hamming distances at most $`2^{M + 2} L`$.

*Proof.* If $`n < 2M`$, a single vertex already satisfies the second statement,
since $`1 \ge n / 2^M`$. Assume $`n \ge 2M`$. We choose distinct vertices
$`v_0, v_1, \ldots \in U^{(0)}`$ greedily, maintaining at step $`j`$
($`0 \le j \le M`$) a list of $`j`$ column patterns
$`\pi_1, \ldots, \pi_j \in \{0, 1\}^{j + 1}`$ such that:

- each pattern $`\pi_t`$ occurs as the column of at least $`2^{M - j} L`$ edges
  in the $`(j + 1) \times |E|`$ incidence matrix on $`v_0, \ldots, v_j`$; and
- the corresponding $`j`$ columns of the $`j \times |E|`$ difference matrix
  (obtained by subtracting row $`I_{v_0}`$) are linearly independent.

For $`j = 0`$ we pick any $`v_0 \in U^{(0)}`$ with an empty list of patterns. If
we reach $`j = M`$, the $`M`$ patterns occur at least $`L`$ times each and yield
$`M`$ distinct independent blocks (nonzero independent difference columns are
distinct), giving the first statement.

Suppose we are at some step $`j < M`$, and consider any remaining vertex
$`w \in U^{(0)} \setminus \{v_0, \ldots, v_j\}`$. Appending row $`I_w`$ splits
each existing pattern $`\pi_t`$ into two extensions in $`\{0, 1\}^{j + 2}`$
according to the bit in row $`I_w`$. Extend each $`\pi_t`$ by whichever bit
$`\beta_t(w) \in \{0, 1\}`$ occurs more often (breaking ties arbitrarily). The
$`j`$ extended patterns each occur at least $`2^{M - j - 1} L`$ times, and their
difference columns remain linearly independent because their first $`j`$
coordinates are unchanged. If some additional pattern in $`\{0, 1\}^{j + 2}`$
also occurs at least $`2^{M - j - 1} L`$ times and has a difference column
linearly independent of these $`j`$ extended columns, we set $`v_{j + 1} = w`$
and continue to step $`j + 1`$.

Otherwise, no such extension exists for any remaining vertex $`w`$. Look at the
$`(j + 1) \times j`$ matrix formed by the $`j`$ extended difference columns for
$`w`$. Its top $`j \times j`$ block is fixed (independent of $`w`$) and
invertible, while its bottom row is determined by the $`j`$ bits
$`(\beta_1(w), \ldots, \beta_j(w))`$. Hence its column space is the graph of a
linear functional $`\varphi_w : \mathbb{R}^j \to \mathbb{R}`$ expressing the
last coordinate in terms of the first $`j`$, and $`\varphi_w`$ depends only on
$`(\beta_1(w), \ldots, \beta_j(w)) \in \{0, 1\}^j`$.

For every edge $`f \in E`$ whose column pattern on $`v_0, \ldots, v_j, w`$
occurs at least $`2^{M - j - 1} L`$ times, its difference column lies in this
column space, meaning

```math
(I_w - I_{v_0})(f) = \varphi_w\bigl((I_{v_1} - I_{v_0})(f), \ldots, (I_{v_j} - I_{v_0})(f)\bigr).
```

There are at most $`2^{j + 2}`$ patterns in $`\{0, 1\}^{j + 2}`$, so fewer than
$`2^{j + 2} \cdot 2^{M - j - 1} L = 2^{M + 1} L`$ edges can violate this
identity for a given $`w`$. Consequently, if two vertices $`w`$ and $`w'`$ share
the same functional $`\varphi_w = \varphi_{w'}`$, their rows $`I_w`$ and
$`I_{w'}`$ agree everywhere except possibly at the exception edges of $`w`$ or
$`w'`$, so $`b(w, w') \le 2^{M + 2} L`$. Since there are at most
$`2^j \le 2^{M - 1}`$ possible functionals and $`n - (j + 1) \ge n - M`$
remaining vertices, pigeonhole yields a group of at least
$`(n - M) / 2^{M - 1} \ge n / 2^M`$ vertices with pairwise distances at most
$`2^{M + 2} L`$, giving the second statement. $`\square`$

We now classify every Case 2 edge by applying Lemma 1 twice to its cluster
$`U^{(0)}`$ (which has size at least $`r / M`$ and pairwise distances at most
$`4 r^{75}`$):

1. **First application ($`L = r^{20}`$).** If the first statement holds, we test
   those $`M + 1`$ vertices (**class C**). Otherwise the second statement gives
   a subset $`U^{(1)} \subseteq U^{(0)}`$ of at least $`c_1 r`$ vertices with
   pairwise distances $`O(r^{20})`$.
2. **Second application ($`L = \lceil r^{1/20} \rceil`$).** Apply Lemma 1 to
   $`U^{(1)}`$. If the first statement holds, we test those $`M + 1`$ vertices
   (**class B**, block type). Otherwise the second statement gives a subset
   $`U^{(2)} \subseteq U^{(1)}`$ of at least $`c_2 r`$ vertices with pairwise
   distances $`O(r^{1/20})`$. If the difference matrix of $`U^{(2)}`$ has rank
   at least $`K`$, we test $`U^{(2)}`$ (**class B**, high-rank type).
3. **Rank reduction (class A).** It remains that $`U^{(2)}`$ has rank strictly
   less than $`K`$. Set $`U = U^{(2)}`$ and $`c = c_2`$. As long as some edge
   $`f \in W(U)`$ contains fewer than $`c r / (2K)`$ vertices of $`U`$, or
   misses fewer than $`c r / (2K)`$ vertices of $`U`$, delete the vertices of
   $`U`$ on the smaller side (either $`U \cap f`$ or $`U \setminus f`$).
   Before each of the first $`K`$ deletions, more than
   $`c r - K \cdot c r / (2K) = c r / 2`$ vertices survive, so the larger side
   is nonempty. Picking the base vertex $`v_0`$ from the surviving vertices, the
   new difference matrix is a row-submatrix of the old one in which column $`f`$
   has become identically zero (having been nonzero before). Its rank therefore
   strictly drops at every deletion. Thus fewer than $`K`$ deletions occur,
   leaving a test $`U`$ (**class A**) of more than $`c r / 2`$ vertices.

We now verify the support bounds for all four classes of *first-stage tests*
using (2):

- In **class A**, rank is below $`K = O(\log r)`$ and distances are
  $`O(r^{1/20})`$, so $`|W(U)| \le K \cdot O(r^{1/20}) \le r^{1/10}`$.
- In **class B**, either rank is $`M`$ with distances $`O(r^{20})`$ (giving
  $`|W(U)| \le M \cdot O(r^{20}) \le r^{22}`$), or rank is below $`r`$ with
  distances $`O(r^{1/20})`$ (giving $`|W(U)| \le O(r^{21/20}) \le r^{22}`$).
- In **class C**, rank is $`M`$ and distances are at most $`4 r^{75}`$, giving
  $`|W(U)| \le 4 M r^{75} \le r^{77}`$.
- In **class D**, each edge in $`W(U)`$ is incident to one of the $`M + 1`$
  vertices of $`U`$, each of degree at most $`2 t_e < 2 r^{100}`$, giving
  $`|W(U)| \le 2(M + 1) r^{100} \le r^{101}`$. Choosing any base vertex
  $`v_0 \in U`$, the private edges of each remaining vertex
  $`v \in U \setminus \{v_0\}`$ form a block of size at least
  $`0.98\, t_e > r^{75} / 2`$ whose difference column is a standard basis
  vector, so these $`M`$ blocks are independent.

| Class | $`\lvert W(U) \rvert`$ at most | Structure |
| :---- | :----------------------------- | :-------- |
| A | $`r^{1/10}`$ | Rank below $`K`$; $`\lvert U \rvert > c r / 2`$; every $`f \in W(U)`$ splits $`U`$ into two parts of size at least $`c r / (2K)`$. |
| B | $`r^{22}`$ | Rank at least $`K`$, or $`M`$ independent blocks of size at least $`r^{1/20}`$. |
| C | $`r^{77}`$ | $`M`$ independent blocks of size at least $`r^{20}`$. |
| D | $`r^{101}`$ | $`M`$ independent blocks of size at least $`r^{75} / 2`$. |

## Keeping few tests

Each edge considered above produced at most one first-stage test. Process these
first-stage tests in the order A, B, C, D. Whenever we keep a test $`U`$, we
discard all later tests whose underlying edge contains $`U`$. This is harmless:
if the sums on $`U`$ are not all equal, then no edge containing $`U`$ can be
monochromatic.

**Lemma 2.** Among the kept first-stage tests, every edge $`f \in E`$ belongs to
the support of at most $`r^{1/5}`$ tests of class A, at most $`r^{24}`$ tests of
class A or B, and at most $`r^{103}`$ tests in total.

*Proof.* Fix one of the four classes and a vertex $`v \in V`$, and let $`U`$ be
the first kept test of this class that contains $`v`$ (if any). Every later kept
test of this class containing $`v`$ comes from a distinct edge $`e'`$ that
contains $`v`$, yet does not contain all of $`U`$ (otherwise its test would have
been discarded when we kept $`U`$). Thus $`e' \in W(U)`$. It follows that $`v`$
belongs to at most $`1 + |W(U)|`$ kept tests of this class.

Now fix an edge $`f \in E`$. Any test $`U`$ with $`f \in W(U)`$ intersects $`f`$
in at least one vertex. Summing $`1 + |W(U)|`$ over the $`r`$ vertices of $`f`$
and using the table bounds gives at most $`r(1 + r^{22})`$ kept tests of class
B, at most $`r(1 + r^{77})`$ of class C, and at most $`r(1 + r^{101})`$ of class
D whose supports contain $`f`$.

For class A, every kept test $`U`$ with $`f \in W(U)`$ contains at least
$`c r / (2K)`$ vertices of $`f`$. Double-counting incidences between vertices of
$`f`$ and kept class-A tests with $`f \in W(U)`$ shows that their number is at
most

```math
\frac{r (1 + r^{1/10})}{c r / (2K)} = \frac{2K (1 + r^{1/10})}{c} \le r^{1/5}.
```

Adding the bounds across classes yields at most
$`r^{1/5} + r(1 + r^{22}) \le r^{24}`$ for classes A and B, and at most
$`r^{103}`$ in total. $`\square`$

From now on, a *first-stage test* means one of the kept tests of classes A–D.

## Undecided edges

We label the edges of $`H`$ in stages using a nested chain of *undecided* edge
sets $`E \supset R_1 \supset R_2 \supset \cdots`$, where $`R_j`$ is the set of
edges whose labels remain undecided after stage $`j`$. Their target densities
are

```math
p_1 = r^{-70}, \qquad p_2 = r^{-90}, \qquad p_{j + 1} = p_j^2 \quad (j \ge 2).
```

Set $`T_j = p_j^{-10/9}`$ for $`j \ge 2`$, so that $`T_2 = r^{100}`$ and
$`T_{j + 1} = T_j^2`$. The labeling proceeds according to this schedule:

| Stage | Tests settled | Edges decided |
| :---- | :------------ | :------------ |
| $`1`$ | First-stage tests (classes A–D) | $`E \setminus R_1`$ |
| $`2`$ | All pair tests | $`R_1 \setminus R_2`$ |
| $`j + 1`$ ($`j \ge 2`$) | Separated sets with $`T_j \le t_e < T_{j + 1}`$ | $`R_j \setminus R_{j + 1}`$ |

To construct $`R_2, R_3, \ldots`$ deterministically without losing uniformity
(and later to round fractional labels for the pair tests), we use a classic
rounding theorem [[3]][ref].

**Lemma 3** [[3]][ref]. Let $`\mathcal{X}`$ be a finite family of subsets of a
finite set $`Y`$ such that every element of $`Y`$ belongs to at most $`\Delta`$
members of $`\mathcal{X}`$. Given weights $`|\omega_f| \le 1`$
and fractional values $`z_f \in [0, 1]`$ for $`f \in Y`$, there exist
$`y_f \in \{0, 1\}`$ such that $`y_f = z_f`$ whenever $`z_f \in \{0, 1\}`$ and

```math
\Bigl| \sum_{f \in X} \omega_f (y_f - z_f) \Bigr| \le \Delta
  \qquad \text{for all } X \in \mathcal{X}.
```

*Proof.* We induct on the number $`F`$ of *fractional* coordinates, those with
$`0 < z_f < 1`$. If $`F = 0`$, take $`y = z`$. Suppose $`F > 0`$, and let
$`\mathcal{X}_{\mathrm{big}}`$ be the subfamily of sets in $`\mathcal{X}`$
containing more than $`\Delta`$ fractional coordinates. Counting incidences
between $`\mathcal{X}_{\mathrm{big}}`$ and the $`F`$ fractional coordinates
gives

```math
(\Delta + 1) |\mathcal{X}_{\mathrm{big}}| \le \Delta F < (\Delta + 1) F,
```

so $`|\mathcal{X}_{\mathrm{big}}| < F`$. The homogeneous linear system requiring
$`\sum_{f \in X} \omega_f d_f = 0`$ for every
$`X \in \mathcal{X}_{\mathrm{big}}`$ (with $`d_f = 0`$ on non-fractional
coordinates) therefore has a nonzero solution $`d`$. Moving $`z`$ along the line
$`z + t d`$ until some fractional coordinate hits $`0`$ or $`1`$ yields a point
$`z' \in [0, 1]^Y`$ with strictly fewer fractional coordinates and identical
weighted sums on every $`X \in \mathcal{X}_{\mathrm{big}}`$.

By induction, $`z'`$ rounds to $`y \in \{0, 1\}^Y`$ fixing all non-fractional
coordinates of $`z'`$ (hence also those of $`z`$). For
$`X \in \mathcal{X}_{\mathrm{big}}`$, the sum over $`X`$ changes by the same
amount from $`z`$ as from $`z'`$, which is at most $`\Delta`$. For
$`X \notin \mathcal{X}_{\mathrm{big}}`$, at most $`\Delta`$ coordinates in $`X`$
are fractional in $`z`$, and each changes by at most $`1`$ with weight at most
$`1`$, so the sum again changes by at most $`\Delta`$. $`\square`$

**Lemma 4** (nested undecided sets). There exist sets
$`E \supset R_1 \supset R_2 \supset \cdots`$ such that every test of class A or
B has at most one edge of $`R_1`$ in its support, and such that

```math
\tfrac12 p_j |X| - O(r^2) \le |R_j \cap X| \le 2 p_j |X| + O(r^2) \tag{3}
```

for every $`j \ge 1`$ and every tracked set $`X`$, where the tracked sets are:
every $`I_v`$, every intersection $`I_u \cap I_v`$ ($`u \ne v`$), every
symmetric difference $`I_u \mathbin{\triangle} I_v`$ of a pair test, and (for
$`j = 1`$ only) the support $`W(U)`$ of every first-stage test.

*Proof.* First count how many tracked sets contain a fixed edge $`f \in E`$: it
lies in $`r`$ sets $`I_v`$, in $`\binom{r}{2}`$ intersections $`I_u \cap I_v`$,
and in at most $`100 M r^2`$ pair-test symmetric differences, for a total of
$`\Delta \le r + \binom{r}{2} + 100 M r^2 = O(r^2)`$ sets of the first three
kinds. By Lemma 2, $`f`$ also lies in at most $`r^{103}`$ first-stage supports.

*Constructing $`R_1`$.* Place each edge of $`E`$ into $`R_1`$ independently with
probability $`p_1 = r^{-70}`$. Partition each tracked set $`X`$ (of all four
kinds) into disjoint *chunks* of size $`r^{72}`$ and at most one *remainder* of
size less than $`r^{72}`$. Because the chunks and remainder of a given $`X`$ are
disjoint, each edge $`f`$ belongs to at most $`\Delta + r^{103} \le r^{104}`$
chunks and remainders in total. We avoid two types of bad events:

- *Class A/B pair events:* two distinct edges from the support of the same test
  of class A or B both enter $`R_1`$. Each such event has probability
  $`p_1^2 = r^{-140}`$. By Lemma 2 and the support table, a given edge belongs
  to at most $`r^{24} \cdot r^{22} = r^{46}`$ such pairs.
- *Chunk and remainder events:* a chunk has fewer than $`r^2 / 2`$ or more than
  $`2 r^2`$ edges in $`R_1`$, or a remainder has more than $`2 r^2`$ edges in
  $`R_1`$. The expected count in a chunk is $`p_1 r^{72} = r^2`$ (and smaller in
  a remainder, which can be padded with dummy variables to size $`r^{72}`$), so
  by Chernoff's bound each such event has probability at most
  $`2 \mathrm{e}^{-r^2 / 12}`$.

Every bad event depends on at most $`r^{72}`$ edges. Therefore, for any bad
event, the probabilities of all bad events sharing an edge with it sum to at
most

```math
r^{72} \bigl( r^{46} \cdot r^{-140} + r^{104} \cdot 2 \mathrm{e}^{-r^2 / 12} \bigr)
  = r^{-22} + 2 r^{176} \mathrm{e}^{-r^2 / 12} \le \tfrac14.
```

By the Lovász local lemma [[2, Corollary 6.1.10]][ref], there is a choice of
$`R_1`$ avoiding all bad events. Summing the bounds over the chunks and
remainder of each tracked set $`X`$ gives (3) for $`j = 1`$ with error term at
most $`2 r^2`$.

*Constructing $`R_{j + 1}`$ from $`R_j`$.* Given $`R_j`$, apply Lemma 3 on the
ground set $`Y = R_j`$ to the family of sets $`X \cap R_j`$ for all $`X`$ of the
first three kinds (each edge is in at most $`\Delta`$ of them), with weights
$`\omega_f = 1`$ and uniform fractional values $`z_f = p_{j + 1} / p_j`$. Let
$`R_{j + 1} = \{f \in R_j : y_f = 1\}`$. Then for every tracked set $`X`$ of the
first three kinds,

```math
\Bigl| |R_{j + 1} \cap X| - \frac{p_{j + 1}}{p_j} |R_j \cap X| \Bigr| \le \Delta.
```

Since $`p_{j + 1} / p_j \le \frac12`$ for every $`j \ge 1`$, an immediate
induction preserves the additive error bound $`2 \Delta = O(r^2)`$ (starting
from $`2 r^2 \le 2 \Delta`$ at $`j = 1`$, since
$`\frac12 (2 \Delta) + \Delta = 2 \Delta`$). Thus (3) holds with a uniform
$`O(r^2)`$ error for all $`j \ge 1`$. $`\square`$

### Anticoncentration

We will repeatedly use the Littlewood–Offord inequality in the following form.
Let $`\xi`$ be a sum of $`h \ge 1`$ independent random variables, each taking
two real values at distance at least $`\delta > 0`$ with equal probability
$`\frac12`$. Then for every closed interval $`[a, a + w]`$ of length
$`w \ge 0`$,

```math
\Pr\bigl(\xi \in [a, a + w]\bigr) \le \frac{1}{\sqrt{h}} \left(1 + \frac{w}{\delta}\right).
\tag{4}
```

Indeed, by the antichain proof [[4]][ref], for any half-open interval
$`[u, u + \delta)`$, the subsets of terms taking their larger value that land
$`\xi`$ inside $`[u, u + \delta)`$ form an antichain (adding a larger value
shifts $`\xi`$ by at least $`\delta`$). By Sperner's theorem, the probability
is at most $`2^{-h} \binom{h}{\lfloor h / 2 \rfloor} \le 1 / \sqrt{h}`$.
Covering $`[a, a + w]`$ by $`1 + \lfloor w / \delta \rfloor`$ such half-open
intervals gives (4).

## The first stage

**Lemma 5.** There is a labeling $`x : E \setminus R_1 \to \{1, 2\}`$ such that
every first-stage test (classes A–D) passes, regardless of how the edges in
$`R_1`$ are later labeled from $`\{1, 2\}`$.

Choose the labels on $`E \setminus R_1`$ independently and uniformly from
$`\{1, 2\}`$; we call a random label with this distribution *fair*. Number the
first-stage tests as $`1, 2, \ldots`$, and write $`U_i`$ and $`W_i`$ for the
vertex set and support of test $`i`$. Let $`B_i`$ be the bad event that test
$`i`$ fails for *some* labeling of $`R_1`$ in $`\{1, 2\}`$; note that $`B_i`$
depends only on the labels in $`W_i \setminus R_1`$. Assign each test a target
probability bound

```math
q_i = \begin{cases}
8 / |U_i| & \text{if test } i \text{ has class A}, \\ 
r^{-300} & \text{if test } i \text{ has class B, C, or D},
\end{cases}
\qquad
\rho = \max_{f \in E} \sum_{i :\, f \in W_i} q_i.
```

In class A we have $`|U_i| > c r / 2`$, so Lemma 2 gives

```math
\rho \le r^{1/5} \cdot \frac{16}{c r} + r^{103} \cdot r^{-300} = O(r^{-4/5}).
```

For any set $`S`$ of first-stage tests, let
$`E_S = \bigcap_{j \in S} \overline{B_j}`$ be the event that all tests in $`S`$
avoid failure, and let $`\Pr_S(\cdot) = \Pr(\cdot \mid E_S)`$. We prove by
induction on $`|S|`$ that $`\Pr(E_S) > 0`$ and

```math
\Pr\nolimits_S(B_i) \le q_i \qquad \text{for all } i \notin S. \tag{5}
```

Taking $`S`$ to be the set of all first-stage tests then proves Lemma 5.

The positivity $`\Pr(E_S) > 0`$ is clear for $`S = \varnothing`$; for
$`|S| \ge 1`$, pick any $`j \in S`$ and apply induction to
$`S_0 = S \setminus \{j\}`$, giving
$`\Pr(E_S) = \Pr(E_{S_0})(1 - \Pr_{S_0}(B_j)) \ge \Pr(E_{S_0})(1 - q_j) > 0`$.
It remains to fix $`S`$ and $`i \notin S`$ and prove (5).

**Omitting conditions.** We repeatedly pass from $`S`$ to a subset
$`S' \subseteq S`$. If $`\sum_{j \in S \setminus S'} q_j \le \frac12`$, then for
every event $`B`$,

```math
\Pr\nolimits_S(B) \le 2 \Pr\nolimits_{S'}(B). \tag{6}
```

This is trivial when $`S' = S`$. When $`S' \subsetneq S`$, the induction
hypothesis applies to $`S'`$, so a union bound gives
$`\Pr_{S'}(\bigcup_{j \in S \setminus S'} B_j) \le \sum_{j \in S \setminus S'} q_j \le \frac12`$,
whence $`\Pr_{S'}(E_S) \ge \frac12`$ and
$`\Pr_S(B) = \Pr_{S'}(B \cap E_S) / \Pr_{S'}(E_S) \le 2 \Pr_{S'}(B)`$.

Notice also that if $`S'`$ omits every test whose support meets a chosen set of
*reserved* edges in $`E \setminus R_1`$, then the condition $`E_{S'}`$ does not
depend on those reserved edges. Hence under $`\Pr_{S'}`$, even after revealing
all other labels in $`E \setminus R_1`$, the reserved labels remain independent
and fair.

### Classes A and B

By Lemma 4, at most one edge of $`W_i`$ belongs to $`R_1`$, so at most $`2`$
labelings of $`W_i \cap R_1`$ can occur.

**Full rank.** Suppose test $`i`$ has class A with rank $`k < K`$, or class B
with rank at least $`k = K`$. Choose $`k`$ linearly independent columns of the
difference matrix of $`U_i`$ (which span its column space in class A). Reserve
the edges among these $`k`$ columns that lie outside $`R_1`$; there are
$`k' \ge k - 1`$ of them. Let $`S' \subseteq S`$ omit all tests whose support
contains a reserved edge. The omitted weights sum to at most
$`k' \rho \le K \rho = o(1) \le \frac12`$.

Reveal all labels in $`E \setminus R_1`$ outside the reserved set, and fix one
of the at most $`2`$ labelings of $`W_i \cap R_1`$. For all vertex sums on
$`U_i`$ to coincide, the $`k'`$ reserved labels must satisfy a linear system
whose columns are linearly independent, which has at most one solution. By a
union bound over the at most $`2`$ choices on $`W_i \cap R_1`$,

```math
\Pr\nolimits_{S'}(B_i) \le 2 \cdot 2^{-k'} \le 4 \cdot 2^{-k}. \tag{7}
```

In class A, because $`H`$ is twin-free, the incidence rows $`I_v`$
($`v \in U_i`$) are pairwise distinct. They remain pairwise distinct when
restricted to the $`k`$ chosen columns: if two vertices agreed on those $`k`$
columns, their difference row would vanish on a basis of the column space and
hence on every column. Therefore $`2^k \ge |U_i|`$, so (7) is at most
$`4 / |U_i|`$. In class B, (7) is at most $`4 \cdot 2^{-K} \le 4 r^{-400}`$. In
both cases, (6) yields (5).

**Blocks in class B.** Suppose test $`i`$ has class B with $`M`$ independent
blocks of size at least $`r^{1/20}`$. In each block, reserve
$`h_B = \lfloor r^{1/20} / 2 \rfloor`$ edges outside $`R_1`$ (possible since
$`|W_i \cap R_1| \le 1`$), and omit from $`S`$ all tests whose support contains
a reserved edge. The omitted weights sum to at most
$`M h_B \rho = O(r^{1/20 - 4/5}) = o(1)`$.

Reveal all other labels in $`E \setminus R_1`$. Let
$`\xi = (\xi_1, \ldots, \xi_M) \in \mathbb{R}^M`$ be the vector of sums of the
$`h_B`$ reserved labels in each block. The vector of vertex-sum differences
$`(s(v) - s(v_0))_{v \in U_i \setminus \{v_0\}}`$ takes the form

```math
A \xi + \text{const}, \tag{8}
```

where the columns of $`A`$ are the $`M`$ linearly independent difference columns
of the blocks. Because $`A`$ is an invertible $`M \times M`$ matrix, each of the
at most $`2`$ choices on $`W_i \cap R_1`$ determines a unique value of $`\xi`$
at which test $`i`$ fails. Since the entries of $`\xi`$ are independent sums of
$`h_B`$ fair labels, (4) (with $`w = 0`$, $`\delta = 1`$) gives
$`\Pr_{S'}(B_i) \le 2 \cdot h_B^{-M/2} = O(r^{-1/40})^M = O(r^{-500}) = o(r^{-300})`$.
By (6) we obtain (5).

### Classes C and D

Tests of classes C and D have much larger supports than classes A and B, so we
cannot omit all class-A tests touching our reserved edges (their $`q_j`$ weights
would exceed $`\frac12`$). Instead, we omit only classes B, C, and D, and space
out the reserved edges so that no class-A test touches two of them.

**Margin for undecided edges.** Assign every edge in $`R_1`$ the temporary label
$`1`$. By (3) and the support table, the number of undecided edges in $`W_i`$ is
$`|W_i \cap R_1| \le 2 p_1 |W_i| + O(r^2) \le J`$, where

```math
J = \begin{cases}
r^8 & \text{in class C } (|W_i| \le r^{77}), \\ 
r^{32} & \text{in class D } (|W_i| \le r^{101}).
\end{cases}
```

Changing each edge of $`W_i \cap R_1`$ from $`1`$ to $`1`$ or $`2`$ shifts any
vertex-sum difference by at most $`J`$. Thus if $`B_i`$ occurs, then under the
temporary label $`1`$ on $`R_1`$, every coordinate of the difference vector (8)
lies in $`[-J, J]`$.

**Reserved edges with disjoint class-A neighborhoods.** Set $`h = r^{18}`$ in
class C and $`h = r^{68}`$ in class D. For any edge $`f \in E`$, define its
class-A neighborhood

```math
N_A(f) = \{f\} \cup \bigcup_{\substack{j \text{ in class A} \\ f \in W_j}} W_j.
```

By Lemma 2 and the class-A support bound,
$`|N_A(f)| \le 1 + r^{1/5} r^{1/10} = 1 + r^{3/10}`$. Moreover,
$`g \in N_A(f)`$ if and only if $`f \in N_A(g)`$, so two neighborhoods
$`N_A(f)`$ and $`N_A(g)`$ intersect only when
$`g \in \bigcup_{x \in N_A(f)} N_A(x)`$. Choosing one reserved edge therefore
excludes at most $`(1 + r^{3/10})^2`$ other edges. Since
$`J + M h (1 + r^{3/10})^2`$ is far smaller than the minimum block size
($`r^{20}`$ in class C and $`r^{75} / 2`$ in class D), we can greedily reserve
$`h`$ edges outside $`R_1`$ in each of the $`M`$ blocks such that the $`M h`$
sets $`N_A(f)`$ are pairwise disjoint.

Let $`S' \subseteq S`$ be obtained by omitting all tests of classes B, C, and D
whose support contains a reserved edge. By Lemma 2, the omitted weights sum to
at most $`M h \cdot r^{103} \cdot r^{-300} \le M r^{68 + 103 - 300} = o(1)`$, so
(6) applies.

Now condition on any realization of all *unreserved* labels in
$`E \setminus R_1`$ that is consistent with $`E_{S'}`$. Every remaining test
$`j \in S'`$ touching a reserved edge $`f`$ has class A, so
$`W_j \subseteq N_A(f)`$, which contains no other reserved edge. Consequently,
every condition in $`S'`$ constrains at most one reserved edge. Under
$`\Pr_{S'}`$ given the unreserved labels, the reserved labels are therefore
mutually independent, and each reserved edge $`f`$ is either:

- *fair* (both $`1`$ and $`2`$ satisfy all constraints in $`S'`$, so each has
  conditional probability $`\frac12`$), or
- *forced* (only one of $`1`$ or $`2`$ satisfies $`S'`$, so its label is fixed).

We bound $`\Pr_{S'}(B_i)`$ by splitting into two events.

**Case 1: Every block has at least $`h / 2`$ fair reserved edges.** Condition on
the unreserved labels (and hence also on the forced reserved labels). Let
$`\xi \in \mathbb{R}^M`$ be the vector of sums of the *fair* reserved labels in
the $`M`$ blocks. Under temporary value $`1`$ on $`R_1`$, the event $`B_i`$
forces $`A \xi + \text{const} \in [-J, J]^M`$, so $`\xi`$ lies in a translate of
$`A^{-1}([-J, J]^M)`$. Since $`A`$ is an invertible $`M \times M`$ matrix with
entries in $`\{-1, 0, 1\}`$ and $`M`$ is fixed, there are only finitely many
possibilities for $`A`$, so each coordinate $`\xi_m`$ must fall in a fixed
interval of length $`O(J)`$. As the coordinates of $`\xi`$ are independent sums
of at least $`h / 2`$ fair labels, (4) bounds the conditional probability of
$`B_i`$ by

```math
O\!\left(\frac{J}{\sqrt{h}}\right)^M \le O(r^{-1})^M = o(r^{-300}),
```

since $`J / \sqrt{h} = r^8 / r^9 = r^{-1}`$ in class C and
$`r^{32} / r^{34} = r^{-2}`$ in class D.

**Case 2: Some block has at least $`h / 2`$ forced reserved edges.** Under
$`\Pr_{S'}`$, a reserved edge $`f`$ is forced if and only if *flipping* its
label (swapping $`1`$ and $`2`$) causes $`B_j`$ to occur for some class-A test
$`j \in S'`$ with $`f \in W_j`$; call such a $`j`$ a *witness* for $`f`$.

Set $`l = 600`$. Fix $`l`$ distinct reserved edges $`f_1, \ldots, f_l`$ and
candidate class-A witnesses $`j_1, \ldots, j_l \in S'`$ with
$`f_m \in W_{j_m}`$. We claim that

```math
\Pr\nolimits_{S'}\bigl(\text{for each } m \in \{1, \ldots, l\},\ B_{j_m}
  \text{ occurs after flipping } x_{f_m}\bigr)
  \le 2 \prod_{m = 1}^{l} q_{j_m}. \tag{9}
```

To prove (9), note that the supports $`W_{j_m} \subseteq N_A(f_m)`$ are pairwise
disjoint. For each $`m`$, just as in the full-rank argument for class A, choose
$`k_m`$ spanning independent columns of the difference matrix of $`U_{j_m}`$ and
let $`P_m \subseteq W_{j_m} \setminus R_1`$ be the $`k'_m \ge k_m - 1`$ edges
among them outside $`R_1`$. Since $`2^{k_m} \ge |U_{j_m}| > c r / 2`$, we have
$`k_m \ge 2`$ and hence $`P_m \ne \varnothing`$. Let $`S'' \subseteq S'`$ omit
all tests whose support meets $`\bigcup_{m = 1}^{l} P_m`$. Every witness
$`j_m`$ is omitted, so $`|S''| < |S'| \le |S|`$, and the omitted weights sum to
at most $`l K \rho = o(1) \le \frac12`$. Applying the induction hypothesis to
$`S''`$ gives $`\Pr_{S'}(\cdot) \le 2 \Pr_{S''}(\cdot)`$ by the same argument
as (6).

Now condition on all labels in
$`(E \setminus R_1) \setminus \bigcup_{m=1}^{l} P_m`$. Under $`\Pr_{S''}`$, the
label tuples on $`P_1, \ldots, P_l`$ are independent and fair. Because the
supports $`W_{j_m}`$ are pairwise disjoint, the $`m`$th event in (9) depends
only on the labels in $`P_m`$, so these $`l`$ events are conditionally
independent. Whether $`f_m`$ lies in $`P_m`$ (so flipping $`x_{f_m}`$ permutes
the uniform distribution on $`\{1, 2\}^{P_m}`$) or outside $`P_m`$ (so flipping
$`x_{f_m}`$ merely shifts the constant term of the linear system), the bound (7)
still applies and gives conditional probability at most
$`4 / |U_{j_m}| \le q_{j_m}`$. Multiplying over $`m = 1, \ldots, l`$ and
passing back from $`S''`$ to $`S'`$ proves (9).

Summing (9) over all possible witness tuples $`(j_1, \ldots, j_l)`$ gives

```math
\Pr\nolimits_{S'}(f_1, \ldots, f_l \text{ are all forced})
  \le 2 \prod_{m = 1}^{l} \biggl(\sum_{j :\, f_m \in W_j} q_j\biggr)
  \le 2 \rho^l.
```

Fix one of the $`M`$ blocks, and let $`F`$ be the number of forced reserved
edges among its $`h`$ reserved edges. If $`F \ge h / 2`$, then a uniformly
random $`l`$-element subset of those $`h`$ reserved edges consists entirely of
forced edges with probability at least
$`\binom{\lceil h / 2 \rceil}{l} / \binom{h}{l} \ge \bigl(\frac12 - \frac{l}{h}\bigr)^l \ge 3^{-l}`$.
Averaging the previous bound over all $`\binom{h}{l}`$ subsets and applying
Markov's inequality gives
$`\Pr_{S'}(F \ge h / 2) \le 2 (3 \rho)^l`$. By a union bound over the $`M`$
blocks, Case 2 occurs with probability at most

```math
2 M (3 \rho)^l = O(r^{-4 l / 5}) = O(r^{-480}) = o(r^{-300}).
```

Combining Cases 1 and 2 and applying (6) gives
$`\Pr_S(B_i) \le r^{-300} = q_i`$, completing the induction and the proof of
Lemma 5. $`\square`$

## The pair tests

With the labels on $`E \setminus R_1`$ now fixed, we settle all pair tests using
the edges in $`R_1 \setminus R_2`$. We first pick continuous labels in
$`[1, 2]`$ with a large separation margin via Lemma 6, and then round them to
$`\{1, 2\}`$ using Lemma 3.

**Lemma 6** [[5]][ref]. Let $`u_1, \ldots, u_m`$ be nonzero vectors in a real
inner product space, and let $`c_i \in \mathbb{R}`$ and $`w_i > 0`$ for each
$`i`$. Set $`\lambda_i = w_i / |u_i|^2`$. Then there exist signs
$`\varepsilon_i \in \{-1, 1\}`$ such that
$`z = \sum_{i = 1}^{m} \varepsilon_i \lambda_i u_i`$ satisfies
$`|u_i \cdot z - c_i| \ge w_i`$ for all $`i`$.

*Proof.* Choose $`\varepsilon \in \{-1, 1\}^m`$ maximizing
$`\Phi(\varepsilon) = |z|^2 - 2 \sum_{j = 1}^{m} \varepsilon_j \lambda_j c_j`$.
Flipping $`\varepsilon_i`$ to $`-\varepsilon_i`$ replaces $`z`$ by
$`z - 2 \varepsilon_i \lambda_i u_i`$ and increases $`\Phi`$ by

```math
-4 \varepsilon_i \lambda_i (u_i \cdot z - c_i) + 4 \lambda_i^2 |u_i|^2 \le 0.
```

Dividing by $`4 \lambda_i > 0`$ gives
$`\varepsilon_i (u_i \cdot z - c_i) \ge \lambda_i |u_i|^2 = w_i`$, and hence
$`|u_i \cdot z - c_i| \ge w_i`$. $`\square`$

**Lemma 7.** Given any fixed labels on $`E \setminus R_1`$, there is a labeling
$`x : R_1 \setminus R_2 \to \{1, 2\}`$ such that every pair test passes,
regardless of how the edges in $`R_2`$ are later labeled from $`\{1, 2\}`$.

*Proof.* Assign every edge in $`R_2`$ the temporary label $`1`$. Parametrize
fractional labels on $`R_1 \setminus R_2`$ as $`x_f = \frac12 (3 + z_f)`$ with
$`z_f \in [-1, 1]`$ (so $`x_f \in [1, 2]`$).

Order each pair test $`\{u, v\}`$ arbitrarily as $`(u, v)`$. For the $`i`$th
pair test, let $`X = I_u \mathbin{\triangle} I_v`$ and $`b = |X| \ge r^{75}`$.
Collecting all fixed terms (from $`E \setminus R_1`$, temporary labels on
$`R_2`$, and the constant $`\frac32`$ part of $`x_f`$) into $`-c_i`$, we can
write

```math
s(u) - s(v) = u_i \cdot z - c_i,
```

where the vector $`u_i \in \mathbb{R}^{R_1 \setminus R_2}`$ has entry
$`+\frac12`$ on $`(I_u \setminus I_v) \cap (R_1 \setminus R_2)`$, entry
$`-\frac12`$ on $`(I_v \setminus I_u) \cap (R_1 \setminus R_2)`$, and $`0`$
elsewhere. Let $`n_i = |X \cap R_2|`$ be the number of still-undecided edges
affecting pair $`i`$. Because $`p_1 b \ge r^5 \gg r^2`$ and
$`p_2 b = r^{-20} p_1 b`$, inequality (3) gives

```math
n_i \le 2 p_2 b + O(r^2), \qquad
|u_i|^2 = \tfrac14 |X \cap (R_1 \setminus R_2)|
  = \tfrac14 \bigl(|X \cap R_1| - |X \cap R_2|\bigr)
  \ge \tfrac{1}{12} p_1 b.
```

Apply Lemma 6 with margin $`w_i = n_i + 2r + 1`$. The resulting coefficients
satisfy

```math
\lambda_i = \frac{w_i}{|u_i|^2}
  = O\!\left(\frac{p_2}{p_1} + \frac{r^2}{p_1 b}\right)
  = O(r^{-20} + r^{-3}) = O(r^{-3}).
```

Every edge $`f \in R_1 \setminus R_2`$ has a nonzero entry ($`\pm \frac12`$) in
at most $`100 M r^2`$ vectors $`u_i`$. Hence every coordinate of
$`z = \sum_i \varepsilon_i \lambda_i u_i`$ satisfies
$`|z_f| \le 100 M r^2 \cdot O(r^{-3}) = O(r^{-1}) \le 1`$, so
$`z_f \in [-1, 1]`$ and the continuous labels $`x_f = \frac12 (3 + z_f)`$ lie in
$`[1, 2]`$.

Next, write $`x_f = 1 + \tilde{z}_f`$ where
$`\tilde{z}_f = \frac12 (1 + z_f) \in [0, 1]`$, and apply Lemma 3 on
$`Y = R_1 \setminus R_2`$ to the family
$`\{I_v \cap (R_1 \setminus R_2) : v \in V\}`$ with $`\omega_f = 1`$. Each edge
contains $`r`$ vertices, so $`\Delta = r`$. Replacing $`\tilde{z}_f`$ by the
rounded bits $`y_f \in \{0, 1\}`$ gives integer labels
$`1 + y_f \in \{1, 2\}`$ while changing each vertex sum $`s(v)`$ by at most
$`r`$, and hence each pair difference $`s(u) - s(v)`$ by at most $`2r`$.

After rounding (still with temporary value $`1`$ on $`R_2`$), every pair test
satisfies $`|s(u) - s(v)| \ge w_i - 2r = n_i + 1`$. Changing the $`n_i`$
undecided edges in $`X \cap R_2`$ from $`1`$ to any values in $`\{1, 2\}`$ can
alter $`s(u) - s(v)`$ by at most $`n_i`$, so $`s(u) \ne s(v)`$ remains
guaranteed. $`\square`$

## The separated sets

**Lemma 8.** Let $`j \ge 2`$, and suppose the labels on $`E \setminus R_j`$ are
already fixed. There is a labeling $`x : R_j \setminus R_{j + 1} \to \{1, 2\}`$
such that every separated-set test with $`T_j \le t_e < T_{j + 1}`$ passes,
regardless of how the edges in $`R_{j + 1}`$ are later labeled from
$`\{1, 2\}`$.

*Proof.* Write $`T = T_j \ge r^{100}`$, so $`p = p_j = T^{-9/10}`$,
$`p' = p_{j + 1} = T^{-9/5}`$, and $`T_{j + 1} = T^2`$. Assign every edge in
$`R_{j + 1}`$ the temporary label $`1`$, and choose the labels on
$`R_j \setminus R_{j + 1}`$ independently and uniformly from $`\{1, 2\}`$.

Consider one separated-set test $`U = \{v_0, \ldots, v_M\} \subseteq e`$ with
$`t = t_e \in [T, T^2)`$. We first lower-bound the number of edges in
$`R_j \setminus R_{j + 1}`$ that are private to a given vertex $`v_m \in U`$:

- By (3), $`R_j`$ contains at least $`\frac12 p t - O(r^2)`$ edges of
  $`I_{v_m}`$.
- Because $`U`$ is separated, each of the $`M`$ other vertices of $`U`$ shares
  fewer than $`2 t / (100 M)`$ edges with $`v_m`$, so by (3) it shares at most
  $`2p \cdot \frac{2t}{100 M} + O(r^2)`$ edges with $`v_m`$ inside $`R_j`$.
  Summing over all $`M`$ other vertices removes at most $`0.04\, p t + O(r^2)`$
  edges.
- Since $`d_{v_m} \le 2 t`$, by (3) at most $`4 p' t + O(r^2)`$ edges of
  $`I_{v_m}`$ belong to $`R_{j + 1}`$.

Because $`p t \ge T^{1/10} \ge r^{10}`$ and $`p' / p = T^{-9/10} \le r^{-90}`$,
at least $`p t / 3`$ private edges of $`v_m`$ remain in
$`R_j \setminus R_{j + 1}`$.

Next, for each $`m \in \{1, \ldots, M\}`$, at most
$`|(I_{v_m} \cup I_{v_0}) \cap R_{j + 1}| \le 8 p' t + O(r^2) = J`$ edges in
$`R_{j + 1}`$ can affect $`s(v_m) - s(v_0)`$. If test $`U`$ fails for some
labeling of $`R_{j + 1}`$, then under the temporary value $`1`$ on
$`R_{j + 1}`$, all $`M`$ differences $`s(v_m) - s(v_0)`$ must lie in
$`[-J, J]`$.

Condition on all labels in $`R_j \setminus R_{j + 1}`$ except the private edges
of $`v_1, \ldots, v_M`$. Since the private edge sets of $`v_1, \ldots, v_M`$ are
pairwise disjoint and avoid $`v_0`$, the $`M`$ differences
$`s(v_m) - s(v_0)`$ are conditionally independent, and each is a sum of at least
$`p t / 3`$ fair labels plus a constant. By (4), all $`M`$ differences land in
$`[-J, J]`$ with probability at most

```math
O\!\left(\frac{p' t + r^2}{\sqrt{p t}}\right)^M
  \le O\bigl(T^{-7/20} + T^{-3/100}\bigr)^M \le T^{-M / 100} = T^{-200}.
```

Here we used $`T \le t < T^2`$ (giving
$`p' t / \sqrt{p t} = T^{-27/20} t^{1/2} < T^{-7/20}`$) and
$`r^2 \le T^{1/50}`$ together with $`\sqrt{p t} \ge T^{1/20}`$ (giving
$`r^2 / \sqrt{p t} \le T^{-3/100}`$).

Finally, count dependencies among tests in this stage. Each test $`U`$ depends
on at most $`\sum_{v \in U} d_v \le 2(M + 1) T^2`$ edges. Conversely, if an edge
$`f`$ affects a test $`U \subseteq e`$, then $`f`$ shares a vertex $`v`$ with
$`e`$; since $`e`$ satisfies (1) with $`t_e < T^2`$, we have $`d_v \le 2 T^2`$,
so $`f`$ affects at most $`2 r T^2`$ tests in this stage. Every test therefore
shares an edge with at most $`2(M + 1) T^2 \cdot 2 r T^2 \le T^5`$ others. Since
$`T^5 \cdot T^{-200} \le \frac14`$, the Lovász local lemma
[[2, Corollary 6.1.10]][ref] guarantees a labeling of
$`R_j \setminus R_{j + 1}`$ that passes every test in this stage
simultaneously. $`\square`$

**Proof of Theorem 1.** Fix $`R_1 \supset R_2 \supset \cdots`$ from Lemma 4.
Apply Lemma 5 to label $`E \setminus R_1`$, then Lemma 7 to label
$`R_1 \setminus R_2`$, and then Lemma 8 sequentially for $`j = 2, 3, \ldots`$
until $`T_j`$ exceeds the maximum degree of $`H`$. Assign all remaining edges in
$`R_j`$ arbitrary labels from $`\{1, 2\}`$.

Every edge $`e \in E`$ is now non-monochromatic: either $`e`$ violates (1)
(automatically non-monochromatic), or it contains a tested pair (settled in
stage $`2`$), or it contains a kept first-stage test (settled in stage $`1`$,
whether its own test was kept or discarded), or it has a separated-set test with
$`t_e \ge T_2`$ (settled in stage $`j + 1`$ where $`T_j \le t_e < T_{j + 1}`$).
$`\blacksquare`$

Notably, the twin-free hypothesis enters the entire proof in only one place: to
deduce $`2^k \ge |U_i|`$ in the full-rank argument for class A.

## Lists of two labels

### Bounded lists

**Proof of Theorem 2.** Write each list as $`L(f) = \{\alpha_f, \beta_f\}`$ with
$`1 \le \alpha_f < \beta_f \le C`$ and $`\beta_f - \alpha_f \ge \delta`$. The
proof follows Theorem 1 verbatim, except that constants may now also depend on
$`C`$ and $`\delta`$, with the following adjustments:

- **Degree filter and close vertices.** Since $`d_v \le s(v) \le C d_v`$,
  condition (1) becomes $`t_e \le d_v \le C t_e`$. Replace $`100 M`$ by
  $`100 C M`$ in the definition of close vertices; every vertex is then close to
  at most $`100 C M r`$ others, and every vertex in a separated set of size
  $`M + 1`$ retains at least $`0.99\, t_e`$ private edges. The construction of
  classes A–D and Lemmas 2–4 are otherwise unchanged up to constants.
- **Temporary values.** Assign every undecided edge $`f`$ its smaller list
  element $`\alpha_f`$. Later changing $`x_f`$ to $`\beta_f`$ shifts any sum
  difference by at most $`\beta_f - \alpha_f \le C`$, so $`J`$ is multiplied by
  $`C`$ in classes C and D and in Lemma 8. The polynomial margins in $`r`$ and
  $`T`$ easily absorb this constant factor.
- **First stage.** A linear system with linearly independent columns still has
  at most one solution, a flip swaps $`\alpha_f`$ and $`\beta_f`$, and the
  anticoncentration bound (4) applies directly with gap $`\delta`$.
- **Pair tests.** Parametrize continuous labels on $`R_1 \setminus R_2`$ as
  $`x_f = \frac12 (\alpha_f + \beta_f) + \frac12 (\beta_f - \alpha_f) z_f`$ with
  $`z_f \in [-1, 1]`$. The nonzero entries of $`u_i`$ have absolute value in
  $`[\delta / 2, C / 2]`$, giving $`|u_i|^2 \ge (\delta^2 / 12) p_1 b`$.
  Applying Lemma 6 with $`w_i = C(n_i + 2r + 1)`$ still yields
  $`\lambda_i = O(r^{-3})`$ and $`z_f \in [-1, 1]`$. To round, write
  $`x_f = \alpha_f + (\beta_f - \alpha_f) \tilde{z}_f`$ with
  $`\tilde{z}_f = \frac12 (1 + z_f)`$, and apply Lemma 3 with weights
  $`\omega_f = (\beta_f - \alpha_f) / C \in (0, 1]`$ and $`\Delta = r`$. Each
  vertex sum changes by at most $`C r`$, leaving
  $`|s(u) - s(v)| \ge w_i - 2 C r = C(n_i + 1)`$, while the $`n_i`$ undecided
  edges in $`R_2`$ can alter the difference by at most $`C n_i`$.
  $`\blacksquare`$

### Bounded degrees

**Proof of Theorem 3.** We may assume that $`D`$ is an integer. Because all
vertex degrees are bounded by $`r^D`$, we need no stages, no undecided edges,
and no degree-ratio filter (1): we test every edge of $`H`$ in a single stage.
Set

```math
M = 100 (D + 10), \qquad K = \lceil (D + 10) \log_2 r \rceil.
```

For each edge $`e \in E`$, apply Lemma 1 once to $`U^{(0)} = e`$ with
$`L = \lceil r^{1/20} \rceil`$. Just as in the second application before, this
produces either a test of **class B** (having $`M`$ independent blocks of size
at least $`r^{1/20}`$, or rank at least $`K`$) or, after rank reduction, a test
of **class A** with the same properties as in the table (rank below $`K`$,
$`|U| > c r / 2`$, $`|W(U)| \le r^{1/10}`$, and balanced splits of size at least
$`c r / (2K)`$). Prune redundant tests in the order A, B as before.

In Lemma 2, the class-A bound is unchanged: every edge $`f \in E`$ belongs to at
most $`r^{1/5}`$ kept class-A supports. Moreover, every test whose support
contains $`f`$ comes from an edge meeting $`f`$, and since each of the $`r`$
vertices of $`f`$ has degree at most $`r^D`$, the edge $`f`$ lies in at most
$`r^{D + 1}`$ supports in total.

Choose every label independently and uniformly from its two-element list
$`L(f)`$. Let $`B_i`$ be the event that all offset sums $`b_v + s(v)`$ for
$`v \in U_i`$ are equal. We prove the inductive bound (5) with
$`q_i = 8 / |U_i|`$ in class A and $`q_i = r^{-D - 5}`$ in class B. The load
still satisfies

```math
\rho \le r^{1/5} \cdot O(r^{-1}) + r^{D + 1} \cdot r^{-D - 5} = O(r^{-4/5}).
```

Because there are no undecided edges, the induction step simplifies to the
classes A and B arguments of Lemma 5:

- **Full rank.** Reserving $`k`$ independent columns omits weight at most
  $`K \rho = o(1)`$, and the linear system has at most one solution, so (7)
  improves to $`2^{-k}`$. This is at most $`1 / |U_i|`$ in class A (by
  twin-freeness) and at most $`r^{-D - 10}`$ in class B; multiplying by $`2`$
  via (6) yields (5).
- **Blocks in class B.** Reserving $`\lfloor r^{1/20} / 2 \rfloor`$ edges per
  block omits weight at most $`M r^{1/20} \rho = o(1)`$. The vertex offsets
  $`b_v`$ merely shift the constant term in (8), so failure still forces the
  block-sum vector $`\xi`$ to take a single target value. Applying (4) to a
  one-point interval ($`w = 0`$) makes the gap $`\delta`$ disappear altogether,
  so no uniform gap condition on the lists is needed. Each block hits its target
  with probability $`O(r^{-1/40})`$, giving total conditional probability

```math
O(r^{-1/40})^M = O(r^{-5(D + 10) / 2}) = o(r^{-D - 5}).
```

Multiplying by $`2`$ via (6) completes the induction, so all tests pass
simultaneously. $`\blacksquare`$

## References

1. Maciej Kalkowski, Michał Karoński, and Florian Pfender, "[The 1-2-3
   conjecture for hypergraphs][kkp]," *Journal of Graph Theory* **85** (2017),
   706–715. Numbering follows the arXiv version.
2. Yufei Zhao, [*Probabilistic Methods in Combinatorics*][lll], Chapter 6.
3. József Beck and Tibor Fiala, "['Integer-making' theorems][bf]," *Discrete
   Applied Mathematics* **3** (1981), 1–8.
4. Paul Erdős, "On a lemma of Littlewood and Offord," *Bulletin of the American
   Mathematical Society* **51** (1945), 898–902.
5. Thøger Bang, "A solution of the 'plank problem'," *Proceedings of the
   American Mathematical Society* **2** (1951), 990–993. The argument is
   reproduced in Keith Ball, "[The plank problem for symmetric bodies][ball],"
   Lemma 3.

[ref]: #references
[kkp]: https://arxiv.org/pdf/1308.0611#page=11
[lll]: https://yufeizhao.com/pm/6.pdf#page=3
[bf]: https://doi.org/10.1016/0166-218X(81)90022-6
[ball]: https://arxiv.org/pdf/math/9201218#page=4

## Lean formalization

**Status:** Complete (verified end-to-end with no `sorry`).

[`lean/TwinFreeWeighting.lean`](../../lean/TwinFreeWeighting.lean) proves
Theorem 1 (`twoWeights`), Theorem 2 (`boundedLists`), and Theorem 3
(`polynomialDegrees`), and lists where to find each lemma. The statements are in
[`lean/TwinFreeWeighting/Basic.lean`](../../lean/TwinFreeWeighting/Basic.lean);
for example:

```lean
/-- **Theorem 1** (Conjecture 12 of Kalkowski, Karoński and Pfender). For all
large enough `r`, the labels `{1, 2}` suffice for a twin-free `r`-uniform
hypergraph. -/
def TwoWeights : Prop :=
  ∃ R : ℕ, ∀ r ≥ R, ∀ (α : Type) [Fintype α] (H : Hypergraph α),
    (∀ e ∈ H.edgeSet, e.ncard = r) → TwinFree H →
      ∃ x : H.edgeSet → ℝ, (∀ e, x e = 1 ∨ x e = 2) ∧ IsWeakWeighting H x
```

The formal proof has the same structure as the proof above, but it differs in
these points:

- It proves Theorem 2 directly, and Theorem 1 is the case of the lists
  $`\{1, 2\}`$. So the lemmas are stated for lists of two labels.
- All sizes are compared with powers of a number $`n = 2^m`$ that is close to
  $`r^{1/20}`$, and some constants and exponents are different.
- Redundant tests are discarded within each class separately, so the order of
  the classes does not matter.
- Tests of class A only need a lower bound for $`|U \cap f|`$, not for
  $`|U \setminus f|`$.
