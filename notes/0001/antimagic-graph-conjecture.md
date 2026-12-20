# The Antimagic Graph Conjecture

- [Introduction](#introduction)
- [Survey of known results](#survey-of-known-results)
- [Labels from lists](#labels-from-lists)
- [One extra label](#one-extra-label)
- [Open questions and a proof plan](#open-questions-and-a-proof-plan)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

Let $`G = (V, E)`$ be a finite simple graph with $`m = |E|`$ edges. For any edge
labeling $`\ell : E \to \mathbb{N}`$, define the *vertex sum* at $`v \in V`$ to
be the sum of the labels on the edges incident to $`v`$:

```math
s_\ell(v) = \sum_{e \in E : v \in e} \ell(e).
```

We say that $`\ell`$ is an **antimagic labeling** of $`G`$ if
$`\ell : E \to \{1, 2, \dots, m\}`$ is a bijection and $`s_\ell`$ is injective
on $`V`$—that is, $`s_\ell(u) \neq s_\ell(v)`$ for all distinct $`u, v \in V`$.
A graph that admits an antimagic labeling is called **antimagic**.

> **Antimagic Graph Conjecture** (Hartsfield and Ringel, 1990). *Every finite
> connected simple graph not isomorphic to $`K_2`$ is antimagic.*

Less formally: the edges of any connected graph other than $`K_2`$ can be
numbered from $`1`$ to $`m`$, using each integer once, so that no two vertices
receive the same sum of incident edge labels.

The graph $`K_2`$ is excluded because its two vertices are incident to the same
single edge, forcing $`s_\ell(u) = s_\ell(v) = 1`$. If connectivity is dropped,
the same obstruction excludes any graph with a $`K_2`$ component, and two
isolated vertices would both have the empty sum $`0`$. The conjecture therefore
extends naturally to graphs with no $`K_2`$ component and at most one isolated
vertex.

![Labelings of K2, P4, C5, and K4, with vertex sums](figure1.svg)

*Figure 1. Edge labels and vertex sums.*

[Figure 1](figure1.svg) shows the obstruction on $`K_2`$ alongside three
antimagic labelings:

- On the path $`P_4`$ ($`m = 3`$), the labels $`(1, 3, 2)`$ give the distinct
  vertex sums $`(1, 4, 5, 2)`$. The monotonic labeling $`(1, 2, 3)`$ fails
  because it yields $`(1, 3, 5, 3)`$, repeating $`3`$.
- On the cycle $`C_5`$ ($`m = 5`$), the cyclic labeling $`(1, 2, 3, 4, 5)`$
  gives the sums $`\{3, 5, 6, 7, 9\}`$.
- On the complete graph $`K_4`$ ($`m = 6`$), placing $`1, 2, 3`$ on the edges
  at one vertex and $`4, 5, 6`$ on the remaining triangle gives the sums
  $`\{6, 10, 12, 14\}`$.

Summing $`s_\ell(v)`$ over all vertices counts every edge label twice, once at
each endpoint, so every antimagic labeling satisfies the handshaking identity

```math
\sum_{v \in V} s_\ell(v) = 2 \sum_{e \in E} \ell(e) = 2 \sum_{k=1}^{m} k = m(m + 1).
```

In a *regular* graph every vertex sum has the same number of summands, so
degrees alone cannot separate them. Consider the **Petersen graph**
($`n = 10`$ vertices, $`m = 15`$ edges, $`3`$-regular). Every vertex sum is a
sum of three distinct numbers from $`\{1, \dots, 15\}`$, so it lies in
$`[6, 42]`$, and the ten sums total $`15 \times 16 = 240`$ (average $`24`$).

![Antimagic labeling of the Petersen graph](figure2.svg)

*Figure 2. The Petersen graph.*

The labeling in [Figure 2](figure2.svg) is built in three layers:

1. Label the outer pentagon $`1, 2, 3, 4, 5`$ in cyclic order.
2. Label the five spokes $`8, 9, 10, 6, 7`$ in cyclic order.
3. Label the five inner chords $`11, 12, 13, 14, 15`$ in the cyclic order of
   their starting vertices.

The outer vertices get sums $`\{12, 13, 14, 15, 16\}`$ (total $`70`$) and the
inner vertices get sums $`\{32, 33, 34, 35, 36\}`$ (total $`170`$). Tighter
labelings also exist: the Petersen graph admits vertex sums
$`\{19, \dots, 29\} \setminus \{24\}`$, which is the narrowest possible span
because ten consecutive integers $`a, a + 1, \dots, a + 9`$ sum to
$`10a + 45`$, an odd number that cannot equal $`240`$.

**Overview of this note.** We first survey the main classes of graphs known to
be antimagic, including explicit proofs for all paths $`P_n`$ and cycles
$`C_n`$ ($`n \ge 3`$) and recent preprints for dense and large graphs. We then
prove two list-antimagic theorems with arbitrary real vertex offsets:
[Theorem 1](#labels-from-lists) handles every connected graph on $`n \ge 3`$
vertices using $`m + k`$ labels whenever $`km \ge n(n - 1)`$, and
[Lemma 2, Theorem 3, and Lemma 4](#one-extra-label) analyze when a single extra
label ($`m + 1`$) suffices via a spanning-tree polynomial coefficient $`c(T)`$.
All of these proofs—paths, cycles, Theorem 1, Lemma 2, Theorem 3, and
Lemma 4—are formally verified in
[`lean/Antimagic.lean`](../../lean/Antimagic.lean). Finally, we lay out
[open questions and a proof plan](#open-questions-and-a-proof-plan) aimed at
reducing the number of extra labels for sparse graphs.

## Survey of known results

### Paths, cycles, and regular graphs

Hartsfield and Ringel introduced antimagic graphs in *Pearls in Graph Theory*
(1990) [1], proving the conjecture for paths $`P_n`$ ($`n \ge 3`$), cycles
$`C_n`$, wheels $`W_n`$, and complete graphs $`K_n`$ ($`n \ge 3`$). A recurring
idea is to walk along a trail so that adjacent edge labels produce vertex sums
separated by parity or congruence class.

**Paths $`P_n`$ ($`n \ge 3`$).** Let $`m = n - 1 \ge 2`$ be the number of
edges, ordered along the path from one end to the other.

- If $`n`$ is odd ($`m`$ even), assign the labels $`1, 2, \dots, m`$ in order.
  The endpoints receive $`1`$ (odd) and $`m`$ (even), while the interior
  vertices receive the strictly increasing odd sums $`3, 5, \dots, 2m - 1`$.
  All $`n`$ sums are distinct.
- If $`n \ge 4`$ is even ($`m \ge 3`$ odd), swap the last two labels to get
  $`1, 2, \dots, m - 2, m, m - 1`$ (as on $`P_4`$ in [Figure 1](figure1.svg)).
  The vertex sums along the path are $`1`$, the odd sums
  $`3, 5, \dots, 2m - 5`$, then $`2m - 2`$ (even), $`2m - 1`$ (odd), and
  $`m - 1`$ (even). The odd sums are strictly increasing, and the two even sums
  satisfy $`m - 1 < 2m - 2`$ since $`m \ge 3`$, so all $`n`$ sums are distinct.

**Cycles $`C_n`$ ($`n \ge 3`$).** Assigning $`1, 2, \dots, n`$ around $`C_n`$
in cyclic order gives the consecutive odd sums $`3, 5, \dots, 2n - 1`$ together
with the wrap-around sum $`n + 1`$:

- If $`n`$ is odd, then $`n + 1`$ is even, so it differs from every odd sum
  $`3, 5, \dots, 2n - 1`$, and the labeling is antimagic.
- If $`n = 2k`$ is even, then $`n + 1 = 2k + 1`$ collides with $`k + (k + 1)`$
  at the opposite vertex ([Figure 3(a)](figure3.svg)).

![Two labelings of C6](figure3.svg)

*Figure 3. Two labelings of $`C_6`$; equal sums in red.*

For even $`n = 2k`$ ($`k \ge 2`$), split the cycle into two arcs between a pair
of antipodal vertices. Assign the odd labels $`1, 3, \dots, 2k - 1`$ in order
along one arc and the even labels $`2, 4, \dots, 2k`$ in order along the other,
starting both from the same vertex. On $`C_6`$ this produces the cyclic
sequence $`(1, 3, 5, 6, 4, 2)`$ ([Figure 3(b)](figure3.svg)), and in general:

- Interior vertices of the odd arc have sums $`4, 8, \dots, 4k - 4`$
  ($`\equiv 0 \pmod 4`$).
- Interior vertices of the even arc have sums $`6, 10, \dots, 4k - 2`$
  ($`\equiv 2 \pmod 4`$).
- The two shared endpoints have the odd sums $`1 + 2 = 3`$ and
  $`(2k - 1) + 2k = 4k - 1 \ge 7`$.

The four residue classes are pairwise disjoint and monotonic within each arc,
so every cycle $`C_n`$ ($`n \ge 3`$) is antimagic.

Decomposing a graph into trails and separating vertex sums by size and parity
extends to all regular graphs: **every $`k`$-regular graph with $`k \ge 2`$ is
antimagic**. Cranston (2009) [5] proved the bipartite case; Cranston, Liang,
and Zhu (2015) [6] proved odd $`k`$; and Bérczi, Bernáth, and Vizer (2015) [7]
and Chang, Liang, Pan, and Zhu (2016) [8] independently settled the remaining
non-bipartite even-$`k`$ case.

### Trees

For small trees, the conjecture remains open in general. The obstacle is
vertices of degree $`2`$. In a tree $`T`$ with $`m`$ edges:

- A leaf has a single incident edge, so its sum lies in $`[1, m]`$.
- A vertex of degree at least $`3`$ sums three or more labels; placing the
  largest labels on internal edges easily pushes all such sums above $`m`$.
- A vertex of degree $`2`$ sums two labels, placing it in $`[3, 2m - 1]`$. This
  interval overlaps both regimes, and adjusting either incident label shifts a
  neighbor's sum as well.

![Two trees with antimagic labelings](figure4.svg)

*Figure 4. Two trees; vertices of degree $`2`$ in orange.*

Both trees in [Figure 4](figure4.svg) have $`10`$ vertices and $`9`$ edges. In
[Figure 4(a)](figure4.svg), no vertex has degree $`2`$; placing $`8, 9`$ on the
two internal edges and $`1, \dots, 7`$ on the pendant edges cleanly separates
the leaf sums $`\{1, \dots, 7\}`$ from the internal sums $`\{11, 24, 27\}`$.
Kaplan, Lev, and Roditty (2009) [3] and Liang, Wong, and Zhu (2014) [4] proved
that **every tree other than $`K_2`$ with at most one vertex of degree $`2`$ is
antimagic**.

The spider $`S_{3,3,3}`$ in [Figure 4(b)](figure4.svg) has six vertices of
degree $`2`$. Labeling its legs $`(1, 2, 4)`$, $`(3, 5, 7)`$, and $`(6, 8, 9)`$
outward from the center gives the sorted sums
$`(3, 4, 6, 7, 8, 9, 10, 12, 14, 17)`$ at vertices of degrees
$`(2, 1, 2, 1, 2, 1, 3, 2, 2, 2)`$, interleaved across degrees. Lozano, Mora,
Seara, and Tey (2021) [10] proved that **caterpillars** (trees whose non-leaf
vertices form a path) other than $`K_2`$ are antimagic, allowing arbitrarily
many degree-$`2`$ vertices; $`S_{3,3,3}`$ is not a caterpillar.

### Dense and large graphs

Four results handle graphs with large degree or large order:

1. **Logarithmic minimum degree** (Alon, Kaplan, Lev, Roditty, and Yuster,
   2004) [2]. There is an absolute constant $`c > 0`$ such that every
   $`n`$-vertex graph with minimum degree $`\delta(G) \ge c \log n`$ is
   antimagic, proved via probabilistic methods and analytic number theory. The
   same paper establishes the conjecture for complete multipartite graphs other
   than $`K_2`$ and for graphs with maximum degree $`\Delta(G) \ge n - 2`$.
2. **Constant average degree** (Eccles, 2016) [9]. There is an absolute
   constant $`d_0`$ (specifically $`d_0 = 4182`$) such that every graph with
   average degree $`d_{\mathrm{avg}}(G) = 2|E|/|V| \ge d_0`$, no $`K_2`$
   component, and at most one isolated vertex is antimagic.
3. **Minimum degree seven** (Deng and Yu, December 2026 preprint) [14]. Every
   graph with $`\delta(G) \ge 7`$ is antimagic, even when an arbitrary real
   offset is added to each vertex sum.
4. **Large order** (Gao and Shan, December 2026 preprint) [13]. Every connected
   graph with at least $`10795`$ vertices is antimagic, with no degree
   assumption. If verified, this leaves only finitely many graphs open, though
   far too many for brute-force search.

The table below summarizes the status of the conjecture ($`K_2`$ excluded
throughout):

| Graphs | Status | References |
| :----- | :----- | :--------- |
| Paths, cycles, wheels, complete graphs | Antimagic | [1] |
| $`k`$-regular graphs, $`k \ge 2`$ | Antimagic | [5], [6], [7], [8] |
| Trees with at most one vertex of degree $`2`$ | Antimagic | [3], [4] |
| Caterpillars | Antimagic | [10] |
| Graphs with $`\delta(G) \ge c \log n`$ | Antimagic | [2] |
| Connected graphs with $`d_{\mathrm{avg}}(G) \ge d_0`$ | Antimagic | [9] |
| Graphs with $`\delta(G) \ge 7`$ | Antimagic (preprint) | [14] |
| Connected graphs with at least $`10795`$ vertices | Antimagic (preprint) | [13] |
| All other connected graphs, including small trees | Open | |

A well-known cousin drops the bijection onto $`\{1, \dots, m\}`$, allows
repeated labels from $`\{1, 2, 3\}`$, and asks only that *adjacent* vertices
have distinct sums. This is the **1-2-3 Theorem**, conjectured by Karoński,
Łuczak, and Thomason (2004) [11] and proved by Keusch (2024) [12]; its
list-coloring generalization is the **List 1-2-3 Conjecture**.

## Labels from lists

The antimagic condition becomes more tractable when each edge can choose from a
slightly larger pool of labels. Assign to each edge $`e \in E`$ a list $`L(e)`$
of $`m + k`$ real numbers, and to each vertex $`v \in V`$ a real *offset*
$`b_v`$. We seek pairwise distinct labels $`x_e \in L(e)`$ such that the offset
sums $`b_v + s(v)`$ are pairwise distinct across $`V`$, where
$`s(v) = \sum_{e \ni v} x_e`$. Taking every list to be $`\{1, \dots, m\}`$ and
every offset to be $`0`$ recovers an ordinary antimagic labeling.

With arbitrary offsets, $`k = 0`$ is no longer possible even for stars: on
$`K_{1, m}`$ with lists $`\{1, \dots, m\}`$, offset $`0`$ at every leaf, and
offset $`1 - m(m + 1)/2`$ at the center, the leaf sums are always
$`1, \dots, m`$ in some order while the center sum is identically $`1`$, forcing
a collision. Thus at least one extra label ($`k \ge 1`$) is necessary in
general.

For labels in $`\{1, \dots, m + k\}`$ and arbitrary offsets on connected
$`n`$-vertex graphs ($`n \ge 3`$), Hefetz [20] proved $`k = 2n - 4`$, and Wong
and Zhu [17] improved this to $`k = \lceil 3n/2 \rceil - 2`$. For arbitrary
lists (assuming no $`K_1`$ or $`K_2`$ component), Berikkyzy, Brandt,
Jahanbekam, Larsen, and Rorabaugh [18] proved $`k = \lfloor 4n/3 \rfloor`$. The
theorem below improves this bound for connected graphs and decreases with
average degree.

> **Theorem 1.** *Let $`G`$ be a connected graph with $`n \ge 3`$ vertices and
> $`m`$ edges, and let $`k`$ be an integer with $`km \ge n(n - 1)`$. Then for
> all lists $`L(e)`$ of at least $`m + k`$ real numbers and all real vertex
> offsets $`b_v`$, there exist pairwise distinct labels $`x_e \in L(e)`$ such
> that the sums $`b_v + s(v)`$ are pairwise distinct.*

Since $`G`$ is connected, $`m \ge n - 1`$, so $`k = n`$ always satisfies
$`km \ge n(n - 1)`$. Denser graphs need fewer extra labels: average degree
$`d`$ allows $`k = \lceil 2(n - 1)/d \rceil`$, and $`K_n`$ requires only
$`k = 2`$.

The proof combines two algebraic ingredients. First, Alon's **Combinatorial
Nullstellensatz** [16]: if a polynomial $`P`$ of total degree $`d`$ contains a
degree-$`d`$ monomial $`\prod_e x_e^{d_e}`$ with nonzero coefficient, and
$`|L(e)| > d_e`$ for every $`e`$, then $`P(x) \neq 0`$ for some choice
$`x_e \in L(e)`$. Second, a recent permanent theorem finds such a monomial in a
product of linear forms:

> **Permanent theorem** (Wu and Yang [15]; independently Davis [19]). *Let
> $`\ell_1, \dots, \ell_r`$ be real linear forms, and let $`c`$ be a positive
> integer. If every nonempty subfamily of $`j \ge 1`$ forms together involves
> at least $`2j/c`$ variables, then the product $`\ell_1 \cdots \ell_r`$ has a
> monomial with nonzero coefficient in which every exponent is at most $`c`$.*

(Wu and Yang's result allows variable-specific exponent caps; here we use the
uniform case.)

### Proof of Theorem 1

Fix arbitrary total orderings of $`E`$ and $`V`$, and form the polynomial

```math
Q(x) = \prod_{e < f} (x_e - x_f)
       \prod_{u < v} \bigl((b_u + s(u)) - (b_v + s(v))\bigr).
```

A choice $`x_e \in L(e)`$ satisfies $`Q(x) \neq 0`$ precisely when all edge
labels are distinct and all offset vertex sums are distinct. The top-degree
homogeneous part of $`Q`$ is the product of the linear forms $`x_e - x_f`$ and
$`s(u) - s(v)`$. Note that $`k \ge 1`$ because $`km \ge n(n - 1) \ge 6`$.
Setting $`c = m + k - 1 \ge 1`$, the Combinatorial Nullstellensatz and the
Permanent theorem reduce Theorem 1 to checking that any $`j \ge 1`$ of these
linear forms involve at least $`2j/c`$ edge variables.

Let $`X \subseteq E`$ be the set of edges whose variables appear in a chosen
subfamily of $`j \ge 1`$ linear forms, and let $`x = |X|`$. At most
$`\binom{x}{2} = x(x - 1)/2`$ of the chosen forms are edge differences
$`x_e - x_f`$. Let $`q`$ be the number of unordered vertex pairs $`\{u, v\}`$
whose difference $`s(u) - s(v)`$ involves only variables from $`X`$. Then
$`j \le x(x - 1)/2 + q`$, so the expansion condition
$`2j \le cx = (m + k - 1)x`$ follows once we prove

```math
2q \le x(m + k - x). \qquad (1)
```

**Case 0: $`X = E`$.** Then $`x = m`$ and
$`2q \le n(n - 1) \le km = x(m + k - x)`$.

Now assume $`X \subsetneq E`$, so $`x \le m - 1`$. Call a vertex *full* if
every edge incident to it lies in $`X`$, and let $`w`$ be the number of full
vertices. In $`s(u) - s(v)`$, an edge incident to $`u`$ or $`v`$ cancels if and
only if it is the edge $`uv`$ itself. Consequently, if $`s(u) - s(v)`$ involves
only variables from $`X`$, then:

- We cannot have one full vertex and one non-full vertex (any edge outside
  $`X`$ at the non-full vertex does not meet the full vertex, so it cannot
  cancel).
- If neither $`u`$ nor $`v`$ is full, then $`uv`$ must be the *unique* edge
  outside $`X`$ at $`u`$ and the *unique* edge outside $`X`$ at $`v`$.

Call pairs of the latter type *second-kind pairs*, and let $`t`$ be their
number. Since each vertex in a second-kind pair has a unique incident edge
outside $`X`$, second-kind pairs are pairwise vertex-disjoint and disjoint from
the $`w`$ full vertices. Counting all ordered pairs yields

```math
2q = w(w - 1) + 2t, \qquad w + 2t \le n.
```

**Lower bound on $`x`$.** Pick a non-full root vertex $`r`$, choosing $`r`$
from a second-kind pair if $`t \ge 1`$. Because $`G`$ is connected, every
vertex $`v \neq r`$ has a neighbor $`p(v)`$ strictly closer to $`r`$; let
$`e_v = v\,p(v)`$. The edges $`e_v`$ are pairwise distinct: if
$`e_u = e_v = uv`$, then
$`\mathrm{dist}(v, r) < \mathrm{dist}(u, r) < \mathrm{dist}(v, r)`$, a
contradiction. Now:

- Every full vertex $`v`$ satisfies $`v \neq r`$ and $`e_v \in X`$.
- In each of the $`t - 1`$ second-kind pairs $`\{u, v\}`$ not containing $`r`$,
  pick an endpoint $`u`$ with $`\mathrm{dist}(u, r) \le \mathrm{dist}(v, r)`$.
  Because $`p(u)`$ is strictly closer to $`r`$ than $`u`$, we have
  $`p(u) \neq v`$, so $`e_u \neq uv`$. Since $`uv`$ is the only edge outside
  $`X`$ at $`u`$, we must have $`e_u \in X`$.

These vertices are all distinct, giving $`x \ge w`$ always, and
$`x \ge w + t - 1`$ whenever $`t \ge 1`$.

**Algebraic verification of (1).** Define $`y = w`$ if $`t = 0`$ and
$`y = w + t - 1`$ if $`t \ge 1`$. Then $`y \le x \le m - 1`$. Also
$`y \le n - 2`$: when $`t = 0`$, the two endpoints of any edge outside $`X`$
are non-full (so $`w \le n - 2`$), and when $`t \ge 1`$, we have
$`y = w + t - 1 \le w + 2t - 2 \le n - 2`$.

For $`t \ge 1`$, direct expansion gives $`y(y + 1) - 2q = t(2w + t - 3)`$, so
$`2q \le y(y + 1)`$ holds unless $`w = 0`$ and $`t \in \{1, 2\}`$. Whenever
$`2q \le y(y + 1)`$, we establish $`y(y + 1) \le x(m + k - x)`$ as follows. By
AM–GM, $`m + k \ge 2\sqrt{km} \ge 2\sqrt{n(n - 1)} > 2(n - 1)`$, so the integer
$`m + k`$ satisfies $`m + k \ge 2n - 1 \ge 2y + 3`$.

- *Subcase 1: $`y \le k + 1`$.* Together with $`x \le m - 1`$, this gives
  $`m + k - x - y \ge 0`$. Since $`x \ge y`$ and $`m + k \ge 2y + 3`$,
  $`\displaystyle x(m + k - x) - y(y + 1) = (x - y)(m + k - x - y) + y(m + k - 2y - 1) \ge 0`$.
- *Subcase 2: $`y > k + 1`$.* Then $`x \ge y > k + 1`$, so
  $`(m - 1 - x)(x - k - 1) \ge 0`$, which rearranges to
  $`x(m + k - x) \ge (m - 1)(k + 1)`$. Moreover, since $`G`$ is connected,
  $`k + 1 < y \le n - 2 \le m - 1`$, so $`m - 1 - k \ge 1`$. Therefore
  $`\displaystyle (m - 1)(k + 1) = km + (m - 1 - k) > km \ge n(n - 1) > y(y + 1)`$.

Finally, in the two exceptional cases ($`w = 0`$ and $`t \in \{1, 2\}`$),
inequality (1) reduces to $`x(m + k - x) \ge 2t`$. Because $`t \ge 1`$, there
is a second-kind pair $`\{u, v\}`$ whose only edge outside $`X`$ is $`uv`$;
since $`G`$ is connected with $`n \ge 3`$, some other edge must meet $`u`$ or
$`v`$, and that edge lies in $`X`$. Hence $`x \ge 1`$. Both factors $`x`$ and
$`m + k - x`$ are positive integers summing to $`m + k`$, so their product is
at least $`m + k - 1 \ge 2n - 2 \ge 4t - 2 \ge 2t`$. $`\square`$

## One extra label

Wong and Zhu [17] asked whether two extra labels ($`k = 2`$) suffice for every
connected graph other than $`K_2`$ with arbitrary offsets, and whether one extra
label ($`k = 1`$) suffices whenever $`n`$ is odd. The permanent theorem alone
cannot prove this for sparse graphs: applied to all linear forms of a tree, its
condition $`km \ge n(n - 1)`$ forces $`k \ge n`$. Instead, we can inspect a
single polynomial coefficient directly.

Let $`T`$ be a tree with $`n \ge 3`$ vertices and $`m = n - 1`$ edges. Fix
orderings of $`E(T)`$ and $`V(T)`$, and form the polynomial

```math
P_T(x) = \prod_{e < f} (x_e - x_f)
         \prod_{u < v} \bigl(s_T(u) - s_T(v)\bigr),
```

where $`s_T(v) = \sum_{e \in E(T) : v \in e} x_e`$. Its total degree is
$`\binom{m}{2} + \binom{m + 1}{2} = m^2`$. If every list has size $`m + 1`$,
the Combinatorial Nullstellensatz allows exponents at most $`m`$ in each of the
$`m`$ variables, so the *only* degree-$`m^2`$ monomial that can witness a
nonvanishing evaluation is $`\prod_{e \in E(T)} x_e^m`$. Denote its coefficient
in $`P_T(x)`$ by $`c(T)`$ (well defined up to sign, independent of the chosen
orderings of $`E(T)`$ and $`V(T)`$).

> **Lemma 2.** *Let $`G`$ be a connected graph with $`m`$ edges containing a
> spanning tree $`T`$ with $`c(T) \neq 0`$. Then for all lists $`L(e)`$ of at
> least $`m + 1`$ real numbers and all real offsets $`b_v`$, there exist
> pairwise distinct labels $`x_e \in L(e)`$ such that the sums $`b_v + s(v)`$
> are pairwise distinct.*

*Proof.* Let $`n = |V(G)|`$, so $`T`$ has $`m_T = n - 1`$ edges and
$`E(G) \setminus E(T)`$ has $`m - m_T`$ edges. Greedily choose pairwise
distinct labels $`x_e \in L(e)`$ for the $`m - m_T`$ edges outside $`T`$: at
each step fewer than $`m - m_T < m + 1`$ labels have been used, so a fresh
label is always available. Add the chosen labels into the vertex offsets,
setting $`b'_v = b_v + \sum_{e \in E(G) \setminus E(T) : v \in e} x_e`$, and
remove the $`m - m_T`$ used labels from every tree edge's list, leaving reduced
lists $`L'(e)`$ of size at least $`(m + 1) - (m - m_T) = m_T + 1`$.

Now consider the affine polynomial on $`E(T)`$,

```math
Q_T(x) = \prod_{e < f} (x_e - x_f)
         \prod_{u < v} \bigl((b'_u + s_T(u)) - (b'_v + s_T(v))\bigr).
```

Adding constant offsets does not alter the top-degree homogeneous part
$`P_T(x)`$, so the coefficient of $`\prod_{e \in E(T)} x_e^{m_T}`$ in
$`Q_T(x)`$ equals $`c(T) \neq 0`$. Since $`|L'(e)| \ge m_T + 1`$ for every
$`e \in E(T)`$, the Combinatorial Nullstellensatz yields a choice
$`x_e \in L'(e)`$ with $`Q_T(x) \neq 0`$, completing the labeling of $`G`$.
$`\square`$

![Five small trees](figure5.svg)

*Figure 5. $`|c(T)|`$ for the trees with $`4`$ and $`5`$ vertices.*

> **Theorem 3.** *Let $`G`$ be a graph with $`m`$ edges and an odd number
> $`n \ge 3`$ of vertices having a universal vertex (a vertex adjacent to all
> other vertices). Then for all lists $`L(e)`$ of at least $`m + 1`$ real
> numbers and all real offsets $`b_v`$, there exist pairwise distinct labels
> $`x_e \in L(e)`$ such that the sums $`b_v + s(v)`$ are pairwise distinct.*

(Wong and Zhu [17] proved that two extra labels suffice for graphs with a
universal vertex; we do not claim that Theorem 3 is new.)

*Proof.* By Lemma 2, it suffices to compute $`c(K_{1, m})`$ for the star on
$`n = m + 1`$ vertices, where $`m \ge 2`$ is even. Label the leaves
$`1, \dots, m`$ and let $`x_i`$ be the variable on the edge from the center to
leaf $`i`$, with $`\sigma = x_1 + \dots + x_m`$. The vertex sums are $`\sigma`$
at the center and $`x_i`$ at leaf $`i`$, so up to sign

```math
P_{K_{1, m}}(x) = \Delta(x)^2 \prod_{i = 1}^{m} (\sigma - x_i),
\qquad \Delta(x) = \prod_{1 \le i < j \le m} (x_i - x_j).
```

We evaluate $`c(K_{1, m}) = [x_1^m \cdots x_m^m]\, P_{K_{1, m}}(x)`$ using
Alon's multivariate coefficient formula [16] (iterated univariate Lagrange
interpolation): for any polynomial $`P \in \mathbb{C}[x_1, \dots, x_m]`$ of
total degree at most $`m^2`$ and any set $`\Omega \subset \mathbb{C}`$ of size
$`m + 1`$,

```math
[x_1^m \cdots x_m^m]\, P =
  \sum_{x \in \Omega^m}
    \frac{P(x)}{\prod_{i = 1}^{m} \prod_{a \in \Omega \setminus \{x_i\}} (x_i - a)}.
```

Take $`\Omega = \{\zeta \in \mathbb{C} : \zeta^{m + 1} = 1\}`$, the set of
$`(m + 1)`$-st roots of unity. Every tuple $`x \in \Omega^m`$ with a repeated
coordinate has $`\Delta(x) = 0`$ and drops out of the sum. There remain
$`(m + 1)!`$ tuples of $`m`$ distinct roots. For each such tuple, let
$`y \in \Omega`$ be the unique unused root. Since $`\sum_{a \in \Omega} a = 0`$,
we have $`\sigma = -y`$, and splitting each denominator factor into
$`a = y`$ and $`a \in \{x_1, \dots, x_m\} \setminus \{x_i\}`$ gives

```math
\prod_{i = 1}^{m} \prod_{a \in \Omega \setminus \{x_i\}} (x_i - a)
  = (-1)^{\binom{m}{2}} \Delta(x)^2 \prod_{i = 1}^{m} (x_i - y).
```

The factor $`\Delta(x)^2`$ cancels completely. For any $`y \in \Omega`$,
dividing $`z^{m + 1} - 1 = \prod_{a \in \Omega} (z - a)`$ by $`z - y`$ yields
the polynomial identity
$`\prod_{a \in \Omega \setminus \{y\}} (z - a) = \sum_{k = 0}^{m} z^k y^{m - k}`$.
Evaluating at $`z = -y`$ and $`z = y`$ gives

```math
\frac{\prod_{i = 1}^{m} (-y - x_i)}{\prod_{i = 1}^{m} (x_i - y)}
  = \frac{\prod_{a \in \Omega \setminus \{y\}} (-y - a)}{(-1)^m \prod_{a \in \Omega \setminus \{y\}} (y - a)}
  = \frac{y^m \sum_{k = 0}^{m} (-1)^k}{(-1)^m (m + 1) y^m}
  = \frac{(-1)^m}{m + 1} \sum_{k = 0}^{m} (-1)^k.
```

Every one of the $`(m + 1)!`$ surviving tuples contributes the exact same value,
so

```math
c(K_{1, m}) = (-1)^{\binom{m + 1}{2}} \frac{(m + 1)!}{m + 1} \sum_{k = 0}^{m} (-1)^k
            = \begin{cases}
                (-1)^{m(m + 1)/2}\, m! & \text{if } m \text{ is even,} \\ 
                0 & \text{if } m \text{ is odd.}
              \end{cases}
```

In particular, $`|c(K_{1, m})| = m! \neq 0`$ whenever $`m`$ is even, and Lemma 2
completes the proof. $`\square`$

Notice that $`c(K_{1, m}) = 0`$ for odd $`m`$ (even $`n`$), even though
$`K_{1, m}`$ has no edge-reversing automorphism for $`m \ge 3`$. The next lemma
identifies the main structural reason $`c(T)`$ vanishes for even-$`n`$ trees.

> **Lemma 4.** *If a tree $`T`$ admits an automorphism that swaps the two
> endpoints of some edge, then $`c(T) = 0`$.*

*Proof.* Let $`\varphi`$ be an automorphism of $`T`$ swapping the endpoints of
an edge $`e_0 = u_0 v_0`$, and let $`\sigma_V`$ and $`\sigma_E`$ be the
permutations induced by $`\varphi`$ on $`V = V(T)`$ and $`E = E(T)`$. Set
$`V' = V \setminus \{u_0, v_0\}`$ and $`E' = E \setminus \{e_0\}`$.

For each vertex $`w \in V'`$, the unique path in $`T`$ from $`w`$ to $`u_0`$ and
the unique path from $`w`$ to $`v_0`$ share the same first edge
$`\psi(w) \in E'`$ (one path is obtained from the other by appending or
truncating $`e_0`$).
Standard tree counting shows that $`\psi : V' \to E'`$ is a bijection, and
because $`\varphi`$ maps paths ending at $`u_0`$ to paths ending at $`v_0`$ and
vice versa, $`\psi`$ is $`\varphi`$-equivariant:
$`\psi(\varphi(w)) = \sigma_E(\psi(w))`$.

Hence $`\sigma_V|_{V'}`$ and $`\sigma_E|_{E'}`$ are conjugate permutations, so
they have the same sign. Meanwhile $`\sigma_V`$ transposes $`u_0`$ and $`v_0`$
(sign $`-1`$) while $`\sigma_E`$ fixes $`e_0`$ (sign $`+1`$). Therefore

```math
\mathrm{sgn}(\sigma_V)\,\mathrm{sgn}(\sigma_E)
  = \bigl(-\mathrm{sgn}(\sigma_V|_{V'})\bigr)\,\mathrm{sgn}(\sigma_E|_{E'})
  = -1.
```

Renaming each variable $`x_e`$ to $`x_{\sigma_E(e)}`$ sends $`s_T(v)`$ to
$`s_T(\varphi(v))`$, so it multiplies the edge Vandermonde product by
$`\mathrm{sgn}(\sigma_E)`$ and the vertex-sum Vandermonde product by
$`\mathrm{sgn}(\sigma_V)`$. Thus $`P_T(x)`$ changes sign under $`\sigma_E`$,
while the symmetric monomial $`\prod_{e \in E} x_e^m`$ is fixed. It follows
that $`c(T) = -c(T)`$, so $`c(T) = 0`$. $`\square`$

In [Figure 5](figure5.svg), the red edge of $`P_4`$ is reversed by reflecting
the path, explaining $`c(P_4) = 0`$. Note that $`c(T) = 0`$ is only a failure
of the single-monomial method; it does not imply that list labelings fail to
exist.

Using [`check_coefficients.py`](../../scripts/0001/check_coefficients.py), we
computed $`c(T)`$ for all trees with at most $`11`$ vertices. Among all such
trees, $`c(T) = 0`$ occurs *only* for the trees covered by Lemma 4 and the
odd-edge stars $`K_{1, m}`$ from Theorem 3. In particular, $`c(T) \neq 0`$ for
all $`297`$ trees on $`3, 5, 7, 9`$, or $`11`$ vertices; by Lemma 2, every
connected graph on $`3, 5, 7, 9`$, or $`11`$ vertices admits a valid choice
from any lists of size $`m + 1`$ for all offsets.

## Open questions and a proof plan

The questions below aim to go beyond Theorem 1 for trees and other sparse
graphs, where neither large-order bounds [13] nor minimum-degree bounds [14]
apply.

**Question A.** *Is $`c(T) \neq 0`$ for every tree $`T`$ with an odd number
$`n \ge 3`$ of vertices?*

By Lemma 2, a positive answer would prove that one extra label ($`m + 1`$)
suffices for every connected graph of odd order, for all lists and offsets. For
even $`n \ge 4`$, allowing two extra labels ($`m + 2`$) permits any
degree-$`m^2`$ monomial of $`P_T(x)`$ whose exponents are all at most
$`m + 1`$. Finding one for every even-order tree would prove Wong and Zhu's
two-extra-label conjecture for all connected graphs;
[`check_coefficients.py`](../../scripts/0001/check_coefficients.py) verifies
that such a monomial exists for every tree on $`4, 6`$, or $`8`$ vertices.

**Question B.** *Let $`G`$ be a connected graph with $`n \ge 4`$ vertices and
$`m = n + 1`$ edges. Does the product
$`\prod_{e < f} (x_e - x_f) \prod_{u < v} (s(u) - s(v))`$ always have a monomial
with nonzero coefficient in which every exponent is at most $`m - 1`$?*

A positive answer would prove the full Antimagic Graph Conjecture (even with
arbitrary lists of size $`m`$ and arbitrary offsets) for every connected graph
with at least $`n + 1`$ edges, because every such graph contains a connected
spanning subgraph with $`n + 1`$ edges to which the argument of Lemma 2
applies. Here the polynomial has degree $`n^2`$ while the exponent caps allow
total degree up to $`m(m - 1) = n(n + 1)`$, leaving room to spare. Computation
confirms the answer is yes for all $`92`$ such graphs with $`n \le 7`$.

**Question C.** *For a tree $`T`$ with $`m`$ edges, define (up to sign)*

```math
a(T) = \sum_{\ell} \mathrm{sgn}(\ell)
       \prod_{u < v} \bigl(s_\ell(u) - s_\ell(v)\bigr),
```

*summed over all bijections $`\ell : E(T) \to \{1, \dots, m\}`$. Is
$`a(T) \neq 0`$ for every tree $`T`$ with no edge-reversing automorphism?*

Whenever $`a(T) \neq 0`$, at least one summand is nonzero and its bijection
$`\ell`$ is an antimagic labeling of $`T`$. The proof of Lemma 4 shows that
$`a(T) = 0`$ whenever $`T`$ has an edge-reversing automorphism (composing
$`\ell`$ with $`\sigma_E`$ multiplies the summand by
$`\mathrm{sgn}(\sigma_E)\,\mathrm{sgn}(\sigma_V) = -1`$). Computation verifies
$`a(T) \neq 0`$ for all other trees with at most $`11`$ vertices. Note that
the Combinatorial Nullstellensatz alone cannot resolve Question C, since
$`P_T`$ has degree $`m^2`$ whereas lists of size $`m`$ only allow total degree
$`m(m - 1)`$.

### A plan for Question A

Three natural routes suggest themselves for proving $`c(T) \neq 0`$ on
odd-order trees:

1. **Rewrite $`c(T)`$ as a signed sum of binomial products.** Expand both
   products in $`P_T(x)`$ as Vandermonde determinants:
   $`\displaystyle \prod_{e < f} (x_e - x_f) = \pm \sum_{\lambda_0} \mathrm{sgn}(\lambda_0) \prod_e x_e^{\lambda_0(e)}`$
   and
   $`\displaystyle \prod_{u < v} (s_T(u) - s_T(v)) = \pm \sum_{\tau} \mathrm{sgn}(\tau) \prod_v s_T(v)^{\tau(v)}`$,
   over bijections $`\lambda_0 : E \to \{0, \dots, m - 1\}`$ and
   $`\tau : V \to \{0, \dots, m\}`$. To reach $`\prod_e x_e^m`$, the second
   factor must contribute $`x_e^{\lambda(e)}`$ where
   $`\lambda(e) = m - \lambda_0(e) \in \{1, \dots, m\}`$ is a bijection
   $`\lambda : E \to \{1, \dots, m\}`$. Expanding each $`s_T(v)^{\tau(v)}`$
   splits each $`\lambda(e)`$ ($`e = uv`$) into nonnegative integers
   $`a_{u, e} + a_{v, e} = \lambda(e)`$ summing to $`\tau(v)`$ at every vertex
   $`v`$. Because $`T`$ is a tree, peeling from the leaves shows that at most
   one such split exists for a given pair $`(\tau, \lambda)`$, contributing
   $`\prod_v \tau(v)! / \prod_{e = uv} (a_{u, e}!\, a_{v, e}!)`$. Since
   $`\prod_{v \in V} \tau(v)! = 0!\,1!\cdots m! = \prod_{e \in E} \lambda(e)!`$,
   the factorials collapse into binomial coefficients:
   $`\displaystyle c(T) = \pm \sum_{\tau, \lambda} \mathrm{sgn}(\tau)\,\mathrm{sgn}(\lambda) \prod_{e \in E} \binom{\lambda(e)}{k_e}`$,
   summed over pairs $`(\tau, \lambda)`$ admitting a valid split, where $`k_e`$
   is either part of $`\lambda(e)`$.
2. **Sign-reversing involution.** Search for an involution on valid pairs
   $`(\tau, \lambda)`$ that flips $`\mathrm{sgn}(\tau)\,\mathrm{sgn}(\lambda)`$
   while preserving $`\prod_e \binom{\lambda(e)}{k_e}`$, leaving only fixed
   points of a common sign—with total weight $`m!`$ on even-edge stars and none
   on the symmetric trees of Lemma 4.
3. **Induction by leaf moves.** Every tree can be transformed into a star by
   repeatedly detaching a leaf and reattaching it to an adjacent vertex.
   Understanding how $`c(T)`$ transforms under a single leaf move would yield
   an inductive proof, though signs must be tracked carefully: on $`5`$-vertex
   trees, $`|c(T)|`$ takes the irregular values $`24, 8, 196`$
   ([Figure 5](figure5.svg)).

One tempting modular shortcut fails: for prime $`n`$, one might hope that
$`n \nmid c(T)`$ for every $`n`$-vertex tree. This holds for $`n \le 7`$, but
fails for $`30`$ of the $`235`$ trees on $`11`$ vertices.

## References

1. Nora Hartsfield and Gerhard Ringel, *Pearls in Graph Theory: A Comprehensive
   Introduction*, Academic Press, Boston, 1990 (revised ed. 1994).
2. Noga Alon, Gil Kaplan, Arieh Lev, Yehuda Roditty, and Raphael Yuster, "Dense
   graphs are antimagic," *Journal of Graph Theory* **47**(4) (2004), 297–309.
3. Gil Kaplan, Arieh Lev, and Yehuda Roditty, "On zero-sum partitions and
   antimagic trees," *Discrete Mathematics* **309**(8) (2009), 2010–2014.
4. Yu-Chang Liang, Tsai-Lien Wong, and Xuding Zhu, "Anti-magic labeling of
   trees," *Discrete Mathematics* **331** (2014), 9–14.
5. Daniel W. Cranston, "Regular bipartite graphs are antimagic," *Journal of
   Graph Theory* **60**(3) (2009), 173–182.
6. Daniel W. Cranston, Yu-Chang Liang, and Xuding Zhu, "Regular graphs of odd
   degree are antimagic," *Journal of Graph Theory* **80**(1) (2015), 28–33.
7. Kristóf Bérczi, Attila Bernáth, and Máté Vizer, "Regular graphs are
   antimagic," *The Electronic Journal of Combinatorics* **22**(3) (2015),
   Paper #P3.34.
8. Feihuang Chang, Yu-Chang Liang, Zhishi Pan, and Xuding Zhu, "Antimagic
   labeling of regular graphs," *Journal of Graph Theory* **82**(4) (2016),
   339–349.
9. Tom Eccles, "Graphs of large linear size are antimagic," *Journal of Graph
   Theory* **81**(3) (2016), 236–261.
10. Antoni Lozano, Mercè Mora, Carlos Seara, and Joaquín Tey, "Caterpillars are
    antimagic," *Mediterranean Journal of Mathematics* **18** (2021), Article
    39.
11. Michał Karoński, Tomasz Łuczak, and Andrew Thomason, "Edge weights and
    vertex colours," *Journal of Combinatorial Theory, Series B* **91**(1)
    (2004), 151–157.
12. Ralph Keusch, "A solution to the 1-2-3 conjecture," *Journal of
    Combinatorial Theory, Series B* **166** (2024), 183–202.
13. Yuping Gao and Songling Shan, "Proof of the antimagic labeling conjecture
    for graphs and digraphs of large order," preprint (2026),
    [arXiv:2612.27761](https://arxiv.org/abs/2612.27761).
14. Kecai Deng and Xiaowei Yu, "Weighted antimagic labelings of graphs of
    minimum degree at least seven," preprint (2026),
    [arXiv:2612.08507](https://arxiv.org/abs/2612.08507).
15. Hehui Wu and Ningyuan Yang, "Proof of the weighted permanent conjecture,"
    preprint (2026), [arXiv:2612.29378](https://arxiv.org/abs/2612.29378).
16. Noga Alon, "Combinatorial Nullstellensatz," *Combinatorics, Probability and
    Computing* **8** (1999), 7–29.
17. Tsai-Lien Wong and Xuding Zhu, "Antimagic labelling of vertex weighted
    graphs," *Journal of Graph Theory* **70**(3) (2012), 348–359.
18. Zhanar Berikkyzy, Axel Brandt, Sogol Jahanbekam, Victor Larsen, and Danny
    Rorabaugh, "List-antimagic labeling of vertex-weighted graphs," *Discrete
    Mathematics & Theoretical Computer Science* **23**(3) (2021), #5,
    [arXiv:1510.05070](https://arxiv.org/abs/1510.05070).
19. Cinna Davis, "[A logarithmic period for the Saxton–Yu permanent
    conjecture][davis]," online manuscript, written argument by OpenAI Codex
    (2026).
20. Dan Hefetz, "Anti-magic graphs via the Combinatorial NullStellenSatz,"
    *Journal of Graph Theory* **50**(4) (2005), 263–272.

[davis]: https://itsdavis.com/solved-conjectures/results/saxton-yu/proof/

## Lean formalization

All theorems proved in this note are formalized and verified with no `sorry` in
[`lean/Antimagic.lean`](../../lean/Antimagic.lean) (using the permanent theorem
in [`lean/Saxton`](../../lean/Saxton)):

- **Conjecture and basic properties:** `AntimagicConjecture`,
  `not_isAntimagic_completeGraph_two`, `sum_vertexSum_of_isAntimagicLabeling`,
  and concrete labelings including `isAntimagic_petersenGraph`.
- **Paths and cycles:** `isAntimagic_pathGraph` and `isAntimagic_cycleGraph`
  for all $`n \ge 3`$.
- **Theorem 1:** `exists_list_antimagic` and `exists_vertexSum_injective`.
- **Lemma 2, Theorem 3, and Lemma 4:** `treePoly`, `treeCoeff`,
  `exists_list_antimagic_of_treeCoeff`, `mvPolynomial_coeff_eq_sum_eval`,
  `natAbs_treeCoeff_starGraph`, `exists_list_antimagic_universal`,
  `exists_vertexSum_injective_universal`, and
  `treeCoeff_eq_zero_of_edge_reversing_aut`.

The top-level conjecture and main theorems are stated as follows:

```lean
/-- **Antimagic Graph Conjecture** (Hartsfield and Ringel, 1990):
Every finite connected simple graph not isomorphic to `K₂` is antimagic. -/
def AntimagicConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ Nonempty (G ≃g completeGraph (Fin 2)) → IsAntimagic G

theorem isAntimagic_pathGraph (n : ℕ) (hn : 3 ≤ n) : IsAntimagic (pathGraph n)

theorem isAntimagic_cycleGraph (n : ℕ) (hn : 3 ≤ n) : IsAntimagic (cycleGraph n)

theorem exists_list_antimagic [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 3 ≤ Fintype.card V) (k : ℕ)
    (hk : Fintype.card V * (Fintype.card V - 1) ≤ k * #G.edgeFinset)
    (L : Sym2 V → Finset ℝ) (hL : ∀ e ∈ G.edgeSet, #G.edgeFinset + k ≤ #(L e)) (b : V → ℝ) :
    ∃ x : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, x e ∈ L e) ∧ Set.InjOn x G.edgeSet ∧
      Function.Injective fun v ↦ b v + ∑ e ∈ G.incidenceFinset v, x e

theorem exists_list_antimagic_universal {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hodd : Odd (Fintype.card V)) (hV : 3 ≤ Fintype.card V)
    (r : V) (hr : ∀ v ≠ r, G.Adj r v) (L : Sym2 V → Finset ℝ)
    (hL : ∀ e ∈ G.edgeSet, #G.edgeFinset + 1 ≤ #(L e)) (b : V → ℝ) :
    ∃ x : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, x e ∈ L e) ∧ Set.InjOn x G.edgeSet ∧
      Function.Injective fun v ↦ b v + ∑ e ∈ G.incidenceFinset v, x e

theorem treeCoeff_eq_zero_of_edge_reversing_aut {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (φ : T ≃g T) {u₀ v₀ : V} (hadj : T.Adj u₀ v₀)
    (hu₀ : φ u₀ = v₀) (hv₀ : φ v₀ = u₀) : treeCoeff T = 0
```
