# The Antimagic Graph Conjecture

- [Introduction](#introduction)
- [Trail constructions and regular graphs](#trail-constructions-and-regular-graphs)
- [Trees](#trees)
- [Dense graphs](#dense-graphs)
- [Labels from lists](#labels-from-lists)
- [One extra label](#one-extra-label)
- [A proof plan](#a-proof-plan)
- [Known results](#known-results)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

Let $`G = (V, E)`$ be a finite simple graph with $`m = |E|`$ edges. For any edge
labeling $`\ell : E \to \mathbb{N}`$, define the *vertex sum* at $`v \in V`$ to
be the sum of the labels of the edges incident to $`v`$:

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
numbered from $`1`$ to $`m`$, using each number once, so that no two vertices
have the same sum of incident edge labels.

The conjecture is known for many classes of graphs. A preprint by Gao and Shan
from December 2026 proves it for all connected graphs with at least $`10795`$
vertices [13]. Besides surveying such results, this note proves a weaker
statement for every connected graph, with a few more labels than edges ([Theorem
1](#labels-from-lists)), and describes [a plan](#a-proof-plan) for reducing the
number of extra labels.

The graph $`K_2`$ is excluded because its two vertices are incident to the same
single edge, which forces $`s_\ell(u) = s_\ell(v) = 1`$. If connectivity is
dropped, the same argument excludes any graph with a $`K_2`$ component, and two
isolated vertices would both have the empty sum $`0`$. The conjecture therefore
extends only to graphs with no $`K_2`$ component and at most one isolated
vertex, which is the form used for the dense graphs below.

![Labelings of K2, P4, C5, and K4, with vertex sums](figure1.svg)

*Figure 1. Edge labels and vertex sums.*

[Figure 1](figure1.svg) shows $`K_2`$ and three antimagic labelings:

- On the path $`P_4`$ ($`m = 3`$), the labels $`(1, 3, 2)`$ give the distinct
  vertex sums $`(1, 4, 5, 2)`$. The labels $`(1, 2, 3)`$ would instead give
  $`(1, 3, 5, 3)`$, in which $`3`$ is repeated.
- On the cycle $`C_5`$ ($`m = 5`$), the labels $`(1, 2, 3, 4, 5)`$ in cyclic
  order give the sums $`\{3, 5, 6, 7, 9\}`$.
- On the complete graph $`K_4`$ ($`m = 6`$), assigning $`1, 2, 3`$ to the edges
  at one vertex and $`4, 5, 6`$ to the remaining triangle gives the sums
  $`\{6, 10, 12, 14\}`$.

Summing $`s_\ell(v)`$ over all vertices counts each edge label twice, once at
each endpoint, so every antimagic labeling satisfies

```math
\sum_{v \in V} s_\ell(v) = 2 \sum_{e \in E} \ell(e) = 2 \sum_{k=1}^{m} k = m(m + 1).
```

In a *regular* graph every vertex sum has the same number of terms, so the sums
cannot be separated by degree. Consider the **Petersen graph** ($`n = 10`$
vertices, $`m = 15`$ edges, $`3`$-regular). Every vertex sum is the sum of three
distinct numbers from $`\{1, \dots, 15\}`$, so it lies between
$`1 + 2 + 3 = 6`$ and $`13 + 14 + 15 = 42`$, and the ten sums add up to
$`15 \times 16 = 240`$, an average of $`24`$.

![Antimagic labeling of the Petersen graph](figure2.svg)

*Figure 2. The Petersen graph.*

The labeling in [Figure 2](figure2.svg) is constructed as follows:

1. Label the outer pentagon $`1, 2, 3, 4, 5`$ in cyclic order.
2. Label the five spokes $`8, 9, 10, 6, 7`$ in cyclic order.
3. Label the five edges of the inner pentagram $`11, 12, 13, 14, 15`$, in the
   order in which their starting vertices appear around the center.

The outer vertices have the sums $`\{12, 13, 14, 15, 16\}`$, with total $`70`$,
and the inner vertices have the sums $`\{32, 33, 34, 35, 36\}`$, with total
$`170`$. Other labelings have sums much closer together: the Petersen graph has
one whose vertex sums are $`\{19, \dots, 29\} \setminus \{24\}`$. No labeling
has a smaller range, since ten consecutive integers $`a, a + 1, \dots, a + 9`$
sum to $`10a + 45`$, which is odd and so cannot equal $`240`$.

## Trail constructions and regular graphs

Hartsfield and Ringel introduced antimagic graphs in *Pearls in Graph Theory*
(1990), where they verified the conjecture for paths $`P_n`$ ($`n \ge 3`$),
cycles $`C_n`$, wheels $`W_n`$, and complete graphs $`K_n`$ ($`n \ge 3`$). A
common technique is to follow a trail and assign labels along it so that the
sums of consecutive labels form a predictable sequence.

Assigning $`1, 2, \dots, n`$ around $`C_n`$ in cyclic order works only when
$`n`$ is odd. Consecutive edges have the odd sums $`1 + 2 = 3`$,
$`2 + 3 = 5`$, $`\dots`$, $`(n - 1) + n = 2n - 1`$, and the vertex between edge
$`n`$ and edge $`1`$ has sum $`n + 1`$:

- If $`n`$ is odd, then $`n + 1`$ is even, so it differs from all of the odd
  sums $`3, 5, \dots, 2n - 1`$, and the labeling is antimagic.
- If $`n = 2k`$ is even, then $`n + 1 = 2k + 1`$ equals the sum
  $`k + (k + 1)`$ at the opposite vertex ([Figure 3(a)](figure3.svg)).

![Two labelings of C6](figure3.svg)

*Figure 3. Two labelings of $`C_6`$; equal sums in red.*

For even $`n = 2k`$, split the cycle into two arcs between a pair of opposite
vertices. Assign the odd labels $`1, 3, \dots, 2k - 1`$ in order along one arc
and the even labels $`2, 4, \dots, 2k`$ in order along the other, starting both
from the same vertex. On $`C_6`$ this gives the cyclic sequence
$`(1, 3, 5, 6, 4, 2)`$ ([Figure 3(b)](figure3.svg)), and in general:

- Interior vertices of the odd arc have the sums $`4, 8, 12, \dots`$, which are
  $`0`$ mod $`4`$.
- Interior vertices of the even arc have the sums $`6, 10, 14, \dots`$, which
  are $`2`$ mod $`4`$.
- The two vertices shared by the arcs have the odd sums $`1 + 2 = 3`$ and
  $`(2k - 1) + 2k = 4k - 1`$.

All of these are distinct, so every cycle is antimagic. Decomposing a graph into
trails, and assigning ranges of labels to them so that the vertex sums are
separated by size or parity, is also used for regular graphs in general. The
result is that **every $`k`$-regular graph with $`k \ge 2`$ is antimagic**.
Cranston (2009) proved this for regular bipartite graphs; Cranston, Liang, and
Zhu (2015) proved it for odd $`k`$; and Bérczi, Bernáth, and Vizer (2015) and
Chang, Liang, Pan, and Zhu (2016) independently proved the remaining case of
non-bipartite graphs with even $`k`$.

## Trees

For trees with fewer than $`10795`$ vertices, the conjecture is only known in
special cases. The main difficulty is vertices of degree $`2`$. In a tree $`T`$
with $`m`$ edges:

- A leaf has a single incident label as its sum, which lies in $`[1, m]`$.
- A vertex of degree at least $`3`$ has a sum of three or more distinct labels.
  Assigning the largest labels to edges between such vertices makes their sums
  larger than those of the leaves.
- A vertex of degree $`2`$ has a sum of two labels, which lies in
  $`[3, 2m - 1]`$. This range overlaps both of the others, and changing either
  label also changes the sum at a neighboring vertex.

![Two trees with antimagic labelings](figure4.svg)

*Figure 4. Two trees; vertices of degree $`2`$ in orange.*

Both trees in [Figure 4](figure4.svg) have $`10`$ vertices and $`9`$ edges. In
[Figure 4(a)](figure4.svg), every vertex has degree $`1`$, $`3`$, or $`4`$.
Assigning $`8, 9`$ to the two internal edges and $`1, \dots, 7`$ to the others
gives the leaves the sums $`\{1, \dots, 7\}`$ and the internal vertices the sums
$`\{11, 24, 27\}`$, so the two kinds of vertices are separated. Kaplan, Lev, and
Roditty (2009) and Liang, Wong, and Zhu (2014) proved that **every tree other
than $`K_2`$ with at most one vertex of degree $`2`$ is antimagic**.

The spider $`S_{3,3,3}`$ in [Figure 4(b)](figure4.svg) has six vertices of
degree $`2`$ and three leaves. Labeling its legs $`(1, 2, 4)`$, $`(3, 5, 7)`$,
and $`(6, 8, 9)`$, outward from the center, is antimagic, but the sums are not
separated by degree: in increasing order they are
$`(3, 4, 6, 7, 8, 9, 10, 12, 14, 17)`$, at vertices of degree
$`(2, 1, 2, 1, 2, 1, 3, 2, 2, 2)`$.

Lozano, Mora, Seara, and Tey (2021) proved that **caterpillars** other than
$`K_2`$ are antimagic. These are the trees whose non-leaf vertices form a path,
and they can have any number of vertices of degree $`2`$. The spider
$`S_{3,3,3}`$ is not a caterpillar.

## Dense graphs

Three results cover graphs with sufficiently many edges:

1. **Logarithmic minimum degree** (Alon, Kaplan, Lev, Roditty, and Yuster,
   2004). There is an absolute constant $`c > 0`$ such that every
   $`n`$-vertex graph with minimum degree $`\delta(G) \ge c \log n`$ is
   antimagic. The proof combines probabilistic arguments with tools from
   analytic number theory. The same paper shows that complete multipartite
   graphs other than $`K_2`$, and graphs with maximum degree
   $`\Delta(G) \ge n - 2`$, are antimagic.
2. **Constant average degree** (Eccles, 2016). There is an absolute constant
   $`d_0`$ (the proof gives $`d_0 = 4182`$) such that every graph with average
   degree $`d_{\mathrm{avg}}(G) = 2|E|/|V| \ge d_0`$, no $`K_2`$ component, and
   at most one isolated vertex is antimagic.
3. **Minimum degree seven** (Deng and Yu, 2026 preprint). Every graph with
   $`\delta(G) \ge 7`$ is antimagic. This remains true if a given real number is
   added to the sum at each vertex.

The theorem of Gao and Shan [13] needs no assumption on the degrees. If it is
correct, then the conjecture is open for only finitely many graphs, but far too
many to check by computer.

## Labels from lists

The conjecture becomes easier if there are more labels than edges. Give each
edge $`e`$ a list $`L(e)`$ of $`m + k`$ real numbers, and each vertex $`v`$ a
real *offset* $`b_v`$. We look for distinct labels $`x_e \in L(e)`$ such that
the sums $`b_v + s(v)`$ are distinct, where $`s(v) = \sum_{e \ni v} x_e`$. If
every list is $`\{1, \dots, m\}`$ and every offset is zero, then this is an
antimagic labeling.

With offsets, some graphs need an extra label. Take the star $`K_{1,m}`$ and the
lists $`\{1, \dots, m\}`$, with offset $`0`$ at the leaves and
$`1 - m(m + 1)/2`$ at the center. The sums at the leaves are always
$`1, \dots, m`$ in some order, and the sum at the center is $`1`$.

Let $`n`$ be the number of vertices. For labels from $`\{1, \dots, m + k\}`$ and
arbitrary offsets, Hefetz [20] showed that $`k = 2n - 4`$ is enough for every
connected graph with $`n \ge 3`$, and Wong and Zhu [17] improved this to
$`k = \lceil 3n/2 \rceil - 2`$. Berikkyzy, Brandt, Jahanbekam, Larsen, and
Rorabaugh [18] showed that $`k = \lfloor 4n/3 \rfloor`$ is enough for arbitrary
lists, if no component is $`K_1`$ or $`K_2`$. The next theorem gives a smaller
$`k`$ for connected graphs.

**Theorem 1.** Let $`G`$ be a connected graph with $`n \ge 3`$ vertices and
$`m`$ edges, and let $`k`$ be an integer with $`km \ge n(n - 1)`$. Then for all
lists of $`m + k`$ real numbers and all offsets, one can choose distinct labels
from the lists such that the sums $`b_v + s(v)`$ are distinct.

Since $`m \ge n - 1`$, one can always take $`k = n`$. Denser graphs need fewer
extra labels: $`k = \lceil 2(n - 1)/d \rceil`$ is enough for average degree
$`d`$, and $`k = 2`$ is enough for $`K_n`$.

The proof uses two tools. The first is Alon's Combinatorial Nullstellensatz
[16]: a polynomial of degree $`d`$ is nonzero at some choice from the lists if
it has a monomial of degree $`d`$, with nonzero coefficient, in which the
exponent of each variable is smaller than the size of its list. The second finds
such a monomial.

**Permanent theorem** (Wu and Yang [15]; independently Davis [19]). Let
$`\ell_1, \dots, \ell_r`$ be real linear forms, and let $`c`$ be a positive
integer. If any $`j \ge 1`$ of the forms together involve at least $`2j/c`$
variables, then $`\ell_1 \cdots \ell_r`$ has a monomial with nonzero coefficient
in which every exponent is at most $`c`$.

The theorem of Wu and Yang is more general. This is the case in which all
exponents have the same bound.

*Proof of Theorem 1.* We want all differences $`x_e - x_f`$ of two labels, and
all differences $`b_u + s(u) - b_v - s(v)`$ of two sums, to be nonzero. The
terms of highest degree in their product come from the linear parts
$`x_e - x_f`$ and $`s(u) - s(v)`$. By the two tools, with $`c = m + k - 1`$, it
suffices to show that any $`j \ge 1`$ of these forms involve $`x \ge 2j/c`$
variables.

Let $`X`$ be the set of edges whose labels are involved, with $`|X| = x`$. At
most $`x(x - 1)/2`$ of the $`j`$ forms are differences of two labels. Let $`q`$
be the number of pairs $`\{u, v\}`$ of vertices for which $`s(u) - s(v)`$ only
involves labels from $`X`$. We have to show that

```math
2q \le x(m + k - x). \qquad (1)
```

If $`X = E`$, then $`2q = n(n - 1) \le km`$. Now let $`X \ne E`$. Call a vertex
*full* if all of its edges are in $`X`$, and let $`w`$ be the number of full
vertices. The label of an edge at $`u`$ or $`v`$ cancels in $`s(u) - s(v)`$ only
if the edge is $`uv`$. So for each of the $`q`$ pairs, either both vertices are
full, or neither is, and $`uv`$ is the only edge outside $`X`$ at $`u`$ and at
$`v`$. The pairs of the second kind are disjoint. Let $`t`$ be their number.
Then

```math
2q = w(w - 1) + 2t, \qquad w + 2t \le n.
```

Next, we bound $`x`$ from below. Fix a vertex $`r`$ that is not full, and take
it from a pair of the second kind if there is one. For every other vertex $`v`$,
let $`e_v`$ be the first edge of a shortest path from $`v`$ to $`r`$. These
edges are distinct. If $`v`$ is full, then $`e_v \in X`$. In each pair of the
second kind that does not contain $`r`$, a vertex that is at least as close to
$`r`$ as the other one also has $`e_v \in X`$. Hence $`x \ge w`$, and
$`x \ge w + t - 1`$ if $`t \ge 1`$.

Let $`y = w`$ if $`t = 0`$, and $`y = w + t - 1`$ otherwise. Then
$`y \le x \le m - 1`$. Also $`y \le n - 2`$: for $`t = 0`$, this is because the
two ends of an edge outside $`X`$ are not full, and for $`t \ge 1`$, it follows
from $`w + 2t \le n`$. If $`t \ge 1`$, then
$`y(y + 1) - 2q = t(2w + t - 3)`$. So $`2q \le y(y + 1)`$, unless $`w = 0`$ and
$`t \in \{1, 2\}`$. We show that

```math
y(y + 1) \le x(m + k - x).
```

By the inequality of arithmetic and geometric means,
$`m + k \ge 2\sqrt{km} > 2(n - 1)`$, so $`m + k \ge 2y + 3`$.

- If $`y \le k + 1`$, then
  $`x(m + k - x) - y(m + k - y) = (x - y)(m + k - x - y) \ge 0`$, and
  $`y(m + k - y) \ge y(y + 3)`$.
- If $`y > k + 1`$, then $`x > k + 1`$ as well, and
  $`x(m + k - x) - (m - 1)(k + 1) = (m - 1 - x)(x - k - 1) \ge 0`$. Moreover,
  $`(m - 1)(k + 1) = km + (m - 1) - k > n(n - 1) > y(y + 1)`$.

In the two exceptional cases, (1) says that $`x(m + k - x) \ge 2t`$. Both
factors are positive integers with sum $`m + k`$, since $`G`$ is connected with
$`n \ge 3`$ and so $`X`$ is not empty. Hence their product is at least
$`m + k - 1 \ge 2n - 2 \ge 4t - 2 \ge 2t`$. $`\square`$

The [Lean proof](../../lean/Antimagic.lean) of Theorem 1 uses Davis's
formalization of the permanent theorem.

## One extra label

Wong and Zhu asked whether two extra labels are enough for every connected graph
other than $`K_2`$, for all offsets, and whether one is enough if the number of
vertices is odd. The permanent theorem, as stated above, cannot show this for
sparse graphs: for the set of all forms, its condition is $`km \ge n(n - 1)`$,
which means $`k \ge n`$ for a tree. However, one can look for a monomial
directly.

Let $`T`$ be a tree with $`n \ge 3`$ vertices and $`m = n - 1`$ edges. The
product

```math
\prod_{\{e, f\}} (x_e - x_f) \prod_{\{u, v\}} \bigl(s(u) - s(v)\bigr)
```

over all pairs of edges and all pairs of vertices has degree
$`\binom{m}{2} + \binom{m + 1}{2} = m^2`$. With $`m + 1`$ labels in each list,
the exponents can be at most $`m`$. Hence only the monomial $`\prod_e x_e^m`$
can help. Let $`c(T)`$ be its coefficient, which is defined up to sign.

**Lemma 2.** Let $`G`$ be a connected graph with $`m`$ edges that has a spanning
tree $`T`$ with $`c(T) \ne 0`$. Then for all lists of $`m + 1`$ real numbers and
all offsets, one can choose distinct labels from the lists such that the sums
are distinct.

*Proof.* Let $`n`$ be the number of vertices. First choose distinct labels for
the $`m - n + 1`$ other edges. Add them to the offsets, and remove them from the
lists of the edges of $`T`$, which still have at least $`n`$ labels. The
Nullstellensatz gives the labels for $`T`$. $`\square`$

![Five small trees](figure5.svg)

*Figure 5. $`|c(T)|`$ for the trees with $`4`$ and $`5`$ vertices.*

**Theorem 3.** Let $`G`$ be a graph with $`m`$ edges and an odd number
$`n \ge 3`$ of vertices, in which some vertex is adjacent to all others. Then
for all lists of $`m + 1`$ real numbers and all offsets, one can choose distinct
labels from the lists such that the sums are distinct.

Wong and Zhu already studied graphs with such a vertex, and showed that two
extra labels are enough for them. We do not claim that Theorem 3 is new.

*Proof.* By Lemma 2, it suffices to compute $`c(T)`$ for a star with $`m`$
edges, where $`m`$ is even. Let $`\sigma = x_1 + \dots + x_m`$ and
$`\Delta = \prod_{i < j} (x_i - x_j)`$. Up to sign, the product above is
$`\Delta^2 g`$ with $`g = \prod_i (\sigma - x_i)`$. Write $`g`$ as a combination
of Schur polynomials $`s_\mu`$. Both $`\Delta`$ and $`\Delta s_\mu`$ are
alternating sums of monomials, so the coefficient of $`\prod_i x_i^m`$ in
$`\Delta^2 s_\mu`$ is $`\pm m!`$ if $`s_\mu`$ is the elementary symmetric
polynomial $`e_m = x_1 \cdots x_m`$, and $`0`$ for all other $`\mu`$ of degree
$`m`$. In

```math
g = \sum_{i = 0}^m (-1)^i e_i \sigma^{m - i},
```

each product $`e_i \sigma^{m - i}`$ contains $`e_m`$ exactly once, by Pieri's
rule. So $`c(T) = \pm m! \sum_{i = 0}^m (-1)^i`$, which is $`\pm m!`$ for even
$`m`$ and $`0`$ for odd $`m`$. $`\square`$

**Lemma 4.** If some automorphism of $`T`$ swaps the two ends of an edge, then
$`c(T) = 0`$.

*Proof.* Removing this edge gives two halves with $`n/2`$ vertices each. Swap
them by the automorphism on one half, and by its inverse on the other. This is
an involution that swaps $`n/2`$ pairs of vertices and $`n/2 - 1`$ pairs of
edges. So the product changes its sign, while the monomial $`\prod_e x_e^m`$
stays the same. $`\square`$

In the path $`P_4`$ in [Figure 5](figure5.svg), this is the red edge. When
$`c(T) = 0`$, the method says nothing about $`T`$: there may still be good
choices for all lists.

We computed $`c(T)`$ for all trees with at most $`11`$ vertices, with [this
script](../../scripts/0001/check_coefficients.py). It is zero only for the trees
in Lemma 4 and the stars with an odd number of edges. In particular, it is
nonzero for all $`297`$ trees with $`3`$, $`5`$, $`7`$, $`9`$, or $`11`$
vertices. By Lemma 2, one extra label is enough for every connected graph with
that many vertices, for all lists and offsets.

## A proof plan

This section collects open questions whose answers would go further than Theorem
1, and the evidence for them. They matter most for trees and other sparse
graphs. The results in [13] and [14] do not answer them: the first is about
large graphs only, and the second about minimum degree at least $`7`$.

**Question A.** Is $`c(T) \ne 0`$ for every tree $`T`$ with an odd number
$`n \ge 3`$ of vertices?

By Lemma 2, this would show that one extra label is enough for every connected
graph with an odd number of vertices, for all lists and offsets. If $`n`$ is
even, one can allow two extra labels, and ask for any monomial of the product in
which every exponent is at most $`m + 1`$. By the proof of Lemma 2, finding one
for every tree with $`n \ge 4`$ would show that two extra labels are enough for
every connected graph with an even number $`n \ge 4`$ of vertices. The
[script](../../scripts/0001/check_coefficients.py) finds one for all trees with
$`4`$, $`6`$, or $`8`$ vertices.

**Question B.** Let $`G`$ be a connected graph with $`n \ge 4`$ vertices and
$`m = n + 1`$ edges. Does the product of all $`x_e - x_f`$ and $`s(u) - s(v)`$
always have a monomial in which every exponent is at most $`m - 1`$?

This would prove the Antimagic Graph Conjecture for every connected graph with
at least $`n + 1`$ edges, even with offsets and with arbitrary lists of as many
labels as there are edges. Indeed, such a graph has a connected spanning
subgraph with $`n + 1`$ edges, and the proof of Lemma 2 applies to it. The
answer is yes for all $`92`$ graphs with $`n \le 7`$. There is some room, since
the product has degree $`n^2`$ and the bounds allow degree $`n(n + 1)`$.

**Question C.** For a tree $`T`$ with $`m`$ edges, let

```math
a(T) = \sum_\ell \mathrm{sgn}(\ell) \prod_{\{u, v\}}
\bigl(s_\ell(u) - s_\ell(v)\bigr)
```

be the sum over all bijections $`\ell : E \to \{1, \dots, m\}`$, up to sign. Is
$`a(T) \ne 0`$ for every $`T`$ without an automorphism that swaps the ends of an
edge?

If $`a(T) \ne 0`$, then $`T`$ is antimagic, since some product is nonzero. The
proof of Lemma 4 shows that $`a(T) = 0`$ if there is such an automorphism. We
checked that $`a(T) \ne 0`$ for all other trees with at most $`11`$ vertices.
The Nullstellensatz alone cannot replace this question, because the product for
a tree has degree $`m^2`$, while lists of $`m`$ labels only allow degree
$`m(m - 1)`$.

For Question A, we suggest these steps:

1. **Turn $`c(T)`$ into a signed count.** Let $`\tau : V \to \{0, \dots, m\}`$
   and $`\lambda : E \to \{1, \dots, m\}`$ be bijections. There is at most one
   way to split each $`\lambda(e)`$ into two nonnegative integers, one for each
   end of $`e`$, such that the parts at each vertex $`v`$ add up to $`\tau(v)`$:
   start at the leaves. Expanding both products as Vandermonde determinants
   gives
   $`\displaystyle c(T) = \pm \sum_{\tau, \lambda} \mathrm{sgn}(\tau) \mathrm{sgn}(\lambda) \prod_{e} \binom{\lambda(e)}{k_e}`$.
   The sum is over the pairs for which the split exists, and $`k_e`$ is one of
   the two parts of $`\lambda(e)`$.
2. **Cancel terms.** Look for an involution on the pairs $`(\tau, \lambda)`$
   that changes the sign and preserves the product, such that all remaining
   terms have the same sign. It should leave terms of total weight $`m!`$ for a
   star with an even number of edges, and none for the trees in Lemma 4.
3. **Or use induction.** Every tree can be turned into a star by moving leaves.
   Find out how $`c(T)`$ changes when one leaf moves to an adjacent vertex. The
   signs have to be tracked, since $`|c(T)|`$ follows no simple pattern: for the
   trees with $`5`$ vertices it is $`24`$, $`8`$, and $`196`$.

One shortcut does not work. If $`n`$ is a prime, one could hope that $`c(T)`$ is
never divisible by $`n`$. This holds for $`n \le 7`$, but it fails for $`30`$ of
the $`235`$ trees with $`11`$ vertices.

## Known results

The graph $`K_2`$ is excluded throughout. The two results marked as preprints
are from December 2026.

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
| All other connected graphs, including trees | Open | |

A related problem drops the bijection onto $`\{1, \dots, m\}`$, and requires
only that *adjacent* vertices have distinct sums under a labeling
$`\ell : E \to \{1, 2, 3\}`$. This is the **1-2-3 Theorem**, conjectured by
Karoński, Łuczak, and Thomason in 2004 and proved by Keusch in 2024. Its
list-coloring generalization is known as the **List 1-2-3 Conjecture**.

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

The statement of the Antimagic Graph Conjecture, together with proofs of the
$`K_2`$ obstruction, the vertex-sum handshaking identity
$`\sum_v s_\ell(v) = m(m + 1)`$, and machine-checked antimagic labelings for
$`K_1`$, $`P_3`$, $`P_4`$, $`C_3`$, $`C_4`$, $`K_4`$, and the Petersen graph
from [Figure 2](figure2.svg), is formalized in
[`lean/Antimagic.lean`](../../lean/Antimagic.lean):

```lean
/-- The sum of edge labels incident to vertex `v` under an edge labeling `ℓ`. -/
def vertexSum {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (ℓ : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.incidenceFinset v, ℓ e

/-- An antimagic labeling of `G` maps `G.edgeSet` bijectively onto `{1, ..., |E|}`
so that all vertex sums are pairwise distinct. -/
def IsAntimagicLabeling {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [G.LocallyFinite] (ℓ : Sym2 V → ℕ) : Prop :=
  Set.BijOn ℓ G.edgeSet (Set.Icc 1 #G.edgeFinset) ∧
    Function.Injective (vertexSum G ℓ)

/-- A finite simple graph is antimagic if it admits an antimagic labeling. -/
def IsAntimagic {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    [G.LocallyFinite] : Prop :=
  ∃ ℓ, IsAntimagicLabeling G ℓ

/-- **Antimagic Graph Conjecture** (Hartsfield and Ringel, 1990):
Every finite connected simple graph not isomorphic to `K₂` is antimagic. -/
def AntimagicConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ Nonempty (G ≃g completeGraph (Fin 2)) → IsAntimagic G
```

The same file has a complete proof of [Theorem 1](#labels-from-lists), which
uses the permanent theorem from [`lean/Saxton`](../../lean/Saxton). The results
about $`c(T)`$ are not formalized.

```lean
theorem exists_list_antimagic [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 3 ≤ Fintype.card V) (k : ℕ)
    (hk : Fintype.card V * (Fintype.card V - 1) ≤ k * #G.edgeFinset)
    (L : Sym2 V → Finset ℝ) (hL : ∀ e ∈ G.edgeSet, #G.edgeFinset + k ≤ #(L e)) (b : V → ℝ) :
    ∃ x : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, x e ∈ L e) ∧ Set.InjOn x G.edgeSet ∧
      Function.Injective fun v ↦ b v + ∑ e ∈ G.incidenceFinset v, x e
```
