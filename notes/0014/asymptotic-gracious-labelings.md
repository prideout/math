---
abstract: >-
  A labeling of a bipartite graph with parts $A$ and $B$ by distinct integers is
  gracious if every vertex in $A$ has a smaller label than all its neighbors. We
  prove that for every fixed $t$ and $\varepsilon > 0$, every sufficiently large
  connected bipartite graph with $m$ edges and no $K_t$ minor, in which no two
  vertices have more than $\eta m$ common neighbors, has a gracious labeling
  with labels up to $(1 + \varepsilon) m$ and distinct edge lengths. It also has
  one with labels up to $m$ and at least $(1 - \varepsilon) m$ distinct lengths.
  In both cases, the extreme labels can be placed at any two given vertices, one
  in each part. This covers all large trees, without restrictions on their
  degrees, and all large bipartite outerplanar graphs. As a consequence, any
  list of nontrivial trees with $m$ edges in total has simultaneous
  edge-disjoint cyclic packings that cover almost all edges of complete and
  complete bipartite graphs. The proof cuts the graph into bounded pieces,
  distributes each piece evenly by a mixture of uniform measures on three
  cevians of a triangle, and completes the labeling with a theorem of Pippenger
  and Spencer on hypergraph matchings.
---

# Asymptotic Gracious Labelings

- [Introduction](#introduction)
- [Main results](#main-results)
- [Proof sketch](#proof-sketch)
- [Hubs and pieces](#hubs-and-pieces)
- [Three cevians](#three-cevians)
- [Placing the pieces](#placing-the-pieces)
- [Labeling the hubs](#labeling-the-hubs)
- [Reserving labels for the big hubs](#reserving-labels-for-the-big-hubs)
- [Matching](#matching)
- [Proof of Theorem 1](#proof-of-theorem-1)
- [Proofs of the corollaries](#proofs-of-the-corollaries)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

Let $`G`$ be a finite graph with $`m`$ edges. Given an injective vertex labeling
$`f : V(G) \to \{0, 1, \ldots, N\}`$, the *length* of an edge $`xy`$ is
$`|f(x) - f(y)|`$, and $`N`$ is the *range* of $`f`$. In this note we study
bipartite graphs $`G`$ with a fixed ordered bipartition $`(A, B)`$ and show that
large sparse bipartite graphs admit *gracious* labelings that are asymptotically
optimal in both range and number of distinct edge lengths. Before stating our
new theorems in the [next section](#main-results), we first review the
terminology and illustrate the main phenomena on small examples.

- **Graceful labeling** [[1]][ref]. An injective labeling
  $`f : V(G) \to \{0, 1, \ldots, m\}`$ whose $`m`$ edge lengths are all
  distinct, so that they form the set $`\{1, 2, \ldots, m\}`$. The *Graceful
  Tree Conjecture* asserts that every tree has a graceful labeling.
- **$`\alpha`$-labeling** [[1]][ref]. A graceful labeling of a bipartite graph
  $`G`$ with bipartition $`(A, B)`$ for which there exists a threshold integer
  $`k`$ such that $`f(x) \le k`$ for every $`x \in A`$ and $`f(y) > k`$ for
  every $`y \in B`$; equivalently, every label on $`A`$ is strictly smaller than
  every label on $`B`$. Because the two parts occupy disjoint intervals of
  labels, an $`\alpha`$-labeling is also called a *strictly bipartite* graceful
  labeling. When $`G`$ is a tree, the vertex labels exhaust
  $`\{0, 1, \ldots, m\}`$, so necessarily $`f(A) = \{0, \ldots, |A| - 1\}`$ and
  $`f(B) = \{|A|, \ldots, m\}`$. A graph with an $`\alpha`$-labeling cyclically
  decomposes $`K_{2mx + 1}`$ for every $`x \ge 1`$ [[1]][ref], which is why
  these labelings were introduced; however, not every tree admits one.
- **Gracious (near-$`\alpha`$) labeling** [[2]][ref], [[3]][ref]. A labeling
  $`f : V(G) \to \{0, 1, \ldots, N\}`$ of a bipartite graph $`G`$ with ordered
  bipartition $`(A, B)`$ is *gracious* (with respect to $`(A, B)`$) if
  $`f(x) < f(y)`$ for every edge $`xy`$ with $`x \in A`$ and $`y \in B`$. Unlike
  an $`\alpha`$-labeling, there is no global threshold separating $`A`$ and
  $`B`$: the label sets $`f(A)`$ and $`f(B)`$ may interleave, as long as every
  edge goes upward from $`A`$ to $`B`$. In [[2]][ref], [[3]][ref], a graceful
  labeling with this property is called a *gracious* (or *near*-$`\alpha`$)
  labeling; here we use *gracious* for the edge condition $`f(x) < f(y)`$
  itself, so that it applies to the relaxed labelings below as well. Even
  without a global threshold, a graceful gracious labeling of a graph with $`m`$
  edges decomposes $`K_{m, m}`$ and every $`K_{2mx + 1}`$ [[2]][ref]. Both
  [[2]][ref] and [[3]][ref] conjecture that every tree has a graceful gracious
  labeling, and this is known for at most $`20`$ edges [[3]][ref].
- **Range-relaxed and edge-relaxed labelings** [[4]][ref], [[5]][ref]. A
  *range-relaxed* labeling allows a range $`N \ge m`$ while requiring all $`m`$
  edge lengths to be distinct. An *edge-relaxed* labeling keeps the range $`m`$,
  but allows repeated edge lengths and aims to maximize the number of distinct
  lengths (this maximum is called the *gracesize* [[5]][ref]). Either relaxation
  can be combined with the gracious condition ($`f(x) < f(y)`$ on every edge) or
  with the stricter bipartite condition ($`\max f(A) < \min f(B)`$, the relaxed
  counterpart of an $`\alpha`$-labeling).

### Examples

The *$`k`$-comet* is the star with $`k`$ edges, each subdivided once. The
$`3`$-comet (with $`m = 6`$ edges) is the smallest tree without an
$`\alpha`$-labeling. Figure 1 shows why relaxing the global threshold of an
$`\alpha`$-labeling to the edgewise gracious condition makes a difference.

![Three labelings of the 3-comet](figure1.svg)

*Figure 1. Three labelings of the $`3`$-comet.*

In (a), the labeling is both graceful and gracious: every edge goes upward from
$`A`$ to $`B`$ and all $`6`$ edge lengths appear. It is not an
$`\alpha`$-labeling because $`3 \in B`$ sits below $`4 \in A`$. If we forbid
interleaving and require every label on $`A`$ to lie below every label on $`B`$,
then we must either increase the range, as in (b), or repeat an edge length, as
in (c). For large $`k`$, any such strictly separated labeling of the
$`k`$-comet with range $`m = 2k`$ misses about $`m/6`$ of the lengths
[[5]][ref], and a similar counting argument shows that its range is at least
about $`7m/6`$ if all lengths are distinct. By Corollary 2 below, allowing $`A`$
and $`B`$ to interleave removes this linear barrier: gracious labelings of large
trees waste only $`o(m)`$.

![Gracious labelings of a grid and of a hexagon](figure2.svg)

*Figure 2. Gracious labelings of two graphs with cycles.*

Figure 2 shows gracious labelings of two bipartite graphs with cycles: (a) the
$`3 \times 3`$ grid, which is graceful (again with interleaving, since
$`5 \in B`$ lies below $`9 \in A`$), and (b) the $`6`$-cycle (hexagon), which
uses range $`7`$. The hexagon illustrates why an error term cannot be omitted
once cycles are present. Around any cycle, the signed differences of consecutive
vertex labels sum to $`0`$, so the sum of the edge lengths is even. Because
$`1 + 2 + \cdots + m`$ is odd whenever $`m \equiv 2 \pmod 4`$, no cycle of such
a length is graceful [[1]][ref]; in particular, the hexagon needs range at least
$`7`$.

## Main results

Throughout this section, $`G`$ denotes a finite bipartite graph with $`m`$ edges
and a fixed ordered bipartition $`(A, B)`$.

**Theorem 1.** For every $`t \ge 3`$ and $`\varepsilon > 0`$ there are
$`\eta > 0`$ and $`m_0`$ such that the following holds. Let $`G`$ be a connected
bipartite graph with $`m \ge m_0`$ edges and no $`K_t`$ minor, in which any two
vertices have at most $`\eta m`$ common neighbors. Let $`a_0 \in A`$ and
$`b_0 \in B`$. Then $`G`$ has

1. *(range-relaxed)* a gracious labeling with range
   $`N \le (1 + \varepsilon) m`$, with $`f(a_0) = 0`$ and $`f(b_0) = N`$, in
   which all $`m`$ edge lengths are distinct; and
2. *(edge-relaxed)* a gracious labeling with range $`m`$, with $`f(a_0) = 0`$
   and $`f(b_0) = m`$, that has at least $`(1 - \varepsilon) m`$ distinct edge
   lengths.

In other words, sparse bipartite graphs of a very general kind can be labeled
almost as economically as possible: $`m`$ distinct lengths need a range of at
least $`m`$. Moreover, the smallest and the largest label can go to any two
vertices on the correct sides. The condition on common neighbors excludes graphs
like $`K_{2, r}`$ for large $`r`$. It is satisfied if all degrees are at most
$`\eta m`$, but this is not necessary. For many graphs it holds by itself.

**Corollary 2.** For every $`\varepsilon > 0`$, both parts of Theorem 1 hold for
every sufficiently large

- tree, with no restriction on the degrees;
- connected bipartite outerplanar graph; and
- connected bipartite planar graph of girth at least six.

They also hold for every sufficiently large connected bipartite planar graph
with maximum degree at most $`\eta m`$, for some $`\eta > 0`$ that depends only
on $`\varepsilon`$.

For graceful labelings without the gracious condition, range
$`(1 + \varepsilon) m`$ was previously obtained for large trees of maximum
degree at most $`\eta m / \log m`$ [[6]][ref], and $`(1 - \varepsilon) m`$
distinct lengths were obtained for all large trees [[7]][ref]. Theorem 1 and
Corollary 2 remove the degree restriction for range-relaxed labelings, add the
gracious condition, and extend both results beyond trees; we know of no earlier
results of this kind for graphs with cycles.

The gracious condition is what makes such labelings useful for decompositions.
The next statement is about any number of graphs at the same time. They can have
very different sizes.

**Corollary 3** (simultaneous cyclic packings). For every $`t \ge 3`$ and
$`\varepsilon > 0`$ there are $`\eta > 0`$ and $`m_0`$ such that the following
holds. Let $`G_1, \ldots, G_r`$ be connected bipartite graphs without $`K_t`$
minors, with at least one edge each and $`m \ge m_0`$ edges in total, such that
no two vertices of the same $`G_i`$ have more than $`\eta m`$ common neighbors.
Then for all integers $`N \ge (1 + \varepsilon) m`$ and $`x \ge 1`$,

1. $`K_{2xN + 1}`$ contains $`x(2xN + 1)`$ copies of each $`G_i`$, and
2. $`K_{xN, xN}`$ contains $`x^2 N`$ copies of each $`G_i`$,

where all these copies, for all $`i`$ together, are pairwise edge-disjoint. They
are the translates of $`x`$ base copies of each $`G_i`$ under a cyclic group.

For $`N = \lceil (1 + \varepsilon) m \rceil`$, the copies cover at least a
$`1 - 2\varepsilon`$ fraction of the edges if $`m`$ is large. In particular,
this holds for *every* list of nontrivial trees with $`m`$ edges in total.

**Corollary 4.** Let $`G`$ satisfy the conditions of Theorem 1, with constants
$`\eta`$ and $`m_0`$ that are suitable for $`\varepsilon/2`$. Then $`G`$ has

1. *(odd-graceful)* an injection from $`V(G)`$ to
   $`\{0, 1, \ldots, \lfloor (2 + \varepsilon) m \rfloor\}`$ whose $`m`$ edge
   lengths are distinct odd integers, and an injection to
   $`\{0, 1, \ldots, 2m - 1\}`$ with at least $`(1 - \varepsilon) m`$ distinct
   odd edge lengths; and
2. *(bigraceful)* a map $`g`$ from $`V(G)`$ to
   $`\{1, \ldots, \lfloor (1 + \varepsilon) m \rfloor\}`$, injective on $`A`$
   and on $`B`$, whose $`m`$ differences $`g(y) - g(x) \ge 0`$ over the edges
   $`xy`$ ($`x \in A`$, $`y \in B`$) are distinct, and one to
   $`\{1, \ldots, m\}`$ with at least $`(1 - \varepsilon) m`$ distinct
   differences, all of them nonnegative.

### Which graphs are covered

The proof uses only two properties of the class $`\mathcal{G}`$ of graphs
without $`K_t`$ minors, apart from the fact that it is closed under taking
subgraphs.

- **(P1)** There is a constant $`C \ge 1`$ such that every graph in
  $`\mathcal{G}`$ with $`n`$ vertices has at most $`Cn`$ edges [[8]][ref].
- **(P2)** For every $`\kappa > 0`$ there is a $`K`$ such that every graph in
  $`\mathcal{G}`$ with $`n`$ vertices has a set of at most $`\kappa n`$ vertices
  whose removal leaves components with at most $`K`$ vertices. Such classes are
  called *fragmentable* [[9]][ref]. For graphs without $`K_t`$ minors, this
  follows by repeated use of the minor-closed separator theorem [[10]][ref].

So Theorem 1 holds for every class with these properties that is closed under
taking subgraphs. For example, it holds for the subgraphs of the
$`d`$-dimensional integer grid, for each fixed $`d`$. We do not know if the
condition on common neighbors is needed. The graphs $`K_{2, r}`$ themselves have
$`\alpha`$-labelings [[1]][ref].

## Proof sketch

Let us start with the continuous limit of a comet with its center at $`0`$. We
look for a random pair $`0 \le X \le Y \le 1`$ that describes a leg: $`X`$ is
the position of the leaf, and $`Y`$ that of the middle vertex. Half of the
vertices are leaves, and half of the edges are at the center. So the labels are
used evenly if $`\frac12 (f_X + f_Y) = 1`$ on $`[0, 1]`$, where $`f`$ denotes
the densities. The lengths are used evenly if $`\frac12 (f_{Y - X} + f_Y) = 1`$.
There is a very simple solution: choose the point $`(X, Y)`$ on one of two
cevians of the triangle $`0 \le x \le y \le 1`$ (Figure 3).

![Three cevians of a triangle, and the densities for a comet](figure3.svg)

*Figure 3. The cevians of Lemma 2 for $`c = 1/3`$. Comets use I and III, with
probability $`1/2`$ each.*

In general, the proof has the following steps.

1. **Hubs and pieces.** Remove a small set $`H`$ of *hubs*, so that only
   *pieces* of bounded size are left. All vertices of high degree are hubs. By
   the condition on common neighbors, we can arrange that every vertex of a
   piece has at most one neighbor of high degree (Lemma 1).
2. **Three cevians.** Put the hubs in $`A`$ at $`0`$ and those in $`B`$ at
   $`1`$. For each piece, put all its vertices in $`A`$ at one random position
   $`X`$, and all those in $`B`$ at one random position $`Y`$. If $`(X, Y)`$ is
   on one of three explicit cevians with the correct probabilities, then the
   piece uses the labels and the lengths evenly (Lemma 2). This works for every
   piece, whether it has cycles or not, and whether it is attached to hubs in
   $`A`$, in $`B`$, or in both.
3. **Noise.** Scale up to $`\{0, \ldots, N\}`$, and add independent noise to
   every vertex (Lemma 3). The pieces stay away from the two ends of the range,
   and from lengths close to $`N`$. The ends are kept for the hubs (Lemma 4) and
   for the few vertices that cause trouble.
4. **Big hubs.** Suppose that $`y`$ is adjacent to a hub of high degree. Then
   the label of $`y`$ and the length of this edge determine each other, for too
   many choices of $`y`$. So we decide at random, in advance, which labels are
   reserved for which big hub.
5. **Matching.** All the conditions together describe a matching in a hypergraph
   of bounded edge size. By a second moment computation, a hypergraph matching
   theorem (Theorem A, [[11]][ref]) applies after deleting a small part of the
   hypergraph (Lemmas 5 and 6). It labels almost all of the pieces.
6. **The rest.** The remaining vertices get labels near the ends. Their edges
   have lengths close to $`N`$, which nothing else uses.

```mermaid
flowchart TD
    L1[Lemma 1: closed sets] --> L4[Lemma 4: labels of the hubs]
    L2[Lemma 2: three cevians] --> L3[Lemma 3: placing one piece]
    L3 --> L6[Lemma 6: almost all pieces]
    L4 --> L6
    TA[Theorem A: hypergraph matchings] --> L5[Lemma 5: matchings]
    L5 --> L6
    L6 --> T1[Theorem 1]
    T1 --> C2[Corollary 2: trees and planar graphs]
    T1 --> C3[Corollary 3: cyclic packings]
    T1 --> C4[Corollary 4: odd-graceful and bigraceful]
```

*Figure 4. Structure of the proof.*

## Hubs and pieces

Let $`\mathcal{G}`$ be closed under taking subgraphs, with (P1) and (P2). Every
nonempty graph in $`\mathcal{G}`$ has a vertex of degree at most $`2C`$. So the
vertices of such a graph can be ordered so that each has at most $`2C`$ earlier
neighbors.

**Lemma 1.** *Let $`G \in \mathcal{G}`$. Every $`S \subseteq V(G)`$ is contained
in a set $`\overline{S}`$ with $`|\overline{S}| \le 2|S|`$, such that every
vertex outside $`\overline{S}`$ has at most $`2C`$ neighbors in
$`\overline{S}`$.*

*Proof.* As long as there is a vertex with more than $`2C`$ neighbors in the
current set, add it. After $`j`$ additions, the set spans more than $`2Cj`$
edges, but by (P1) at most $`C(|S| + j)`$. So $`j < |S|`$. $`\square`$

**Constants.** Given $`C`$ and $`\varepsilon`$, we fix positive constants

```math
\varepsilon \gg \rho \gg \sigma \gg \lambda \gg \tau \gg \nu \gg \kappa
  \gg \frac1K \gg \zeta \gg \theta \gg \eta.
```

Each one is sufficiently small in terms of $`C`$ and of those before it. Then
$`m`$ is sufficiently large in terms of all of them, and $`o(1)`$ refers to
$`m \to \infty`$ with the constants fixed. In particular, $`K`$ satisfies (P2)
for $`\kappa/8`$.

Let $`G`$, $`a_0`$ and $`b_0`$ be as in Theorem 1. Since $`G`$ is connected, it
has $`n \le m + 1`$ vertices.

- Let $`L`$ consist of $`a_0`$, $`b_0`$, and all vertices of degree at least
  $`\theta m`$. We call them *big hubs*. There are at most $`3/\theta`$.
- Let $`F`$ be the set in (P2) for $`\kappa/8`$, so $`|F| \le \kappa n/8`$.
- Let $`Z`$ be the set of vertices outside $`L`$ with at least two neighbors in
  $`L`$. By assumption, $`|Z| \le |L|^2 \eta m \le \kappa m / 100`$.

Let $`H = \overline{\,\overline{L} \cup F \cup Z\,}`$ be the set of *hubs*. Then
$`|H| \le \kappa m`$, and at most $`C\kappa m`$ edges join two hubs. The
components of $`G - H`$ are the *pieces*. A piece has at most $`K`$ vertices.
Each of its vertices has at most $`2C`$ neighbors in $`H`$, and at most one in
$`L`$.

For a piece $`P`$, let $`a`$ and $`b`$ be the numbers of its vertices in $`A`$
and in $`B`$, and $`e`$ the number of its *inner edges*. Let $`s`$ and $`s'`$ be
the numbers of *hub edges* that join $`P`$ to hubs in $`A`$ and in $`B`$. Then
$`M_P = e + s + s'`$ is the number of edges at $`P`$, and
$`\sum_P M_P \le m`$. Since $`G`$ and $`P`$ are connected, $`s + s' \ge 1`$ and
$`a + b \le e + 1`$. Hence

```math
a + b \le M_P, \qquad \text{and} \qquad
e^2 \ge ss' \ \text{ or } \ a + b \le s + s'. \tag{1}
```

For the second claim, let $`e^2 < ss'`$. Then $`s, s' \ge 1`$ and
$`2e < s + s'`$, so $`a + b \le e + 1 \le (s + s' + 1)/2 \le s + s'`$.

## Three cevians

Let $`0 < c < 1`$, and let $`\vartheta`$ be uniform on $`[0, 1]`$. In the
triangle with the vertices $`(0, 0)`$, $`(0, 1)`$ and $`(1, 1)`$, each of the
following points $`(X, Y)`$ is uniform on a cevian, that is, on a segment from a
vertex to the opposite side.

| Cevian | $`X`$ | $`Y`$ | $`Y - X`$ |
| :--- | :--- | :--- | :--- |
| I | $`\vartheta`$ | $`c + (1 - c)\vartheta`$ | $`c(1 - \vartheta)`$ |
| II | $`c\vartheta`$ | $`\vartheta`$ | $`(1 - c)\vartheta`$ |
| III | $`c(1 - \vartheta)`$ | $`c + (1 - c)\vartheta`$ | $`\vartheta`$ |

So $`X`$, $`Y`$, $`Y - X`$ and $`1 - X`$ are uniform on the following intervals.

| Cevian | $`X`$ | $`Y`$ | $`Y - X`$ | $`1 - X`$ |
| :--- | :--- | :--- | :--- | :--- |
| I | $`[0, 1]`$ | $`[c, 1]`$ | $`[0, c]`$ | $`[0, 1]`$ |
| II | $`[0, c]`$ | $`[0, 1]`$ | $`[0, 1 - c]`$ | $`[1 - c, 1]`$ |
| III | $`[0, c]`$ | $`[c, 1]`$ | $`[0, 1]`$ | $`[1 - c, 1]`$ |

**Lemma 2** (three cevians). *Let $`a, b, e, s, s' > 0`$ and
$`M = e + s + s'`$. Suppose that $`a + b \le M`$, and that $`e^2 > ss'`$ or
$`a + b \le s + s'`$. Then there are a $`c \in (0, 1)`$ and a mixture of the
three cevians for which*

```math
a f_X + b f_Y \le M \qquad \text{and} \qquad
e f_{Y - X} + s f_Y + s' f_{1 - X} \le M \tag{2}
```

*on $`[0, 1]`$, except perhaps at $`c`$ and $`1 - c`$.*

*Proof.* First let $`e^2 > ss'`$. We can increase $`a`$ until $`a + b = M`$. Put

```math
r = \frac{ae + bs'}{be + as}, \qquad c = \frac{r}{1 + r}, \qquad
p = \frac{rs}{e}, \qquad p' = \frac{s'}{re}.
```

Then $`p < 1`$, since $`s(ae + bs') < e(be + as)`$ is the same as
$`ss' < e^2`$. For the same reason, $`p' < 1`$. Use the cevians with the
probabilities

```math
p_1 = \frac{p(1 - p')}{1 - pp'}, \qquad
p_2 = \frac{p'(1 - p)}{1 - pp'}, \qquad
p_3 = \frac{(1 - p)(1 - p')}{1 - pp'}.
```

They have the sum $`1`$, and $`p_1 = p(1 - p_2)`$ and $`p_2 = p'(1 - p_1)`$.

- *Lengths.* By the table, the left side of the second inequality can only jump
  at $`c`$ and at $`1 - c`$. The jump at $`c`$ is
  $`s(p_1 + p_3)/(1 - c) - ep_1/c`$, which is $`0`$ because
  $`p_1 = p(1 - p_2)`$ and $`c/(1 - c) = r`$. In the same way, the jump at
  $`1 - c`$ is $`s'(p_2 + p_3)/c - ep_2/(1 - c) = 0`$. So the left side is
  constant. Its integral is $`e + s + s'`$, so it is equal to $`M`$.
- *Labels.* The left side of the first inequality can only jump at $`c`$, by
  $`b(1 - p_2)/(1 - c) - a(1 - p_1)/c`$. This is $`0`$ if
  $`br(1 - p_2) = a(1 - p_1)`$, that is, if $`br(1 - p') = a(1 - p)`$. This is
  how $`r`$ was chosen. So the left side is constant as well, and equal to
  $`a + b = M`$.

Now let $`a + b \le s + s'`$. Cevian I alone, with $`c = e/(e + s)`$, gives
$`e/c = s/(1 - c) = e + s`$. So the lengths have the constant density $`M`$. The
labels have density at most $`a + b/(1 - c) = a + b + eb/s`$. By symmetry,
cevian II alone with $`c = s'/(e + s')`$ also gives the lengths density $`M`$,
and the labels at most $`a + b + ea/s'`$. The smaller one of $`b/s`$ and
$`a/s'`$ is at most $`(a + b)/(s + s')`$. So one of the two choices gives at
most $`(a + b)M/(s + s') \le M`$. $`\square`$

**Examples.** A leg of a comet with center in $`A`$ has $`a = b = e = s = 1`$
and $`s' = 0`$. The formulas still work, and give $`r = p = 1/2`$ and
$`p' = 0`$. So $`c = 1/3`$, and the cevians I and III have probability $`1/2`$
each. For $`c = 1/2`$, the three cevians are the medians of the triangle. If
$`s' = 0`$, then cevian II is not needed. This is the case for all the pieces of
a tree that are only attached to hubs in $`A`$.

We checked Lemma 2 in exact arithmetic for many parameters with
[`check_lemmas.py`](../../scripts/0014/check_lemmas.py).

## Placing the pieces

**Lemma 3.** *For every piece $`P`$ there are a random pair $`(X, Y)`$ and a
$`c \in (0, 1)`$ with the following properties. Let
$`\Pi = \{0, c, \frac12, 1 - c, 1\}`$. For an interval $`I`$ between two
consecutive points of $`\Pi`$, let $`f_X(I)`$ be the maximum of the density of
$`X`$ on $`I`$, and similarly for $`Y`$, $`Y - X`$ and $`1 - X`$.*

1. *The numbers $`X`$, $`Y`$, $`Y - X`$ and $`1 - X`$ are in $`[0, 1]`$, and
   their distance from $`\Pi`$ is always at least $`10\lambda`$.*
2. *All the densities are at most $`3/\sigma`$.*
3. *For every $`I`$, both $`a f_X(I) + b f_Y(I)`$ and
   $`e f_{Y - X}(I) + s f_Y(I) + s' f_{1 - X}(I)`$ are at most
   $`(1 + 3\sqrt{\sigma}) M_P`$.*

*Proof.* Let $`M = M_P`$. Add $`\sigma M`$ to each of $`a`$, $`b`$, $`s`$ and
$`s'`$, and $`2\sqrt{\sigma} M`$ to $`e`$. By (1), the new numbers satisfy the
conditions of Lemma 2: if $`e^2 \ge ss'`$, then

```math
(e + 2\sqrt{\sigma} M)^2 \ge ss' + 4\sigma M^2
  > (s + \sigma M)(s' + \sigma M).
```

Take the pair in Lemma 2 for the new numbers. The right side of (2) is now
$`(1 + 2\sqrt{\sigma} + 2\sigma) M`$. Every coefficient on the left is at least
$`\sigma M`$, so the densities are at most $`2/\sigma`$. Finally, condition
$`(X, Y)`$ on the event that $`X`$, $`Y`$ and $`Y - X`$ have distance at least
$`10\lambda`$ from $`\Pi`$. Then the same holds for $`1 - X`$. The event fails
with probability at most
$`3 \cdot 5 \cdot 20\lambda \cdot 2/\sigma \le \sigma`$. Hence the densities
grow by a factor of at most $`1 + 2\sigma`$, and (2) gives the claim.
$`\square`$

**Range and activity.** In part 1 of Theorem 1, let
$`N = \lceil (1 + \rho) m \rceil`$, and call all pieces *active*. In part 2, let
$`N = m`$, and let each piece be active with probability $`1 - \rho`$,
independently. In both cases, the active pieces have at most
$`(1 - \rho/2 + o(1)) N`$ edges with high probability.

**Cells.** Let $`q = |L|^2`$ and $`\ell = \lceil 800 q/\rho \rceil`$. These
numbers are bounded in terms of $`\theta`$ and $`\rho`$. For
$`0 \le k < \lfloor (N + 1)/(2\ell) \rfloor`$, the integers in
$`[k\ell, (k + 1)\ell)`$ form a *cell* $`Q`$, and $`Q^* = N - Q`$ is the
*opposite* cell. Together they form a *block*. The cells cover
$`\{0, \ldots, N\}`$, except for fewer than $`2\ell`$ integers near $`N/2`$. An
element of a cell is *central* if its distance from all integers outside of the
cell is more than $`q`$.

**Random placement.** For an active piece $`P`$, choose $`(X, Y)`$ as in Lemma
3. Every vertex $`w`$ of $`P`$ gets the random label

```math
p(w) = \lfloor NX + \tau N \xi_w \rfloor \ \text{ for } w \in A, \qquad
p(w) = \lfloor NY + \tau N \xi_w \rfloor \ \text{ for } w \in B,
```

where the $`\xi_w`$ are independent and uniform on $`[0, 1]`$. If $`w`$ has a
neighbor in $`L`$, then we condition $`\xi_w`$ on the event that $`p(w)`$ is
central. The hubs will have labels in $`[0, \nu N]`$ and in
$`[N - \nu N, N]`$. Since $`2\tau + \nu < \lambda`$, the following holds.

- The labels of the pieces, and the lengths of the edges at the pieces, are in
  $`[9\lambda N, (1 - 9\lambda) N]`$. Their distance from $`N/2`$ is at least
  $`9\lambda N`$.
- We have $`f(x) < f(y)`$ for every edge $`xy`$ at a piece, with $`x \in A`$ and
  $`y \in B`$.

**Densities.** Let $`z`$ be an integer. At most one of the intervals $`I`$ in
Lemma 3 contains a point that is allowed by part 1 of the lemma and is within
$`2\lambda`$ of $`z/N`$. If there is one, denote it by $`I(z)`$. A vertex in
$`P \cap A`$ gets the label $`z`$ with probability at most
$`(1 + \rho/100) f_X(I(z))/N`$, and with probability $`0`$ if there is no such
interval. Here the factor accounts for the noise, the rounding, and the
condition on central labels, which excludes at most $`2q \le \rho\ell/400`$
elements of each cell. The same is true for vertices in $`P \cap B`$ with
$`f_Y`$, and for the event that an edge has length $`z`$. In this case, we use
$`f_{Y - X}`$ for inner edges, $`f_Y`$ for the edges to hubs in $`A`$, and
$`f_{1 - X}`$ for those to hubs in $`B`$. In particular, all of these
probabilities are at most $`4/(\sigma N)`$.

The interval $`I(z)`$ is the same for all $`z`$ in a cell for which it exists,
and $`I(N - z) = 1 - I(z)`$. So Lemma 3 gives the following bounds. For a cell
$`Q`$ and $`x \in L`$, let $`\alpha_x(Q)`$ be the maximum over $`z \in Q`$ of
the expected number of neighbors of $`x`$ in active pieces that get the label
$`z`$. Let $`\alpha_A(Q)`$ be the sum of $`\alpha_x(Q)`$ over
$`x \in L \cap A`$, and $`\alpha_B(Q)`$ the sum over $`x \in L \cap B`$. For
$`z \in Q`$, let $`\mu(z)`$ be the expected number of vertices without neighbors
in $`L`$ that get the label $`z`$, and $`\mu'(z)`$ the expected number of edges
at pieces that have length $`z`$ and no end in $`L`$. Then

```math
\alpha_A(Q) + \alpha_B(Q) + \mu(z) \le 1 - \frac{\rho}{3}, \qquad
\alpha_A(Q) + \alpha_B(Q^*) + \mu'(z) \le 1 - \frac{\rho}{3}. \tag{3}
```

For the second bound, note that an edge from a piece to a hub near $`N`$ has a
length close to $`z`$ if and only if its other end has a label close to
$`N - z`$. In part 2, the active pieces are random. But the expected values are
sums of independent terms of size $`O(1/N)`$, so (3) holds with high probability
for all $`z`$ and $`Q`$ simultaneously. From now on, we fix the set of active
pieces.

## Labeling the hubs

For a hub $`h`$, let $`\hat{f}(h) = f(h)`$ if $`h \in A`$, and
$`\hat{f}(h) = N - f(h)`$ if $`h \in B`$.

**Lemma 4.** *The hubs can be labeled so that the following holds.*

1. *We have $`f(a_0) = 0`$, $`f(b_0) = N`$, and $`\hat{f}(x) < q`$ for all
   $`x \in L`$.*
2. *We have $`2\ell \le \hat{f}(h) \le \nu N`$ for all $`h \in H \setminus L`$.*
3. *The edges between hubs have distinct lengths.*
4. *The hubs $`h \in H \setminus L`$ for which $`\hat{f}(h)`$ is in a given set
   of $`4\ell`$ consecutive integers have a total degree of at most
   $`8\theta m`$.*
5. *For every integer $`\Delta \ne 0`$, there are at most $`16\eta m`$ triples
   $`(w, h, h')`$ such that $`w`$ is in a piece, $`h`$ and $`h'`$ are neighbors
   of $`w`$ in $`H \setminus L`$, and
   $`\hat{f}(h) - \hat{f}(h') = \Delta`$.*

*Proof.* Let $`\hat{f}`$ take distinct values in $`\{0, \ldots, |L| - 1\}`$ on
$`L \cap A`$, and distinct multiples of $`|L|`$ less than $`q`$ on
$`L \cap B`$, with $`\hat{f}(a_0) = \hat{f}(b_0) = 0`$. Then the edges between
big hubs have distinct lengths $`N - \hat{f}(x) - \hat{f}(y)`$.

Next, label the hubs in $`\overline{L} \setminus L`$ in any order. Then label
the others, in an order in which each has at most $`2C`$ earlier neighbors
outside of $`\overline{L}`$. For each hub, choose the label at random, uniformly
among those that are allowed by 2 and 3 and not yet used. For the hubs in
$`\overline{L}`$, only a bounded number of labels are excluded. For the others,
at most $`\kappa m`$ labels are already used. Moreover, each of these hubs has
at most $`4C`$ neighbors that already have a label. Each such neighbor, together
with each of the at most $`C\kappa m`$ lengths that are already used, excludes
at most one label. So in all cases, at least $`\nu N/2`$ labels are allowed.

We need the following standard bound. Let $`X_1, X_2, \ldots`$ be random numbers
in $`[0, \beta]`$ whose conditional expectations, given the previous ones,
always have a sum of at most $`\mu_0`$. Then their sum is at least $`\gamma`$
with probability at most $`(\mathrm{e}\mu_0/\gamma)^{\gamma/\beta}`$. In 4 and
5, we consider the hubs in $`A`$ and in $`B`$ separately.

- In 4, a new hub adds at most $`\beta = \theta m`$. The sum of the conditional
  expectations is at most $`2m \cdot 4\ell \cdot 2/(\nu N) = O(1)`$. So the
  bound for $`\gamma = 4\theta m`$ is $`O(m^{-4})`$.
- In 5, a new hub forms such triples with at most two earlier hubs, so it adds
  at most $`\beta = 2\eta m`$. There are at most $`(2C)^2 n`$ triples in total,
  for all $`\Delta`$ together. So the sum of the conditional expectations is
  again $`O(1)`$, and the bound for $`\gamma = 8\eta m`$ is $`O(m^{-4})`$.

There are only $`O(m)`$ events of these two kinds. $`\square`$

## Reserving labels for the big hubs

If a vertex $`w`$ of a piece is adjacent to $`x \in L`$, then the label
$`z = p(w)`$ determines the length of $`wx`$. This length is
$`z - \hat{f}(x)`$ if $`x \in A`$, and $`(N - z) - \hat{f}(x)`$ if
$`x \in B`$. Since $`z`$ is central in some cell $`Q`$, the length is in $`Q`$
if $`x \in A`$, and in $`Q^*`$ if $`x \in B`$. So consider the cycle

```math
\text{labels in } Q \;-\; \text{lengths in } Q \;-\;
\text{labels in } Q^* \;-\; \text{lengths in } Q^* \;-\; \text{labels in } Q,
```

whose four edges belong to $`A`$, $`B`$, $`A`$ and $`B`$. For an edge that
belongs to $`A`$ and has the end "labels in $`Q'`$", where $`Q'`$ is $`Q`$ or
$`Q^*`$, let its weight be the sum over $`x \in L \cap A`$ of

```math
p_x(Q') = \Bigl(1 + \frac{\rho}{10}\Bigr) \alpha_x(Q') + \theta^2.
```

Do the same for $`B`$. By (3), the total weight at each of the four vertices of
the cycle is at most
$`(1 + \rho/10)(1 - \rho/3) + 3\theta \le 1 - \rho/5`$. In a bipartite graph,
such weights are the edge probabilities of a random matching. Choose such a
matching for each block, independently. For every edge in the matching, with the
end "labels in $`Q'`$", choose a big hub $`x`$ on the corresponding side with
probability proportional to $`p_x(Q')`$. We say that $`x`$ *owns* the labels in
$`Q'`$, and that the lengths at the other end of the edge are *taken*. So the
following holds.

- A big hub $`x`$ owns the labels in $`Q'`$ with probability $`p_x(Q')`$.
- The labels in a cell are not owned with probability at least $`\rho/5`$, and
  the lengths in a cell are not taken with probability at least $`\rho/5`$.
- Suppose that all neighbors of big hubs in the pieces get distinct central
  labels, each in a cell owned by its big hub. Then the edges at the big hubs
  have distinct lengths, and all these lengths are taken.

The last point holds because the length is an injective function of $`z`$ within
a cell, and different matching edges have different ends.

## Matching

**Theorem A** ([[11]][ref]; see [[12]][ref], Section 2). *For all $`k`$
and $`\zeta > 0`$ there is a $`\delta > 0`$ such that the following holds. Let
$`\mathcal{H}`$ be a hypergraph with edges of size at most $`k`$ and nonnegative
weights on the edges, with total weight $`W`$. If the edges at each vertex have
total weight at most $`1`$, and those that contain any two given vertices have
total weight at most $`\delta`$, then $`\mathcal{H}`$ has a matching with at
least $`(1 - \zeta) W`$ edges.*

(The usual form is about edge colorings of hypergraphs of maximum degree $`D`$.
Repeat each edge of weight $`\omega`$ exactly $`\lfloor \omega D \rfloor`$
times for a large $`D`$, and take the largest color class.)

For a weighted hypergraph, let $`\omega(g)`$ be the total weight of the edges
that contain the vertex $`g`$, and $`\omega(g, g')`$ that of the edges that
contain both $`g`$ and $`g'`$. We write $`x^+ = \max(x, 0)`$.

**Lemma 5.** *For all $`k`$ and $`\zeta > 0`$ there is a $`\delta > 0`$ such
that the following holds. Let $`\mathcal{H}`$ be a weighted hypergraph with
edges of size at most $`k`$ and total weight $`W \le 2m`$. Suppose that*

```math
\sum_g \bigl(\omega(g) - 1\bigr)^+ \le \delta m \qquad \text{and} \qquad
\sum_{\{g, g'\}} \omega(g, g')^2 \le \delta m.
```

*Then $`\mathcal{H}`$ has a matching with at least $`W - \zeta m`$ edges.*

*Proof.* Let $`\delta'`$ be the constant in Theorem A for $`k`$ and
$`\zeta/6`$, and let $`\delta = \zeta\delta'/3`$, where we may assume that
$`\delta' \le 1`$. Delete all edges that contain a pair with
$`\omega(g, g') > \delta'`$. They have a total weight of at most
$`\sum \omega(g, g')^2/\delta' \le \zeta m/3`$. Then lower the weights at every
vertex with $`\omega(g) > 1`$ until this is no longer the case. This costs at
most $`\delta m \le \zeta m/3`$. Now apply Theorem A. $`\square`$

**The hypergraph.** Its vertices are the active pieces, the labels
$`0, \ldots, N`$, and the lengths $`1, \ldots, N`$. (A label and a length are
different vertices, even if they are the same number.) For an active piece
$`P`$ and a possible outcome $`p`$ of its random placement, let $`E(P, p)`$
consist of $`P`$, the labels $`p(w)`$ of its vertices, and the lengths of all
edges at $`P`$ that have no end in $`L`$. This set has at most
$`k = 1 + K + 3CK`$ elements. We call $`E = E(P, p)`$ *admissible* if

- the label of every vertex of $`P`$ with a neighbor $`x \in L`$ is in a cell
  that is owned by $`x`$,
- the labels of the other vertices of $`P`$ are not owned, and
- the lengths in $`E`$ are not taken.

We call $`E`$ *generic* if its labels are distinct, its lengths are distinct,
and no block contains two labels, or a label and a length, or lengths from both
of its cells. Let $`q(E)`$ be the probability that $`P`$ is placed at $`p`$. If
$`E`$ is generic and admissible, let its weight be

```math
\omega(E) = \frac{q(E)}{\Pr[E \text{ is admissible}]},
```

and otherwise $`0`$. By the previous section, a matching of edges with positive
weights gives all its pieces distinct labels, and gives distinct lengths to all
the edges at these pieces.

**Lemma 6.** *With positive probability, there is a matching that contains all
but $`\zeta m`$ of the active pieces.*

*Proof.* We show that the expectations of the two sums in Lemma 5, and of
$`\sum_P |1 - \omega(P)|`$, are at most $`\delta' m`$, where $`\delta'`$ is
sufficiently small in terms of $`k`$ and $`\zeta`$. Then all the sums are small
for some outcome, and the lemma follows from Lemma 5.

*What a number determines.* If the label $`p(w)`$ is known, then the lengths of
the hub edges at $`w`$ are known as well. We say that these lengths and $`p(w)`$
are *determined by* $`w`$. The lengths of inner edges are not determined by any
single vertex.

Given $`X`$ and $`Y`$, the labels $`p(w)`$ are independent, and each value has
probability $`O(1/(\tau N))`$. Now take two linear combinations of these labels,
with bounded integer coefficients, that are linearly independent. The
probability that the first has a given value, and the second is in a given
interval of $`O(\ell)`$ integers, is $`O(\ell/(\tau N)^2)`$. There are at most
$`m`$ pieces, so the sum of these probabilities over all pieces is $`o(1)`$. We
call this the *joint bound*. For example, it applies to any two labels or
lengths in $`E`$ that are not determined by the same vertex, since each of them
is a linear combination of labels up to a constant.

*Almost all $`E`$ are generic.* Consider two elements that are determined by the
same $`w`$. If $`w`$ has the label $`z`$, then its hub edges with an end
$`h \notin L`$ have the length $`z - \hat{f}(h)`$ or
$`(N - z) - \hat{f}(h)`$, depending on the side. Moreover,
$`2\ell \le \hat{f}(h) \le \nu N`$, and all these numbers are far from
$`N/2`$. So the lengths are not in the block of $`z`$, and they are never in
opposite cells.

Now let $`e_1`$ and $`e_2`$ be two elements that are not determined by the same
vertex. If they are in the same block, then $`|e_1 - e_2| < \ell`$ or
$`|e_1 + e_2 - N| < \ell`$. Fix a label or a length $`g`$, and consider the sets
$`E \ni g`$. If $`g`$ is $`e_1`$ or $`e_2`$, then the joint bound applies.
Otherwise, it applies to $`g`$ and $`e_1 \mp e_2`$, unless these two are
linearly dependent. Since $`G`$ has no triangles, this only happens if $`g`$,
$`e_1`$ and $`e_2`$ are, in some order, the length of an inner edge $`xy`$, an
element determined by $`x`$, and an element determined by $`y`$. For example,
$`p(y) - p(x)`$ is the length of $`xy`$. In all these cases, $`e_1 - e_2`$ or
$`e_1 + e_2 - N`$ differs from one of the numbers $`\pm g`$ and $`\pm (N - g)`$
by at most $`2\nu N`$. But $`g`$ and $`N - g`$ are at least $`9\lambda N`$, and
$`2\nu N + \ell < 9\lambda N`$. So $`e_1`$ and $`e_2`$ are not in the same
block.

Hence for any label or length $`g`$, the sets $`E \ni g`$ that are not generic
have a total probability $`\sum q(E) = o(1)`$. The same is true for a piece
$`g`$, since $`e_1 \mp e_2`$ is in a given interval of $`O(\ell)`$ integers with
probability $`O(\ell/(\tau N))`$.

*Expectations.* It follows that $`\mathbb{E}[\omega(P)] = 1 - o(1)`$. Now let
$`g`$ be a label or a length in a cell $`Q`$, and condition on the state of its
block. For a generic $`E \ni g`$, the other elements of $`E`$ are in other
blocks, or are lengths in the same cell as the length $`g`$. So the conditional
probability that $`E`$ is admissible is either $`0`$, or the unconditional one
divided by the probability of the condition on $`g`$. We now use (3).

- If $`g`$ is a label that is owned by $`x`$, then the conditional expectation
  of $`\omega(g)`$ is at most
  $`\alpha_x(Q)/p_x(Q) \le 1/(1 + \rho/10) \le 1 - \rho/20`$.
- If $`g`$ is a label that is not owned, let
  $`t = \alpha_A(Q) + \alpha_B(Q)`$. The conditional expectation is at most

  $`\displaystyle \frac{1 - \rho/3 - t}{1 - (1 + \rho/10)t - 3\theta} \le 1 - \frac{\rho}{20}.`$
- If $`g`$ is a length that is not taken, the same holds with
  $`t = \alpha_A(Q) + \alpha_B(Q^*)`$. In the other cases, $`\omega(g) = 0`$.

*Variances.* Let $`E, E' \ni g`$ be generic. We call them *linked* if they
belong to the same piece, or share another element besides $`g`$, or if a block
other than that of $`g`$ contains elements of both. If they are not linked, then
they are admissible independently, given the state of the block of $`g`$. So the
expected conditional variance of $`\omega(g)`$ is at most

```math
\sum_{E, E' \text{ linked}} q(E)\, q(E')\,
  \frac{\Pr[E \text{ and } E' \text{ are admissible}]}
       {\Pr[E \text{ is admissible}]\,\Pr[E' \text{ is admissible}]}. \tag{4}
```

The fraction is a product over the blocks that meet both $`E`$ and $`E'`$. The
factor of a block is at most $`5/\rho`$, except if a label of $`E`$ and a label
of $`E'`$ in this block both have to be owned. Then it is at most
$`\theta^{-2}`$.

For each $`E`$, the sets $`E' \ni g`$ of the same piece have a total probability
of $`O(1/N)`$. All other links come from an element of $`E`$ and an element of
$`E'`$ in the same block. Suppose that one of these, say the one in $`E'`$, is
not determined by the same vertex as $`g`$. For each $`E`$, by the joint bound,
the possible $`E'`$ have a total probability of $`o(1)`$. So all these pairs
contribute $`o(1)`$ to (4).
In the remaining pairs, $`g`$ is determined by a vertex $`w`$ of the piece of
$`E`$ and by a vertex $`w'`$ of the piece of $`E'`$, and so are the elements
that form the link. There are two cases.

- *The element $`g`$ is a label.* Then $`g = p(w) = p(w')`$, and the link is
  between hub edges $`wh`$ and $`w'h'`$ with $`h, h' \notin L`$. If $`h`$ and
  $`h'`$ were on different sides, then up to reflection their lengths would
  differ by $`\hat{f}(h) + \hat{f}(h') \ge 4\ell`$. So they are on the same
  side, and $`|\hat{f}(h) - \hat{f}(h')| < \ell`$. For
  each $`E`$, by part 4 of Lemma 4, the possible $`E'`$ have a total probability
  of at most $`2C \cdot 8\theta m \cdot 4/(\sigma N)`$. If $`w`$ and $`w'`$ both
  have neighbors in $`L`$, then this is the owner $`x`$ of $`g`$ in both cases.
  So $`w'`$ is a common neighbor of $`x`$ and $`h'`$, and the total probability
  is at most $`O(C\ell \cdot \eta m/(\sigma N))`$.
- *The element $`g`$ is the length of a hub edge.* Let it be the edge $`wh`$ in
  $`E`$ and $`w'h'`$ in $`E'`$, with $`h, h' \notin L`$. Then the label of $`w`$
  is in the block of $`g + \hat{f}(h)`$, and any other hub edge $`wh_1`$ has the
  length $`g + \hat{f}(h) - \hat{f}(h_1)`$. The same holds for $`w'`$. So for
  each $`E`$, a link means that one of the numbers $`\hat{f}(h')`$ and
  $`\hat{f}(h') - \hat{f}(h_1')`$, where $`h_1' \notin L`$ is another neighbor
  of $`w'`$, is in one of at most $`2k`$ given intervals of fewer than
  $`2\ell`$ integers. By parts 4 and 5 of Lemma 4, the possible $`E'`$ have a
  total probability of at most
  $`2k(8\theta m + 2\ell \cdot 16\eta m) \cdot 4/(\sigma N)`$. If the labels of
  $`w`$ and $`w'`$ are in the same block, and both have to be owned, then
  $`w'`$ is a common neighbor of $`h'`$ and a big hub, and
  $`|\hat{f}(h') - \hat{f}(h)| < \ell`$. In this case, the total probability is
  at most $`O(\ell |L| \cdot \eta m/(\sigma N))`$.

So the expected conditional variance of $`\omega(g)`$ is at most

```math
O_{C, K, \rho, \sigma}\bigl(\theta + \ell\eta\,\theta^{-3}\bigr) + o(1).
```

Since $`\theta`$ is small in terms of $`C, K, \rho, \sigma`$ and $`\zeta`$, and
$`\eta`$ is small in terms of $`\theta`$ and $`\ell`$, this is as small as we
want. For pieces, all links are of the random kind, so the variance of
$`\omega(P)`$ is $`o(1)`$.

*Conclusion.* If a random number $`\omega`$ has mean at most $`1 - \beta`$, then
$`\mathbb{E}[(\omega - 1)^+] \le \mathrm{Var}(\omega)/(4\beta)`$. We apply this
with $`\beta = \rho/20`$ to the labels and lengths, given the state of the
block. So the first sum in Lemma 5 has a small expectation. In the second sum,
every pair contains a label or a length $`g`$. A pair $`E, E'`$ that shares
$`g`$ and another element is linked, and it is counted at most $`k`$ times. So
the expectation of the second sum is at most $`k`$ times the sum of (4) over all
$`g`$. Finally, $`\mathbb{E}\,|1 - \omega(P)| = o(1)`$ for every piece.
$`\square`$

## Proof of Theorem 1

Let $`\rho \le \varepsilon/10`$. Label the hubs by Lemma 4, and all but
$`\zeta m`$ of the active pieces by Lemma 6. All edges at these pieces have
distinct lengths in $`[9\lambda N, (1 - 9\lambda) N]`$.

**Part 1.** Here $`N = \lceil (1 + \rho) m \rceil \le (1 + \varepsilon) m`$. The
edges between hubs have distinct lengths that are at least $`(1 - 2\nu) N`$. The
pieces that are not labeled yet have at most $`\zeta K m`$ vertices, and at most
$`3CK\zeta m`$ edges. Order the vertices of each of these pieces so that each
has at most $`2C`$ earlier neighbors in the piece. Label them in this order,
with labels in $`(\nu N, 4\lambda N]`$ for the vertices in $`A`$, and in
$`[N - 4\lambda N, N - \nu N)`$ for those in $`B`$. No label in these intervals
has been used so far.

A new edge joins one of the ends of the range to the other. So the labeling
remains gracious, and the length of the new edge is at least
$`(1 - 8\lambda) N`$. No edge at a piece in the matching has such a length. A
vertex has at most $`4C`$ neighbors that already have a label. Together with the
at most $`(C\kappa + 3CK\zeta) m`$ lengths that are used by edges between hubs
and by other new edges, they exclude at most $`4C(C\kappa + 3CK\zeta) m`$
labels. At most $`\zeta K m`$ others are already in use. This is less than
$`3\lambda N`$, so there is always a choice for which all lengths are distinct.

**Part 2.** Here $`N = m`$, and $`n \le m + 1`$. Let $`\beta = \varepsilon/4`$.

*The case where $`|A| + (m - n)`$ and $`|B| + (m - n)`$ are at least
$`\beta m`$.* Let $`U_A`$ and $`U_B`$ be the numbers of vertices in $`A`$ and in
$`B`$ that have no label yet. Give the $`U_A`$ smallest unused labels to those
in $`A`$, and the $`U_B`$ largest unused ones to those in $`B`$. This is
possible, because there are $`U_A + U_B + (m + 1 - n)`$ unused labels.

Let us check that the labeling is gracious. An edge between two of these
vertices satisfies the condition by construction. All other edges at these
vertices go to hubs. So we need that the labels in $`[0, \nu m]`$ are not given
to $`B`$, and that those in $`[m - \nu m, m]`$ are not given to $`A`$. The first
claim holds if there are at most $`U_A + (m + 1 - n)`$ unused labels in
$`[0, \nu m]`$. The pieces that are not active contain at least
$`\rho(|A| - \kappa m) - o(m)`$ vertices in $`A`$ with high probability, and
$`m + 1 - n \ge 0`$. So

```math
U_A + (m + 1 - n) \ge \rho\bigl(|A| + (m - n) - \kappa m\bigr) - o(m)
  \ge \rho(\beta - \kappa) m - o(m) > \nu m + 1.
```

The second claim follows in the same way. All edges at the pieces in the
matching have distinct lengths. The others are the at most $`C\kappa m`$ edges
between hubs, the at most $`2\rho m`$ edges at pieces that are not active, and
the at most $`3CK\zeta m`$ edges at the other pieces that were not matched.
Together, these are at most $`\varepsilon m`$ edges.

*The case where $`|A| + (m - n) < \beta m`$.* Every edge has one end in $`B`$,
so

```math
\sum_{y \in B} (\deg(y) - 1) = m - |B| = |A| + (m - n) < \beta m.
```

Hence fewer than $`2\beta m`$ edges have an end in $`B`$ of degree at least two,
and the others are leaves. Label $`A`$ by $`0, \ldots, |A| - 1`$, with
$`f(a_0) = 0`$, and let $`f(b_0) = m`$. Go through the vertices of $`A`$ from
the largest label to the smallest. Give consecutive labels, starting with
$`|A|`$, to the leaves in $`B \setminus \{b_0\}`$ at these vertices. As the
label of the leaf increases, the label of its neighbor does not increase. So
these edges have distinct lengths. The remaining vertices in $`B`$ get any
unused labels that are at least $`|A|`$. Then every label on $`A`$ is smaller
than every label on $`B`$, and at least $`m - 2\beta m - 1`$ lengths are
distinct. The case where $`|B| + (m - n) < \beta m`$ follows from this one by
exchanging $`A`$ and $`B`$ and replacing $`f`$ by $`m - f`$. $`\blacksquare`$

## Proofs of the corollaries

**Proof of Corollary 2.** Trees have no $`K_3`$ minor, outerplanar graphs have
no $`K_4`$ minor, and planar graphs have no $`K_5`$ minor. Two vertices of a
tree, or of a graph of girth at least six, have at most one common neighbor. In
an outerplanar graph, they have at most two, since it does not contain
$`K_{2, 3}`$. So Theorem 1 applies if $`m \ge \max(m_0, 2/\eta)`$. For the last
claim, the number of common neighbors is at most the maximum degree.
$`\square`$

**Proof of Corollary 3.** Choose a bipartition $`(A_i, B_i)`$ of each $`G_i`$,
and a vertex in each $`A_i`$. Let $`G`$ be the graph that we get by identifying
these $`r`$ vertices. It is connected and bipartite, and has $`m`$ edges. For
$`t \ge 3`$, the graph $`K_t`$ has no cut vertex, so a $`K_t`$ minor of $`G`$
would be a minor of some $`G_i`$. Two vertices from different $`G_i`$ have at
most one common neighbor, and we may assume that $`\eta m_0 \ge 1`$. So Theorem
1 applies to $`G`$. It gives a gracious labeling $`f`$ with range at most
$`(1 + \varepsilon) m`$, and hence at most $`N`$, since $`N`$ is at least this
large. On each $`G_i`$, the labeling is injective, and the $`m`$ lengths of all
the edges together are distinct.

For $`0 \le j < x`$, map each $`G_i`$ to the integers by $`f`$ on $`A_i`$, and
by $`f + jN`$ on $`B_i`$. An edge of length $`d`$ now has the difference
$`d + jN`$, always with the larger number in $`B_i`$. Since
$`1 \le d \le N`$, these differences are distinct for all $`j`$ and all edges,
and they are in $`\{1, \ldots, xN\}`$. Here we use that $`f`$ is gracious.

1. Read the numbers modulo $`2xN + 1`$. The map is injective on each $`G_i`$:
   every vertex has a neighbor, so the values on $`A_i`$ are at most $`N - 1`$,
   and those on $`B_i`$ are larger than $`N`$ if $`j \ge 1`$. All numbers are at
   most $`xN`$. Every edge of $`K_{2xN + 1}`$ has a unique difference in
   $`\{1, \ldots, xN\}`$ up to sign. So the $`2xN + 1`$ translates of the $`x`$
   maps are edge-disjoint.
2. Let the two sides of $`K_{xN, xN}`$ be two copies of the integers modulo
   $`xN`$. Map $`A_i`$ to the first, and $`B_i`$ to the second. The differences
   from the first side to the second are distinct modulo $`xN`$. So the
   $`xN`$ translates of the $`x`$ maps are edge-disjoint. $`\square`$

In both cases, the fraction of the edges that are covered is $`m/N`$.

**Proof of Corollary 4.** Take a labeling $`f`$ from Theorem 1 for
$`\varepsilon/2`$, with range $`R \le (1 + \varepsilon/2) m`$ in part 1, and
$`R = m`$ in part 2. Every vertex has a neighbor, so $`f \le R - 1`$ on $`A`$,
and $`f \ge 1`$ on $`B`$.

1. Take $`2f`$ on $`A`$, and $`2f - 1`$ on $`B`$. The labels are at most
   $`2R - 1`$. They are distinct by parity, and an edge of length $`d`$ now has
   length $`2d - 1`$.
2. Take $`f + 1`$ on $`A`$, and $`f`$ on $`B`$. The labels are in
   $`\{1, \ldots, R\}`$, and an edge of length $`d`$ now has the difference
   $`d - 1 \ge 0`$. $`\square`$

## References

1. Alexander Rosa, "On certain valuations of the vertices of a graph," *Theory
   of Graphs (International Symposium, Rome, 1966)*, Gordon and Breach (1967),
   349–355.
2. Saad I. El-Zanati, Mary J. Kenig, and Charles Vanden Eynden, "[Near
   α-labelings of bipartite graphs][ekv]," *Australasian Journal of
   Combinatorics* **21** (2000), 275–285.
3. M. J. Grannell, T. S. Griggs, and F. C. Holroyd, "Modular gracious labelings
   of trees," *Discrete Mathematics* **231** (2001), 199–219.
4. Frank Van Bussel, "[Relaxed graceful labellings of trees][vb]," *Electronic
   Journal of Combinatorics* **9** (2002), R4.
5. Alexander Rosa and Jozef Širáň, "Bipartite labelings of trees and the
   gracesize," *Journal of Graph Theory* **19** (1995), 201–215.
6. Anna Adamaszek, Peter Allen, Codruț Grosu, and Jan Hladký, "[Almost all
   trees are almost graceful][aagh]," *Random Structures & Algorithms* **56**
   (2020), 948–987.
7. Shoham Letzter, Alexey Pokrovskiy, and Ella Williams, "[On the gracesize of
   trees][lpw]," *Journal of the Association for Mathematical Research* **4**
   (2026), 362–388.
8. Wolfgang Mader, "Homomorphieeigenschaften und mittlere Kantendichte von
   Graphen," *Mathematische Annalen* **174** (1967), 265–268.
9. Keith Edwards and Colin McDiarmid, "[New upper bounds on harmonious
   colorings][em]," *Journal of Graph Theory* **18** (1994), 257–267.
10. Noga Alon, Paul Seymour, and Robin Thomas, "[A separator theorem for
    nonplanar graphs][ast]," *Journal of the American Mathematical Society*
    **3** (1990), 801–808.
11. Nicholas Pippenger and Joel Spencer, "Asymptotic behavior of the chromatic
    index for hypergraphs," *Journal of Combinatorial Theory, Series A* **51**
    (1989), 24–42.
12. Dong Yeap Kang, Tom Kelly, Daniela Kühn, Abhishek Methuku, and Deryk
    Osthus, "[Graph and hypergraph colouring via nibble methods: a
    survey][nibble]," preprint (2021).

[ref]: #references
[ekv]: https://ajc.maths.uq.edu.au/pdf/21/ocr-ajc-v21-p275.pdf
[vb]: https://doi.org/10.37236/1621
[aagh]: https://arxiv.org/abs/1608.01577
[lpw]: https://arxiv.org/abs/2511.11331
[em]: https://doi.org/10.1002/jgt.3190180305
[ast]: https://doi.org/10.1090/S0894-0347-1990-1065053-0
[nibble]: https://arxiv.org/abs/2106.13733

## Lean formalization

**Status:** Complete (verified end-to-end with no `sorry`).

[`lean/Gracious.lean`](../../lean/Gracious.lean) proves Theorem 1 (`theorem_1`),
its version for all classes of graphs with (P1) and (P2)
(`theorem_1_for_classes`), and Corollaries 2 to 4 (`corollary_2`, `corollary_3`,
`corollary_3_for_trees`, `corollary_4`). Nothing is assumed: the facts about
excluded minors and the theorem on hypergraph matchings that we cite are proved
there too, in the form that we need. The definitions are in
[`lean/Gracious/Basic.lean`](../../lean/Gracious/Basic.lean). For example:

```lean
/-- An injective labeling by `0, …, N` in which every vertex of `A` has a smaller label than all
its neighbors. -/
structure IsGracious (G : SimpleGraph V) (A : Set V) (f : V → ℕ) (N : ℕ) : Prop where
  injective : Function.Injective f
  le : ∀ v, f v ≤ N
  lt : ∀ x ∈ A, ∀ y, G.Adj x y → f x < f y

/-- **Theorem 1.** -/
theorem theorem_1 (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∃ m₀ : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V) (A B : Set V),
      G.Connected → G.IsBipartiteWith A B → ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      m₀ ≤ G.edgeSet.ncard → CommonNeighborsLE (η * G.edgeSet.ncard) G →
      ∀ a₀ ∈ A, ∀ b₀ ∈ B,
        (∃ (N : ℕ) (f : V → ℕ), (N : ℝ) ≤ (1 + ε) * G.edgeSet.ncard ∧ IsGracious G A f N ∧
          f a₀ = 0 ∧ f b₀ = N ∧ Set.InjOn (length f) G.edgeSet) ∧
        ∃ f : V → ℕ, IsGracious G A f G.edgeSet.ncard ∧ f a₀ = 0 ∧ f b₀ = G.edgeSet.ncard ∧
          (1 - ε) * G.edgeSet.ncard ≤ (length f '' G.edgeSet).ncard
```

Mathlib has no planar graphs yet. So `corollary_2` defines planar graphs as
those without $`K_5`$ and $`K_{3,3}`$ minors, and outerplanar graphs as those
without $`K_4`$ and $`K_{2,3}`$ minors. The remark on the fraction of the edges
that the packings cover is not formalized.

The formal proof has the same structure as the proof above, but it is not a
transcription. It differs in these points:

- The degrees of the hubs have a gap: there are few edges at vertices whose
  degree is just below that of the big hubs, and these vertices become hubs too.
  So simple bounds for the second moments suffice.
- The labels of the hubs are chosen one after the other by averaging, not at
  random.
- Edge-relaxed labelings come from pieces with a total weight slightly below
  one.
