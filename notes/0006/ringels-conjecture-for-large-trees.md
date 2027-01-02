---
abstract: >-
  Ringel conjectured in 1963 that for every tree $T$ with $n$ edges, the edge
  set of the complete graph $K_{2n+1}$ can be partitioned into $2n+1$ copies of
  $T$. We give a proof for all sufficiently large $n$, a theorem of Montgomery,
  Pokrovskiy, and Sudakov, following the strategy of their paper. If the
  vertices of $K_{2n+1}$ are the integers modulo $2n+1$, and each edge is
  colored by the cyclic distance between its ends, then it is enough to find a
  rainbow copy of $T$, since its translates form the required partition. Trees
  that become small when the leaves at vertices with many leaves are deleted are
  embedded deterministically. Every other large tree has linearly many leaves
  with distinct parents, or linearly many disjoint long paths whose vertices
  have degree $2$. We remove these, embed the remaining forest at random, and
  restore almost all of the removed parts with nearly perfect matchings in
  hypergraphs. An absorbing structure then completes the embedding, so that
  every color is used exactly once. The statement of the theorem and the
  reduction to rainbow copies are formalized in Lean 4.
---

# Ringel's Conjecture for Large Trees

- [Introduction](#introduction)
- [Proof sketch](#proof-sketch)
- [Rainbow copies](#rainbow-copies)
- [Three kinds of trees](#three-kinds-of-trees)
- [Small cores](#small-cores)
- [Tools and constants](#tools-and-constants)
- [Embedding the forest](#embedding-the-forest)
- [Switchers](#switchers)
- [Bulk requests](#bulk-requests)
- [Exact completion](#exact-completion)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

**Theorem.** There is an $`n_0`$ such that for every $`n \ge n_0`$ and every
tree $`T`$ with $`n`$ edges, the edge set of the complete graph $`K_{2n+1}`$ can
be partitioned into $`2n+1`$ sets, each of which forms a graph isomorphic to
$`T`$.

In other words, $`2n+1`$ copies of any one large tree fit together, without
overlap, to form a complete graph. The numbers are forced: $`K_{2n+1}`$ has
$`\binom{2n+1}{2} = n(2n+1)`$ edges, and each copy of $`T`$ has $`n`$ of them.
The copies may share vertices, but not edges.

Ringel's conjecture [[2]][ref] asserts that this holds for every $`n \ge 1`$.
The theorem above was proved in [[1]][ref], and a more general statement was
proved by a different method in [[3]][ref]. Both results are for large $`n`$
only, and the full conjecture is open.

The copies can be chosen to be very symmetric. Let the vertices of $`K_{2n+1}`$
be the integers modulo $`2n+1`$, and color the edge $`xy`$ by its *cyclic
distance*, the number $`c \in \{1, \ldots, n\}`$ with $`y - x = \pm c`$. A copy
of $`T`$ is *rainbow* if its $`n`$ edges have $`n`$ different colors. The
translates $`x \mapsto x + i`$ of a rainbow copy are the $`2n+1`$ copies that we
want.

![A rainbow tree in K_9, its translate by 1, and K_9](figure1.svg)

*Figure 1. (a) a rainbow copy of a tree with 4 edges; (b) its translate by 1;
(c) the 9 translates form $`K_9`$.*

Some trees have an obvious rainbow copy:

- **Stars.** Put the center at $`0`$ and the leaves at $`1, \ldots, n`$.
- **Paths.** Visit $`0, n, 1, n-1, 2, \ldots`$ in this order. The colors are
  $`n, n-1, \ldots, 1`$.

Both examples only use the vertices $`0, \ldots, n`$. Such a rainbow copy is
called a *graceful labeling*, and whether every tree has one is also open
[[4]][ref]. The theorem is more accessible because $`T`$ has $`n+1`$ vertices
and may use any of $`2n+1`$ positions. There is no such slack for colors: every
color must be used exactly once.

## Proof sketch

The proof follows the strategy of [[1]][ref]. It finds a rainbow copy of $`T`$.

1. **Reduction.** The translates of a rainbow copy decompose $`K_{2n+1}`$ (Lemma
   1).
2. **Case split.** Every large tree has (A) many leaves with distinct parents,
   (B) many disjoint long paths whose vertices have degree 2, or (C) a *small
   core*: few vertices remain after deleting the leaves at vertices with many
   leaves (Lemma 2).
3. **Case C** is deterministic. Embed the core in a short interval, then attach
   the leaves on both sides of it (Lemma 3).
4. **Cases A and B: the forest.** Remove the special leaves or paths, which
   become *requests*. Embed the remaining forest at random. Beforehand, set
   aside a random set of colors for the requests, and random sets $`U, V, W`$ of
   vertices, called *reservoirs* (Lemmas 4–8).
5. **Switchers.** Use a few requests and the reservoir $`U`$ to build a
   structure that can absorb any $`b`$ colors out of a flexible set $`F`$
   (Lemmas 9 and 10).
6. **Bulk.** Serve almost all of the other requests in $`W`$ with a nearly
   perfect matching in a hypergraph (Lemma 11).
7. **Completion.** Serve the last requests in $`V`$, using up every color
   outside $`F`$ and all but $`b`$ colors of $`F`$. The switchers absorb those
   $`b`$.

Figure 2 shows how the lemmas are used.

```mermaid
flowchart TD
    L2[Lemma 2: case split] --> L3[Lemma 3: small cores]
    L2 --> L5[Lemma 5: building in rounds]
    L5 --> L8[Lemma 8: the forest]
    L4[Lemma 4: matchings] --> L8
    L6[Lemma 6: reservoirs] --> L8
    L7[Lemma 7: the pool] --> L8
    L8 --> L10[Lemma 10: switchers]
    L6 --> L10
    L9[Lemma 9: robust matchings] --> L10
    L8 --> L11[Lemma 11: bulk]
    L4 --> L11
    L10 --> E[Exact completion]
    L11 --> E
    L6 --> E
    L3 --> R[Rainbow copy of T]
    E --> R
    R --> T[Theorem]
    L1[Lemma 1: translates] --> T
```

*Figure 2. The structure of the proof.*

## Rainbow copies

Write $`N = 2n+1`$ and $`[n] = \{1, \ldots, n\}`$. From now on, the vertex set
of $`K_N`$ is $`\mathbb{Z}_N`$, and the edges are colored by cyclic distance.
For a set $`C`$ of colors, $`\pm C`$ is the set of all residues $`c`$ and $`-c`$
with $`c \in C`$.

**Lemma 1.** The $`N`$ translates of a rainbow copy of $`T`$ partition the edges
of $`K_N`$.

*Proof.* Translation preserves colors. As $`N`$ is odd, the $`N`$ translates of
an edge of color $`c`$ are distinct, so they are all $`N`$ edges of color $`c`$.
A rainbow copy has exactly one edge of each color. $`\square`$

It remains to find a rainbow copy of every large tree $`T`$.

## Three kinds of trees

A *bare path* is a path in $`T`$ whose vertices all have degree 2 in $`T`$. Let
$`p = 1/100`$, let $`\varepsilon > 0`$ be a small constant, and let
$`\lambda > 0`$ be small in terms of $`\varepsilon`$ and $`p^{1000}`$. Put
$`m = \lfloor \lambda n \rfloor`$.

**Lemma 2.** If $`n`$ is large, then at least one of these holds:

- **(A)** $`T`$ has $`m`$ leaves with distinct parents.
- **(B)** $`T`$ has $`m`$ vertex-disjoint bare paths of length 1000.
- **(C)** Deleting all leaves at vertices with at least 1000 leaves gives a tree
  with at most $`\varepsilon n`$ vertices.

*Proof.* Suppose that (A) and (C) fail. Fewer than $`m`$ vertices are parents of
leaves, so deleting *all* leaves gives a tree $`S`$ with at least
$`\varepsilon n - 1000m`$ vertices. Every leaf of $`S`$ is one of these parents,
so $`S`$ has fewer than $`m`$ leaves, and fewer than $`m`$ vertices of degree at
least 3. Remove from $`S`$ these vertices and all parents. What is left consists
of at most $`3m`$ paths whose vertices have degree 2 in $`T`$. They have at
least $`\varepsilon n - 1003m`$ vertices in total, so they can be cut into $`m`$
disjoint paths of length 1000. $`\square`$

## Small cores

**Lemma 3.** In case (C), $`T`$ has a rainbow copy.

*Proof.* Let $`S`$ be the remaining tree, the *core*, with
$`h \le \varepsilon n`$ vertices. Let $`R`$ be the set of core vertices that
lost leaves, and let $`l_v \ge 1000`$ be the number of leaves lost by $`v`$. We
embed $`S`$ in the interval $`[0, w]`$ with $`w = 10h`$.

*Order.* Add the vertices of $`R`$ one at a time. After each, keep adding every
vertex that has two neighbors among the vertices added so far. Finally, add the
rest of $`S`$ in the same way. No vertex ever has more than two earlier
neighbors, since $`S`$ has no cycles. Each forced vertex merges two components
of the forest on the added vertices, so the $`i`$-th vertex of $`R`$ is preceded
by at most $`2i`$ vertices.

*Greedy embedding.* Embed $`S`$ in this order. If $`j`$ vertices have been
placed, then at most $`5j+1`$ positions are forbidden for the next one: $`j`$
are occupied, at most $`4j`$ would repeat a color, and one would give both new
edges the same color. So there is always room in $`[0, w]`$, and each vertex can
be placed within $`5j+1`$ of either end.

*A large star.* Suppose that $`l_v \ge 2w`$ for some $`v`$. Start the order with
$`v`$, and place it at $`w`$. Join it to $`w + c`$ for the first $`2w`$ unused
colors $`c`$. Then go through the other unused colors in increasing order, and
through the positions $`u`$ of the parents that still need leaves in decreasing
order. Place each leaf at $`u - c`$. These positions are negative and strictly
decreasing, and they do not reach the leaves on the other side, as $`w`$ is much
smaller than $`n`$.

*No large star.* Suppose that $`l_v < 2w`$ for all $`v`$. Pair consecutive
vertices of $`R`$ in the order, and split each pair between a left and a right
group, so that the numbers of leaves in the two groups differ by at most $`4w`$.
Place left vertices as close to $`0`$ as possible, and right vertices as close
to $`w`$ as possible. By the greedy bound, the $`i`$-th closest vertex of each
group has distance at most $`60(i-1)`$ from its end.

Hand out the unused colors in increasing order, in blocks of sizes
$`1, 2, 4, 8, \ldots`$ that alternate between the groups, until a block has size
at least $`w`$. Then give one group all the colors it still needs, and the other
group the rest. Each group serves its vertices in order of distance from its
end. Within a block, however, the smallest colors go to the *farthest* vertices.
Leaves are placed at $`u - c`$ on the left, and at $`u + c`$ on the right.

Within a block, the new positions move strictly outwards. A block of size $`L`$
only involves the first $`2L`$ leaves of its group. Their parents have at least
1000 leaves each, so they are within $`120L/1000 < L/2`$ of the end. The
previous block, on the other side, used $`L/2`$ colors (and at least $`w`$ in
the two final steps). Therefore the new positions are outside $`[0, w]`$, and
beyond all earlier ones on the same side. Finally, the group that finishes first
uses no color above $`n - w`$, so a left and a right position differ by at most
$`w + (n - w) + n < N`$. The two sides do not meet. $`\square`$

## Tools and constants

In cases (A) and (B), let $`k = 1`$ or $`k = 1000`$ respectively, and
$`q = km/n`$. By the choice of $`\lambda`$, $`q`$ is much smaller than
$`p^{1000}`$. Every other constant is small in terms of the previous ones, in
this order:

```math
p,\ q,\ \rho,\ \tau,\ \beta,\ \delta,\ \eta,\ \nu .
```

There is one more constant $`\theta`$. In case (B), $`\theta = \tau`$. In case
(A), $`\theta`$ is chosen last. Finally, $`n`$ is large in terms of all of them.
Constants implied by $`O`$ and $`\Omega`$ may depend on $`k`$. "With high
probability" means with probability tending to 1, uniformly over all trees with
$`n`$ edges.

**Lemma 4** [[5]][ref]. Let $`r`$ be fixed and $`L \to \infty`$. An
$`r`$-uniform hypergraph with $`O(N)`$ vertices and $`e`$ edges, in which every
vertex is in at most $`L`$ edges and every pair of vertices is in $`o(L)`$
edges, has a matching with at least $`e/L - o(N)`$ edges. Repeated edges are
allowed.

Dummy vertices and edges make such a hypergraph nearly regular, and then the
theorem in [[5]][ref] colors its edges with $`(1 + o(1))L`$ matchings. One of
these has at least the average number of the original edges.

**Concentration.** McDiarmid's bounded differences inequality [[6]][ref] holds
for independent choices and for random permutations. If $`O(n)`$ such choices
determine a number, and each choice changes it by $`O(D)`$, then it is within
$`\delta n D`$ of its mean, except with probability $`e^{-\Omega(\delta^2 n)}`$.

**Averaging.** Call a set $`Y \subseteq \mathbb{Z}_N`$ of density $`y`$
*uniform* if all its nonzero Fourier coefficients
$`\frac{1}{N} \sum_{x \in Y} e^{-2\pi i j x/N}`$ are $`o(1)`$. Random sets are
uniform with high probability, and so is $`\pm C`$ for a random set $`C`$ of
colors. If $`Y`$ is uniform, then Parseval's identity gives, for *every*
function $`g : \mathbb{Z}_N \to [0,1]`$, even one that depends on $`Y`$,

```math
\sum_{x + z \in Y} g(x) = y \sum_x g(x) + o(N)
\quad \text{for all but } o(N) \text{ values of } z.
\qquad (1)
```

## Embedding the forest

In case (A), remove the $`m`$ leaves from $`T`$. In case (B), remove the
interior of the $`m`$ bare paths, and keep their endpoints. This leaves a forest
$`T_0`$ with $`n - km`$ edges, and $`m`$ *requests*. In case (A), a request is a
vertex that needs a leaf. In case (B), it is a pair of vertices that needs a
path of length $`k`$. No vertex is in two requests.

### Building the forest in rounds

**Lemma 5.** There is an $`s = s(\nu)`$ such that $`T_0`$ can be built as
follows:

1. Start with a forest $`T_1`$ with at most $`\nu n`$ vertices.
2. Add leaves to vertices of $`T_1`$ (the *star round*).
3. In each of at most $`s`$ *matching rounds*, add new leaves with distinct
   parents. Before a round, isolated vertices may be added, at most $`m+1`$ in
   total.
4. Between rounds, join existing vertices by paths of length 3, at most
   $`\nu n`$ in total.

*Proof.* Work backwards, with a small $`\alpha`$ and a large $`J`$. While at
least $`\alpha n`$ vertices are parents of leaves, delete one leaf of each. This
happens at most $`1/\alpha`$ times. Then delete all remaining leaves, as the
star round. Each leaf of the resulting forest $`T'`$ is the parent of a leaf
that was just deleted. So $`T'`$ has at most $`\alpha n`$ leaves, apart from
isolated vertices.

Mark the leaves, the vertices of degree at least 3, and the centers of the star
round. Also mark vertices along the remaining paths, so that $`T'`$ is cut into
$`O(\alpha n + n/J)`$ segments of length at most $`J`$. Let $`T_1`$ consist of
the marked vertices, all segments of length less than 6, and the first and last
edge of every other segment. Each longer segment is then extended from one end,
by one edge in each of at most $`J`$ matching rounds, and closed by a path of
length 3. $`\square`$

### Palettes and reservoirs

Let $`a_i`$ be the number of leaves in the $`i`$-th matching round. Partition
the colors $`[n]`$ uniformly at random into these *palettes*:

- $`P`$, with one color for each edge of the star round;
- $`C_1, \ldots, C_s`$ for the matching rounds, with $`|C_i| = a_i`$;
- $`Q`$ for the requests, with $`|Q| = km - \lfloor \tau n \rfloor`$;
- $`G`$, with all other colors. It has at least $`\tau n`$ colors, and is used
  for everything that must be embedded greedily.

Let $`I = [0, \eta n]`$. Every vertex of $`I`$ gets one of the labels
$`Z, U, V, W`$ with probability $`p`$ each, independently. Embed $`T_1`$
greedily in the vertices of $`I`$ without a label, with colors from $`G`$. This
is possible: for each $`x \in I`$, there are $`\Omega(\tau \eta n)`$ such
vertices $`y`$ for which $`xy`$ has a color in $`G`$, and $`\nu`$ is much
smaller than $`\tau \eta`$.

Now give the colors of $`P`$, in increasing order, to the centers of the star
round, in increasing order of position. This defines a nondecreasing function
$`\varphi : P \to I`$, which we extend to a nondecreasing function
$`\varphi : [n] \to I`$. The leaf of color $`c`$ can go to either vertex of the
*pair*

```math
\{\varphi(c) + c,\ \varphi(c) - c\}.
```

As $`\varphi`$ is nondecreasing with values in a short interval, we can discard
$`O(\eta n)`$ colors so that the remaining pairs are disjoint from each other
and from $`I`$. In each remaining pair, mark one of the two vertices at random.
If $`c \in P`$, then the marked vertex becomes the leaf of color $`c`$. The
other vertex gets one of the labels $`Z, U, V, W`$, with probability $`2p`$
each. Vertices outside $`I`$ and the pairs get each label with probability
$`p`$.

The vertices with label $`U`$ form the *reservoir* $`U`$, and similarly for
$`Z, V, W`$. Two facts make the pairs harmless:

- The marks and labels outside $`I`$ are independent of the palettes and of
  $`\varphi`$, and every vertex has each label with probability $`p`$.
- The two vertices of a pair differ by $`2c`$. As $`N`$ is odd, at most one pair
  has a given difference up to sign.

**Lemma 6.** Fix the palettes and $`\varphi`$. With high probability, all four
reservoirs are uniform. Moreover, let $`\mathcal{C}`$ be a family of
$`\Omega(N^a)`$ sets of at most $`\ell`$ vertices outside $`I`$, with a label
prescribed for each vertex. Suppose that no set contains a pair, and that each
vertex is in $`O(N^{a-1})`$ sets. Then at least $`\frac12 p^\ell |\mathcal{C}|`$
of the sets get the prescribed labels, except with probability
$`e^{-\Omega(n)}`$.

*Proof.* This is the concentration inequality, since each random choice affects
at most two vertices. $`\square`$

We use Lemma 6 for polynomially many families at once. In each application, the
random palettes make sure that the family is large, the second fact shows that
few of its sets contain a pair, and few of its sets meet $`I`$.

### The pool

Let $`H`$ be the set of vertices outside $`I`$ that have no label and are not
leaves of the star round. The matching rounds take place in $`H`$. Let
$`h = |H|/N`$, and let $`A = [n] \setminus (P \cup G)`$, so that
$`|A| \ge qn/2`$.

**Lemma 7.** With high probability, $`|H| = (1 - 4p)N - |P| + O(\eta n)`$, and

- $`|H \cap (H + z)| = (h^2 \pm \delta)N`$ for all $`z \ne 0`$;
- for all but $`o(n)`$ vertices $`u`$, the number of $`y \in H`$ for which
  $`uy`$ has a color in $`A`$ is $`(1 \pm \delta)\, 2h|A|`$.

*Proof.* First fix any nondecreasing $`\varphi : [n] \to I`$. Outside
$`O(\eta n)`$ vertices, each vertex is in $`H`$ with probability
$`1 - 4p - |P|/2n`$, and vertices in different pairs are independent up to
$`O(1/n)`$. Only $`O(1)`$ vertices $`y`$ are in a pair with $`y - z`$. For the
second claim, the events $`y \in H`$ and that $`uy`$ has a color in $`A`$ can
only be correlated if the color of $`uy`$ is also the color of the pair of
$`y`$. There are $`O(n)`$ such $`(u, y)`$ in total, so they matter for only
$`O(1/\delta)`$ vertices $`u`$. Hence the means are as claimed.

By concentration, the claims fail for this $`\varphi`$ with probability at most
$`e^{-\Omega(\delta^2 q^2 n)}`$. The actual $`\varphi`$ depends on the palettes,
but there are only $`e^{O(\eta \log(1/\eta) n)}`$ nondecreasing functions
$`[n] \to I`$. As $`\eta`$ is small in terms of $`\delta`$ and $`q`$, a union
bound covers all of them. $`\square`$

### The embedding

**Lemma 8.** With high probability, $`T_0`$ has a rainbow copy that uses no
vertex of $`U, V, W`$ and no color of $`Q`$. In case (A), there is also a
constant $`\gamma > 0`$, independent of $`\theta`$, such that for every color
$`c`$, at least $`\gamma n`$ requests $`x`$ satisfy $`x + c \in U`$, and at
least $`\gamma n`$ satisfy $`x + c \in V`$.

*Proof.* The forest $`T_1`$ and the star round are already embedded, except for
$`O(\eta n)`$ star edges with discarded colors.

*Greedy steps.* By Lemma 6, every vertex has $`\Omega(n)`$ neighbors in $`Z`$ by
colors in $`G`$, and any two vertices are joined by $`\Omega(n^2)`$ rainbow
paths of length 3 with colors in $`G`$ and interior in $`Z`$. The implied
constants depend only on $`p`$ and $`\tau`$, and $`\beta`$ is much smaller. So
we can embed up to $`\beta n`$ edges of $`T_0`$ greedily, with new vertices in
$`Z`$ and new colors in $`G`$. We do this for the discarded star edges, for the
paths of length 3, for all matching rounds with $`a_i < \beta n/4s`$, and for
the edges that the other rounds miss.

*Matching rounds.* Choose disjoint random sets $`B_i \subseteq H`$ with
$`|B_i| = \lfloor \frac32 a_i \rfloor`$. There is room for them, and for the
$`m+1`$ isolated vertices, because $`|P| + \sum a_i \le n`$ gives

```math
|H| - \tfrac32 \textstyle\sum a_i \ge (2 - 8p - \tfrac32 - O(\eta))n > \tfrac25 n .
```

Consider a round with $`a = a_i \ge \beta n/4s`$, and let $`X`$ be the set of
its parents, which are already embedded. With $`v = |B_i|/N`$, form the
3-uniform hypergraph with an edge $`\{x, c, y\}`$ whenever $`x \in X`$,
$`c \in C_i`$, $`y \in B_i`$, and $`xy`$ has color $`c`$. Two of these determine
the third up to two choices. We claim that the degrees are as follows.

- *Parents.* By Lemma 7 and the random choice of $`B_i`$ and $`C_i`$, all but
  $`o(n)`$ of the $`x`$ have degree $`(1 \pm 2\delta)\, 2va`$.
- *Colors.* Let $`f(z)`$ be the fraction of $`x \in X`$ with $`x + z \in B_i`$.
  Expand $`\sum_z (f(z) - v)^2`$ as a sum over pairs $`x, x' \in X`$. By Lemma
  7, it is at most $`O(\delta) v^2 N + o(N)`$. Restricting $`z`$ to $`\pm A`$
  can only decrease this, and then sampling $`C_i`$ from $`A`$ gives

  $`\displaystyle \frac{1}{a} \sum_{z \in \pm C_i} (f(z) - v)^2 \le O(\delta/q)\, v^2 + o(1).`$

  So all but an $`O(\kappa^2)`$ fraction of the $`c \in C_i`$ have degree
  $`(1 \pm \kappa)\, 2va`$, where $`\kappa = (\delta/q)^{1/4}`$.
- *New vertices.* By (1) for $`\pm C_i`$, all but $`o(n)`$ of the $`y`$ have
  degree at most $`(1 + o(1)) a^2/n`$. This is less than
  $`2va = (\frac32 + o(1)) a^2/n`$.

These bounds hold for all sets $`X`$ at once, because they only use
concentration for single vertices and for pairs $`x, x'`$. So it does not matter
how $`X`$ depends on the earlier rounds. Delete the exceptional vertices and
colors. Lemma 4 then gives a matching that misses at most $`O(\kappa) a + o(n)`$
of the $`a`$ leaves.

In total, the rounds miss at most $`O(\kappa) n + o(n)`$ leaves. The point is
that this bound does not depend on the number $`s`$ of rounds. So we may choose
$`\delta`$ in terms of $`\beta`$, then $`\eta`$ in terms of $`\delta`$, and only
then $`\nu`$, which determines $`s`$. All greedy steps together stay within
$`\beta n`$ edges.

*The extra property in case (A).* Reserve $`\beta n/4`$ of the greedy steps for
vertices that are requests and that are added in the star round or a matching
round. When such a vertex is reached, choose its position at random among the
available neighbors in $`Z`$ of its parent. For fixed $`c`$, Lemma 6 shows that
a positive fraction of these positions $`z`$ satisfies $`z + c \in U`$, and the
same holds for $`V`$. Concentration for martingales and a union bound over $`c`$
give the claim. $`\square`$

## Switchers

Let $`b = \lfloor \theta n \rfloor`$ and $`t = \lfloor \rho b/k \rfloor`$. Split
the unused palette $`Q`$ at random into

```math
|F_0| = 2b, \qquad |F| = b + kt, \qquad |R| = |Q| - 3b - kt .
```

The colors in $`F`$ are *flexible*: the completion will use $`kt`$ of them, but
we do not control which ones. The other $`b`$ colors must then be absorbed.

**Lemma 9** [[7]][ref]. If $`b`$ is large, there is a bipartite graph with
parts $`L`$ and $`Y \cup Y'`$ and maximum degree at most 100, where $`|L| = 3b`$
and $`|Y| = |Y'| = 2b`$, such that for every $`b`$-element set
$`Y'' \subseteq Y'`$ there is a perfect matching between $`L`$ and
$`Y \cup Y''`$.

Identify $`Y`$ with $`F_0`$, identify $`b + kt`$ vertices of $`Y'`$ with $`F`$,
and delete the rest of $`Y'`$. We get a bipartite graph $`\mathcal{B}`$ between
$`L`$ and $`F_0 \cup F`$ such that for every $`b`$-element set
$`F' \subseteq F`$, there is a perfect matching between $`L`$ and
$`F_0 \cup F'`$.

A *switcher* for the colors $`c_1, \ldots, c_d`$ is a set of requests, together
with a set of *fixed* colors of $`R`$, such that for each $`j`$, the requests
can be served with the fixed colors and $`c_j`$, each used exactly once, and
with new vertices in $`U`$.

**Lemma 10.** With high probability, we can assign to every $`u \in L`$ a
switcher for the neighbors of $`u`$ in $`\mathcal{B}`$, so that different
switchers share no requests, no fixed colors, and no vertices of $`U`$.

*Proof.* The switchers are built greedily. They use $`O(b)`$ requests, colors,
and vertices in total, so it is enough to show that the number of choices for
each part has the largest possible order of magnitude, with constants that do
not depend on $`\theta`$.

*Case (A).* Choose requests $`x_1, \ldots, x_d`$ with $`x_i + c_i \in U`$, which
is possible by Lemma 8. For each $`i < d`$, choose a fixed color $`e_i \in R`$
such that $`x_i + e_i`$ and $`x_{i+1} + e_i`$ are both in $`U`$. There are
$`\Omega(n)`$ choices by Lemma 6. To absorb $`c_j`$, serve $`x_j`$ with $`c_j`$,
serve $`x_i`$ with $`e_i`$ for $`i < j`$, and serve $`x_{i+1}`$ with $`e_i`$ for
$`i \ge j`$.

![A switcher for three colors](figure3.svg)

*Figure 3. A switcher that absorbs (a) $`c_1`$ or (b) $`c_3`$.*

*Case (B).* A single request $`(x, y)`$ is enough. Describe a path from $`x`$ to
$`y`$ by its steps in $`\mathbb{Z}_N`$. For $`2 \le i \le d`$, let
$`\sigma_i = (c_i - c_1)/2`$, and take a block of two steps

```math
z_i, \quad \sigma_i - z_i .
```

The path for $`c_j`$ has one step $`c_j`$ and all of these blocks, but if
$`j \ge 2`$, then the two steps of block $`j`$ change sign. This does not change
their colors. The sum of these steps is the same for all $`j`$:

```math
c_j + \sum_{i=2}^d \sigma_i - 2\sigma_j = c_1 + \sum_{i=2}^d \sigma_i
\qquad (\text{with } \sigma_1 = 0).
```

Add a free first step, a free step between any two consecutive parts, and more
free steps up to length $`k = 1000`$. There is room, since $`d \le 100`$. The
last step is determined by $`y - x`$. All $`d`$ paths now lead from $`x`$ to
$`y`$, and use the same $`k - 1`$ colors besides $`c_j`$.

If there are $`a`$ free parameters, then all but $`O(N^{a-1})`$ of the $`N^a`$
choices give genuine paths with distinct colors, as every coincidence is a
nontrivial linear equation. As $`R`$ is a random palette, $`\Omega(N^a)`$
choices have all fixed colors in $`R`$. The first step moves all interior
vertices together, so only $`O(N^{a-1})`$ choices contain a pair. By Lemma 6,
$`\Omega(N^a)`$ choices have all interior vertices in $`U`$. A given color or
vertex occurs in only $`O(N^{a-1})`$ choices. $`\square`$

**Accounting.** Let $`g`$ be the number of requests in switchers, so
$`g = O(b)`$. Together, the switchers have $`kg - 3b`$ fixed colors. Set aside
$`t`$ further *spare* requests. In case (A), choose them at random, so that for
every color $`c`$, at least $`\gamma t/4`$ of them satisfy $`x + c \in V`$. The
remaining

```math
M = m - g - t
```

requests form the *bulk*. Let $`C`$ be the set of all colors that are not used
by $`T_0`$, not fixed in a switcher, and not in $`F_0 \cup F`$. Then

```math
|C| = km - (kg - 3b) - 3b - kt = kM,
\qquad |C \setminus R| \le \tau n,
\qquad |R \setminus C| = O(b) .
\qquad (2)
```

So $`C`$ has exactly the right size, and it is almost a random palette.

## Bulk requests

**Lemma 11.** With high probability, all but $`r`$ bulk requests can be served
with distinct colors of $`C`$ and distinct new vertices in $`W`$, where
$`r = o(n)`$ in case (A), and $`r \le t/2k`$ in case (B).

*Proof in case (A).* Form the 3-uniform hypergraph of all edges $`xy`$ with
$`x`$ in the bulk, $`y \in W`$, and a color in $`C`$. As $`W`$ is uniform, (1)
shows that all but $`o(n)`$ of the requests and of the colors have degree
$`(1 + o(1))\, 2pM`$. By (1) for $`\pm R`$ and by (2), all but $`o(n)`$ of the
$`y \in W`$ have degree at most $`(q + o(1))M + 2\tau n`$, which is less than
$`2pM`$. Delete the exceptional vertices and apply Lemma 4. $`\square`$

*Proof in case (B).* Let $`D = \pm C`$, and let $`d = |D|/N = 2kM/N`$. By (2)
and $`\tau = \theta`$, the nonzero Fourier coefficients of $`D`$ are
$`O(\theta) + o(1)`$. Form the $`2k`$-uniform hypergraph with one edge for each
rainbow path of length $`k`$ that serves a bulk request $`(x, y)`$ with colors
in $`C`$ and interior in $`W`$. The edge consists of the request, the $`k`$
colors, and the $`k - 1`$ interior vertices. Let

```math
\Delta = d^k p^{k-1} N^{k-1} .
```

Below, constants may also depend on $`p`$ and $`q`$, but not on $`\theta`$. We
show that, after deleting a few exceptional vertices, all degrees are at most
$`(1 + O(\theta^2) + o(1))\Delta`$, and that there are at least
$`(1 - O(\theta^2) - o(1))M\Delta`$ edges. All pairs of vertices have codegree
$`O(N^{k-2}) = o(\Delta)`$: a request and one more vertex of the hypergraph
leave at most $`k - 2`$ free steps, and two colors or interior vertices leave at
most $`k - 3`$ free steps for each of the $`O(N)`$ requests. Then Lemma 4 gives
$`r \le O(\theta^2)n + o(n)`$. As $`t/2k`$ has order $`\theta n`$, this is
enough for small $`\theta`$.

*Counting walks.* For functions on $`\mathbb{Z}_N`$, let
$`Kg(x) = \frac1N \sum_{z \in D} g(x + z)`$, let $`Jg`$ be the mean of $`g`$,
and let $`\Pi g = 1_W g`$. The kernel of $`K \Pi K \Pi \cdots \Pi K`$, with
$`\ell`$ factors $`K`$, counts the walks of length $`\ell`$ between two given
vertices with steps in $`D`$ and interior in $`W`$. Write $`K = dJ + E`$. The
operator $`E`$ is diagonal in the Fourier basis, so its norm on $`L^2`$ is
$`O(\theta) + o(1)`$. As $`W`$ is uniform, $`E1_W`$ has norm $`o(1)`$. Expand
the product.

- The term with only $`J`$'s gives the main term.
- In a mixed term, some $`J`$ is next to some $`E`$, with $`\Pi`$ between them.
  This produces a factor $`E1_W`$, so the term is $`o(1)`$ outside $`o(N)`$
  exceptional endpoints.
- The term with only $`E`$'s is at most $`O(\theta^{\ell-2}) + o(1)`$, by
  Cauchy–Schwarz for the first and last factors.

So for $`\ell \ge 4`$, the number of walks between $`x`$ and $`y`$, both not
exceptional, is

```math
\bigl(d^\ell p^{\ell-1} + O(\theta^2) + o(1)\bigr) N^{\ell-1} .
\qquad (3)
```

*Requests.* Apply (3) with $`\ell = k`$. Only $`O(N^{k-2})`$ of these walks
repeat a vertex or a color. As no vertex is in two requests, only $`o(n)`$
requests have an exceptional endpoint. This also gives the bound on the number
of edges.

*Colors.* Fix a color, its sign, and its position on the path. This splits the
path into two segments, and the longer one has length at least 4. By repeated
use of (1), the numbers of shorter segments, with the step of the fixed color
added, are close to what they would be for random $`D`$ and $`W`$, for all but
$`o(N)`$ signed colors. Count the longer segments with (3). All but $`o(N)`$
signed colors have at most $`(d^{k-1}p^{k-1} + O(\theta^2) + o(1)) M N^{k-2}`$
paths. Summing over the $`2k`$ signs and positions gives
$`(1 + O(\theta^2) + o(1))\Delta`$, since $`2kM = dN`$.

*Interior vertices.* Fix $`w \in W`$ and its position, at distance $`i \le k/2`$
from the closer end of the path. By (3), there are at most
$`2d^{k-i}p^{k-i-1}N^{k-i-1}`$ choices for the longer segment, if $`w`$ is not
exceptional. If $`i \ge 2`$, there are at most $`2d^iN^{i-1}`$ choices for the
shorter one, because $`D`$ is close to the random set $`\pm R`$. These positions
contribute at most $`4k(M/N)p^{-k} \Delta`$ in total, which is less than
$`\Delta/4`$ since $`q`$ is much smaller than $`p^k`$. If $`i = 1`$, there is at
most one choice for the shorter segment, and the two such positions contribute
at most $`4M/(dpN) \cdot \Delta = 2/(kp) \cdot \Delta = \Delta/5`$. So the total
is less than $`\Delta`$. $`\square`$

## Exact completion

After Lemma 11, exactly $`kr`$ colors of $`C`$ are unused. The requests that
remain are the $`t`$ spare ones, the $`r`$ bulk ones, and those in switchers. We
serve the first two kinds with all $`kr`$ unused colors of $`C`$, with $`kt`$
colors of $`F`$, and with new vertices in $`V`$.

*Case (A).* For each of the $`r`$ unused colors $`c`$ of $`C`$, choose a new
spare request $`x`$ with $`x + c \in V`$. There are at least $`\gamma t/4`$
candidates, and each earlier choice excludes at most two. This works because
$`r = o(n)`$. Now $`t`$ requests remain. By Lemma 6, each of them has at least
$`p|F|/2`$ colors $`c \in F`$ with $`x + c \in V`$. As $`t \le \rho b`$ and
$`\rho`$ is much smaller than $`p`$, we can serve them greedily with $`t`$
colors of $`F`$.

*Case (B).* Let $`f = |F|/n`$. Any two vertices $`x, y`$ are joined by a rainbow
path of length $`k`$ with interior in $`V`$ that uses either

- $`k`$ colors of $`F`$, or
- one prescribed color outside $`F`$, and $`k - 1`$ colors of $`F`$.

This remains true if up to $`2\rho b`$ colors of $`F`$ and $`2\rho b`$ vertices
of $`V`$ are forbidden. For the second kind, make the prescribed color the
second step. By Lemma 6, there are $`\Omega(p^{k-1} f^{k-1} N^{k-2})`$ such
paths. By the uniformity of $`\pm F`$, only $`O(f^{k-2}N^{k-3})`$ of them
contain a given vertex or a given color of $`F`$. As $`b \le fn`$ and $`\rho`$
is small in terms of $`p`$ and $`k`$, most paths survive. The first kind is
similar, with one more factor $`fN`$ in both counts.

Use $`kr \le t/2`$ spare requests for the $`kr`$ unused colors of $`C`$, one
each, with $`k - 1`$ colors of $`F`$. Serve the remaining $`t + r - kr`$
requests with $`k`$ colors of $`F`$ each. The number of colors of $`F`$ used is

```math
kr(k - 1) + k(t + r - kr) = kt ,
```

and at most $`k(t + r) \le 2\rho b`$ colors and vertices are ever excluded.

*The switchers.* In both cases, exactly $`b`$ colors of $`F`$ are left. Let
$`F'`$ be the set of these colors. By Lemma 9, $`\mathcal{B}`$ has a perfect
matching between $`L`$ and $`F_0 \cup F'`$. Let each switcher absorb the color
that it is matched to. This serves the last requests, in $`U`$, and uses every
remaining color exactly once.

The vertices used for $`T_0`$, for the switchers, for the bulk, and for the
completion are disjoint. So we have a rainbow copy of $`T`$. All random events
hold with high probability, uniformly over all trees with $`n`$ edges. So there
is an $`n_0`$ that works for every tree, and Lemma 1 completes the proof of the
theorem. $`\blacksquare`$

## References

1. Richard Montgomery, Alexey Pokrovskiy, and Benny Sudakov, "A proof of
   Ringel's conjecture," *Geometric and Functional Analysis* **31**(3) (2021),
   663–720. [arXiv:2001.02665](https://arxiv.org/abs/2001.02665)
2. Gerhard Ringel, "Problem 25," in *Theory of Graphs and its Applications
   (Proceedings of the Symposium held in Smolenice in June 1963)*, Czechoslovak
   Academy of Sciences, Prague (1964).
3. Peter Keevash and Katherine Staden, "Ringel's tree packing conjecture in
   quasirandom graphs," *Journal of the European Mathematical Society*
   **27**(5) (2025), 1769–1826.
   [arXiv:2004.09947](https://arxiv.org/abs/2004.09947)
4. Alexander Rosa, "On certain valuations of the vertices of a graph," in
   *Theory of Graphs (International Symposium, Rome, 1966)*, Gordon and Breach,
   New York (1967), 349–355.
5. Nicholas Pippenger and Joel Spencer, "Asymptotic behavior of the chromatic
   index for hypergraphs," *Journal of Combinatorial Theory, Series A*
   **51**(1) (1989), 24–42.
6. Colin McDiarmid, "On the method of bounded differences," in *Surveys in
   Combinatorics, 1989*, Cambridge University Press (1989), 148–188.
7. Richard Montgomery, "Spanning trees in random graphs," *Advances in
   Mathematics* **356** (2019), Article 106793.
   [arXiv:1810.03299](https://arxiv.org/abs/1810.03299)

[ref]: #references

## Lean formalization

**Status:** Partial (statement and Lemma 1 only; no `sorry`).

[`lean/Ringel.lean`](../../lean/Ringel.lean) formalizes the statement of the
main theorem (`RingelForLargeTrees`) and proves Lemma 1
(`IsRainbow.isDecomposition` and `ringelForLargeTrees_of_rainbow`), reducing
the theorem to the existence of rainbow copies. The main body of the proof in
[[1]][ref]—Lemmas 2–11 and the probabilistic/absorber construction of rainbow
copies—is not formalized.

```lean
/-- The copies `T.map (f i)` of `T` decompose `G`: no two of them share an edge,
and together they have all edges of `G`. -/
def IsDecomposition {ι V W : Type*} (T : SimpleGraph V) (G : SimpleGraph W)
    (f : ι → V ↪ W) : Prop :=
  Pairwise (fun i j ↦ Disjoint (T.map (f i)) (T.map (f j))) ∧
    ⨆ i, T.map (f i) = G

/-- **Ringel's conjecture for large trees** (Montgomery, Pokrovskiy, and
Sudakov, 2021): if `n` is large, then `2n + 1` copies of any tree with `n` edges
decompose `K₂ₙ₊₁`. -/
def RingelForLargeTrees : Prop :=
  ∃ n₀, ∀ n ≥ n₀, ∀ T : SimpleGraph (Fin (n + 1)), T.IsTree →
    ∃ f : Fin (2 * n + 1) → Fin (n + 1) ↪ Fin (2 * n + 1),
      IsDecomposition T ⊤ f
```

**Other formalizations.** As of December 2026, we know of no complete Lean proof
of the theorem.

- The Formal Conjectures repository has
  [a statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2001.02665/RingelConjecture.lean)
  of the theorem, and of the stronger version in which the copies are translates
  of each other. Both are tagged as solved, which refers to the proof in
  [[1]][ref]. In Lean, their proofs are `sorry`.
- [Another project](https://github.com/walidelkersh/Ringel) is a partial
  formalization of the proof in [[1]][ref] that goes further than the code here.
  According to its documentation, it proves a case split like that of Lemma 2
  (with other thresholds) and Case C. Its main theorem assumes Cases A and B,
  the probabilistic part of the proof.
- [A third project](https://github.com/mbucic4/harmonious-trees) has a proof of
  a related theorem: every large tree with $`m`$ edges has a labeling by the
  integers modulo $`m`$, with one label used twice, such that the sums of the
  labels at the ends of the edges are distinct. It does not cover Ringel's
  conjecture.

This is based on the main statements and the documentation of these projects. We
have not built them or checked their proofs.
