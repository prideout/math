# The Antimagic Graph Conjecture

- [Introduction](#introduction)
- [Trail constructions and regular graphs](#trail-constructions-and-regular-graphs)
- [Why trees remain open](#why-trees-remain-open)
- [Dense graphs, linear size, and local cousins](#dense-graphs-linear-size-and-local-cousins)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

Let $`G = (V, E)`$ be a finite simple graph with $`m = |E|`$ edges. For any edge
labeling $`\ell : E \to \mathbb{N}`$, define the *vertex sum* at $`v \in V`$ to
be the total weight of all edges incident to $`v`$:

```math
s_\ell(v) = \sum_{e \in E : v \in e} \ell(e).
```

We say that $`\ell`$ is an **antimagic labeling** of $`G`$ if
$`\ell : E \to \{1, 2, \dots, m\}`$ is a bijection and $`s_\ell`$ is injective
on $`V`$—that is, $`s_\ell(u) \neq s_\ell(v)`$ for all distinct $`u, v \in V`$.
A graph that admits an antimagic labeling is called **antimagic**.

> **Antimagic Graph Conjecture** (Hartsfield and Ringel, 1990). *Every finite
> connected simple graph not isomorphic to $`K_2`$ is antimagic.*

Informally, if you have a connected network with $`m`$ links and deal out a deck
of cards numbered $`1`$ through $`m`$ onto its links—one card per link—you can
always deal them so that every node sees a different sum on the links touching
it. Unlike magic squares, which strive to make every line sum *equal*, an
antimagic labeling strives to break every tie simultaneously.

Why must $`K_2`$ be excluded? A single edge has $`m = 1`$, so its lone edge must
receive the label $`1`$. Both endpoints touch that exact same set of edges,
forcing $`s_\ell(u) = s_\ell(v) = 1`$. If connectivity is dropped, the same
argument rules out any $`K_2`$ component, and two isolated vertices would both
have the empty sum $`0`$. The natural extension of the conjecture therefore
concerns graphs with no $`K_2`$ component and at most one isolated vertex; this
is the form in which the dense-graph results below are stated.

![Small connected graphs and antimagic labelings](figure1.png)

Already on tiny graphs ([Figure 1](figure1.png)), the bijection constraint makes
the problem rigid:

- On the four-vertex path $`P_4`$ ($`m = 3`$), placing $`(1, 3, 2)`$ along the
  three edges yields the distinct vertex sums $`(1, 4, 5, 2)`$. In contrast,
  placing $`(1, 2, 3)`$ in monotone order would give $`(1, 3, 5, 3)`$, colliding
  at $`3`$.
- On the pentagon $`C_5`$ ($`m = 5`$), sequential labels $`(1, 2, 3, 4, 5)`$
  around the rim immediately succeed, giving sums $`\{3, 5, 6, 7, 9\}`$.
- On the complete graph $`K_4`$ ($`m = 6`$), assigning $`1, 2, 3`$ to a star at
  the central vertex and $`4, 5, 6`$ to the outer triangle separates the vertex
  sums into $`\{6, 10, 12, 14\}`$.

Every antimagic labeling obeys a strict global conservation law. Summing
$`s_\ell(v)`$ across all vertices counts each edge label $`\ell(e)`$ twice—once
at each of its two endpoints:

```math
\sum_{v \in V} s_\ell(v) = 2 \sum_{e \in E} \ell(e) = 2 \sum_{k=1}^{m} k = m(m + 1).
```

This handshaking identity becomes especially constraining on *regular* graphs,
where every vertex has the exact same degree $`k`$ and degree variation cannot
help separate vertex sums. Consider the **Petersen graph** ($`n = 10`$ vertices,
$`m = 15`$ edges, $`3`$-regular). Every vertex sum is the sum of three distinct
numbers from $`\{1, \dots, 15\}`$, so every sum lies between $`1 + 2 + 3 = 6`$
and $`13 + 14 + 15 = 42`$, and all ten sums must add up to
$`15 \times 16 = 240`$ (an average of $`24`$).

![Structured antimagic labeling of the Petersen graph](figure2.png)

Despite the symmetry of the Petersen graph, a clean three-tier cyclic rule
([Figure 2](figure2.png)) produces an antimagic labeling you can check at a
glance:

1. Label the outer pentagon sequentially with $`1, 2, 3, 4, 5`$.
2. Label the five radial spokes in shifted cyclic order $`8, 9, 10, 6, 7`$.
3. Label the five chords of the inner pentagram in star order
   $`11, 12, 13, 14, 15`$.

The five outer vertices land cleanly on the consecutive block
$`\{12, 13, 14, 15, 16\}`$ (summing to $`70`$), while the five inner vertices
land on the consecutive block $`\{32, 33, 34, 35, 36\}`$ (summing to $`170`$).
At the opposite extreme, one can even pack all ten vertex sums of the Petersen
graph into $`\{19, 20, 21, 22, 23, 25, 26, 27, 28, 29\}`$—skipping only the mean
$`24`$. That span of $`10`$ is algebraically optimal: ten strictly consecutive
integers $`a, a + 1, \dots, a + 9`$ sum to $`10a + 45`$, which is always odd and
can never equal $`240`$.

## Trail constructions and regular graphs

When Hartsfield and Ringel introduced antimagic graphs in *Pearls in Graph
Theory* (1990), they verified the conjecture for paths $`P_n`$ ($`n \ge 3`$),
cycles $`C_n`$, wheels $`W_n`$, and complete graphs $`K_n`$ ($`n \ge 3`$). Their
constructions share a unifying theme that still drives modern proofs: **walk
along a trail and deal labels in interleaved strands** so that adjacent edge
sums vary predictably.

Even cycles reveal why naive sequential walking is not enough. Suppose we walk
around $`C_n`$ and assign $`1, 2, \dots, n`$ in cyclic order. Along the interior
of the walk, consecutive edges sum to consecutive odd numbers:
$`1 + 2 = 3`$, $`2 + 3 = 5`$, $`\dots`$, $`(n - 1) + n = 2n - 1`$. Everything
hinges on the wrap-around vertex where edge $`n`$ meets edge $`1`$, giving sum
$`n + 1`$:

- When $`n`$ is **odd**, $`n + 1`$ is *even*, so it cannot collide with any of
  the odd sums $`3, 5, \dots, 2n - 1`$. Every odd cycle is therefore antimagic
  under plain cyclic numbering.
- When $`n = 2k`$ is **even**, $`n + 1 = 2k + 1`$ is *odd* and collides directly
  with the opposite vertex $`k + (k + 1) = 2k + 1`$
  ([Figure 3(a)](figure3.png)).

![Parity collision versus two-strand interleaving on C6](figure3.png)

The remedy ([Figure 3(b)](figure3.png)) is to split the cycle into two arcs
connecting a pole vertex to its antipode: deal the odd labels
$`1, 3, \dots, 2k - 1`$ along one arc and the even labels $`2, 4, \dots, 2k`$
along the other. On $`C_6`$, this produces the cyclic sequence
$`(1, 3, 5, 6, 4, 2)`$:

- Interior vertices on the odd arc have even sums $`4, 8, \dots`$ spaced by
  $`4`$.
- Interior vertices on the even arc have even sums $`6, 10, \dots`$ offset by
  $`2`$ mod $`4`$, so the two arcs never collide with each other!
- The two junction poles mix one odd and one even edge ($`1 + 2 = 3`$ and
  $`5 + 6 = 11`$), producing distinct *odd* sums that cannot collide with any
  interior vertex.

This exact philosophy—decomposing a graph into closed or open Eulerian trails
and alternating label ranges across trail steps so vertex sums stratify by
magnitude or parity—became the engine behind one of the major milestones on the
conjecture: **every $`k`$-regular graph with $`k \ge 2`$ is antimagic**.
Cranston (2009) first resolved regular bipartite graphs; Cranston, Liang, and
Zhu (2015) proved the conjecture for all odd-regular graphs; and Bérczi,
Bernáth, and Vizer (2015) and Chang, Liang, Pan, and Zhu (2016) independently
closed the remaining case of non-bipartite even-regular graphs.

## Why trees remain open

Given that every regular graph and every dense graph is known to be antimagic,
it is striking that the Hartsfield–Ringel conjecture remains **wide open for
trees**—arguably the simplest connected graphs in combinatorics.

The culprit is not branching, which actually helps, but **chains of vertices of
degree $`2`$**. In a tree $`T`$ with $`m`$ edges:

- A leaf ($`\deg = 1`$) has vertex sum $`s_\ell(v) = \ell(e) \in [1, m]`$.
- A branching hub ($`\deg \ge 3`$) sums three or more distinct labels and has
  several incident leaf or spine edges that can be permuted to nudge its total
  upward without disturbing distant vertices.
- A path vertex ($`\deg = 2`$) sums just two adjacent labels, landing in
  $`[3, 2m - 1]`$—overlapping both the leaf range $`[1, m]`$ and the lower
  branching range—while offering almost no local slack: changing either incident
  edge cascades down the path.

![Degree-2-free separation versus degree-2 crowding in trees](figure4.png)

[Figure 4](figure4.png) contrasts two $`10`$-vertex, $`9`$-edge trees. In
[Figure 4(a)](figure4.png), every vertex has degree $`1`$, $`3`$, or $`4`$.
Placing the largest labels $`8, 9`$ on the internal spine and $`1, \dots, 7`$ on
the pendant leaves automatically forces every leaf sum into $`\{1, \dots, 7\}`$
and lifts every internal hub to $`\{11, 24, 27\}`$, opening a clean gap between
the two degree classes. Kaplan, Lev, and Roditty (2009) made this stratification
systematic, and together with the follow-up work of Liang, Wong, and Zhu (2014)
this gives the theorem that **every tree with at most one vertex of degree
$`2`$ is antimagic**.

By contrast, the three-arm spider $`S_{3,3,3}`$ in [Figure 4(b)](figure4.png)
has six degree-$`2`$ vertices and only three leaves (and is not a caterpillar).
It is still antimagic—for instance via arm labels $`(1, 2, 4)`$, $`(3, 5, 7)`$,
and $`(6, 8, 9)`$ radiating from the hub—but its sorted vertex sums
$`(3, 4, 6, 7, 8, 9, 10, 12, 14, 17)`$ alternate incessantly among degrees
$`2, 1, 2, 1, 2, 1, 3, 2, 2, 2`$. Lozano, Mora, Seara, and Tey (2021) succeeded
in constructing antimagic labelings for all **caterpillars** (trees whose
non-leaf vertices form a single path), yet arbitrary trees with branching
chains of degree-$`2`$ vertices remain out of reach.

## Dense graphs, linear size, and local cousins

At the opposite end of the density spectrum, extra edges create overwhelming
combinatorial room, and probabilistic methods take over.

1. **Logarithmic minimum degree (Alon, Kaplan, Lev, Roditty, and Yuster,
   2004).** There exists an absolute constant $`c > 0`$ such that every
   $`n`$-vertex graph with minimum degree $`\delta(G) \ge c \log n`$ is
   antimagic. The proof combines probabilistic arguments with simple tools
   from analytic number theory and combinatorial techniques. The same paper
   shows that complete multipartite graphs (other than $`K_2`$) and
   all graphs with maximum degree $`\Delta(G) \ge n - 2`$ are antimagic.
2. **Large constant average degree (Eccles, 2016).** Improving the logarithmic
   minimum-degree requirement all the way down to linear edge count, Eccles
   proved the existence of an absolute constant $`d_0`$ (his proof gives
   $`d_0 = 4182`$) such that every graph with average degree
   $`d_{\mathrm{avg}}(G) = 2|E|/|V| \ge d_0`$, no $`K_2`$ component, and at
   most one isolated vertex is antimagic.

![Status of the Hartsfield-Ringel conjecture across graph regimes](figure5.png)

[Figure 5](figure5.png) summarizes where the conjecture stands today: every
sufficiently dense graph is settled, and inside the sparse regime
$`d_{\mathrm{avg}}(G) < d_0`$, regular graphs and several tree families are
settled, leaving **general trees and sparse irregular graphs** as the decisive
open frontier.

A closely related relaxation asks what happens if we drop the global bijection
onto $`\{1, \dots, m\}`$ and only require *adjacent* vertices to have distinct
sums using tiny integer weights $`\ell : E \to \{1, 2, 3\}`$. That local cousin
is the **1-2-3 Theorem** (conjectured by Karoński, Łuczak, and Thomason in 2004
and proved by Keusch in 2024) and its list-coloring generalization, the **List
1-2-3 Conjecture**—the subjects of the next two notes in this collection.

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

## Lean formalization

The statement of the Antimagic Graph Conjecture, together with proofs of the
$`K_2`$ obstruction, the vertex-sum handshaking identity
$`\sum_v s_\ell(v) = m(m + 1)`$, and machine-checked antimagic labelings for
$`K_1`$, $`P_3`$, $`P_4`$, $`C_3`$, $`C_4`$, $`K_4`$, and the Petersen graph
from [Figure 2](figure2.png), is formalized in
[`lean/PrideoutMath/Antimagic.lean`](../../lean/PrideoutMath/Antimagic.lean):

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
