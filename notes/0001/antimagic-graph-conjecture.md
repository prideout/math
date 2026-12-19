# The Antimagic Graph Conjecture

- [Introduction](#introduction)
- [Trail constructions and regular graphs](#trail-constructions-and-regular-graphs)
- [Trees](#trees)
- [Dense graphs](#dense-graphs)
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

The conjecture is open for trees. The main difficulty is vertices of degree
$`2`$. In a tree $`T`$ with $`m`$ edges:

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

Two results cover graphs with sufficiently many edges:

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

## Known results

The graph $`K_2`$ is excluded throughout.

| Graphs | Status | References |
| :----- | :----- | :--------- |
| Paths, cycles, wheels, complete graphs | Antimagic | [1] |
| $`k`$-regular graphs, $`k \ge 2`$ | Antimagic | [5], [6], [7], [8] |
| Trees with at most one vertex of degree $`2`$ | Antimagic | [3], [4] |
| Caterpillars | Antimagic | [10] |
| Graphs with $`\delta(G) \ge c \log n`$ | Antimagic | [2] |
| Connected graphs with $`d_{\mathrm{avg}}(G) \ge d_0`$ | Antimagic | [9] |
| Trees | Open | |
| Connected graphs with $`d_{\mathrm{avg}}(G) < d_0`$ | Open | |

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
