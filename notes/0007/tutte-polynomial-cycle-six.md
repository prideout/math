---
date: 2026-12-19
pdf: true
abstract: >-
  We prove that the Tutte polynomial of a finite simple graph determines whether
  the graph contains a simple cycle of length at least six, settling an open
  question of Goodall, de Mier, Noble, and Noy. By block factorization and the
  irreducibility of block Tutte polynomials (Merino, de Mier, and Noy), the
  problem reduces to 2-connected blocks on at least six vertices. For such a
  block, we show that every cycle has length at most five if and only if the
  graph has at least $2n - 5$ edges, admits at least $n - 4$ pairwise
  edge-disjoint pairs of edges in series, and has no $6$-cycle. Necessity
  follows from the structure around a longest cycle. For sufficiency,
  contracting one edge from each of $n - 4$ disjoint series pairs produces a
  four-vertex weighted multigraph where any cycle of weight greater than six
  forces a cycle of weight six, which lifts back to a $6$-cycle. Finally, we
  recover the edge count, the exact $6$-cycle count, and the series-class sizes
  directly from the rank-size table encoded in the Tutte polynomial.
---

# The Tutte Polynomial Detects a Cycle of Length at Least Six

- [Introduction](#introduction)
- [Proof sketch](#proof-sketch)
- [Statistics from the Tutte polynomial](#statistics-from-the-tutte-polynomial)
- [A criterion for 2-connected graphs](#a-criterion-for-2-connected-graphs)
- [Block reduction and proof of the theorem](#block-reduction-and-proof-of-the-theorem)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

For a finite simple graph $`G = (V, E)`$, let $`r(A) = |V| - k(V, A)`$ be the
*rank* of an edge subset $`A \subseteq E`$, where $`k(V, A)`$ counts the
connected components of $`(V, A)`$ (including isolated vertices), and write
$`r = r(E)`$. The **Tutte polynomial** of $`G`$ is

```math
T_G(x, y) = \sum_{A \subseteq E} (x - 1)^{r - r(A)} (y - 1)^{|A| - r(A)}.
```

A *cycle* is a simple closed walk of length at least $`3`$ (chords in $`G`$ are
allowed).

**Theorem 1.** Let $`G`$ and $`H`$ be finite simple graphs. If
$`T_G(x, y) = T_H(x, y)`$ in $`\mathbb{Z}[x, y]`$, then $`G`$ has a cycle of
length at least $`6`$ if and only if $`H`$ does.

This resolves the $`C_6`$ question posed in the closing discussion of
[[1, §4]][ref] (equivalently, excluding $`C_6`$ as a minor is determined by the
Tutte polynomial).

Less formally, the Tutte polynomial is a two-variable algebraic summary of how
edge subsets split a graph into connected components. Non-isomorphic graphs can
share the exact same Tutte polynomial—for instance, all trees on $`n`$ vertices
have $`T(x, y) = x^{n-1}`$—so it is not obvious which structural properties can
be read off from $`T_G`$. Theorem 1 says that having a cycle of length $`6`$ or
more is one of them, even when $`G`$ and $`H`$ are disconnected or have
different numbers of vertices.

The proof centers on *series pairs*. In a bridgeless graph, call two distinct
edges **in series** if every cycle contains either both of them or neither. For
example, the two edges incident to any vertex of degree $`2`$ are in series,
though in general two edges in series need not share a vertex. Let $`p(J)`$
denote the maximum number of pairwise edge-disjoint pairs of edges in series,
and let $`c_6(J)`$ count the $`6`$-cycles of $`J`$.

![A 6-vertex graph of circumference 5 and the effect of adding one chord](figure1.svg)

*Figure 1. (a) A 2-connected graph on $`6`$ vertices with longest cycle length
$`5`$ and two disjoint series pairs (orange and blue). (b) Adding the chord
$`13`$ immediately creates the red $`6`$-cycle $`0\text{–}x\text{–}2\text{–}1\text{–}3\text{–}4\text{–}0`$.*

Figure 1(a) illustrates the critical $`6`$-vertex case: a $`5`$-cycle
$`0\text{–}1\text{–}2\text{–}3\text{–}4\text{–}0`$ plus one outside vertex $`x`$
joined to $`0`$ and $`2`$. Its longest cycle has length $`5`$, it has
$`m = 7 = 2n - 5`$ edges, and it has $`p = 2 = n - 4`$ disjoint series pairs
(orange at $`x`$, blue at $`1`$). Vertex $`1`$ is forced to have degree $`2`$:
adding the chord $`13`$ in Figure 1(b) destroys the blue series pair and
immediately creates a $`6`$-cycle.

## Proof sketch

The proof combines block factorization of the Tutte polynomial with a structural
characterization of 2-connected graphs of circumference at most $`5`$:

1. **Reduce to 2-connected blocks.** Every cycle lies inside a single
   2-connected block, and $`T_G`$ factors as the product of its block Tutte
   polynomials, each of which is irreducible in $`\mathbb{Q}[x, y]`$
   [[2]][ref]. Thus $`T_G = T_H`$ matches the blocks of $`G`$ and $`H`$ with
   equal Tutte polynomials. Blocks on at most $`5`$ vertices cannot contain a
   cycle of length $`\ge 6`$, so it remains to test a single 2-connected graph
   $`J`$ on $`n \ge 6`$ vertices.
2. **Characterize circumference $`\le 5`$ on a 2-connected block (Proposition
   1).** We prove that $`J`$ has no cycle of length $`\ge 6`$ if and only if
   $`m \ge 2n - 5`$, $`p(J) \ge n - 4`$, and $`c_6(J) = 0`$.
   - *Necessity:* Around a longest cycle of length $`h \le 5`$, 2-connectivity
     forces the $`n - h`$ outside vertices to form an independent set of
     degree-$`2`$ vertices, giving the edge bound and $`n - h`$ series pairs
     (plus one extra pair on the cycle when $`h = 5`$, as in Figure 1(a)).
   - *Sufficiency:* Contract one edge from each of $`n - 4`$ disjoint series
     pairs, giving its mate weight $`2`$ and all other edges weight $`1`$. This
     produces a weighted multigraph on just **four** vertices with at least
     $`3`$ simple weight-$`1`$ edges, where any cycle of weight $`> 6`$ forces
     a cycle of weight $`6`$ (Figure 2), lifting back to a $`6`$-cycle in $`J`$.
3. **Read the three quantities from $`T_J`$ (Lemmas 1 and 2).** Expanding
   $`T_J(1 + u, 1 + v)`$ yields the exact count $`N(k, s)`$ of $`k`$-edge
   subsets of rank $`s`$, hence $`m`$ and $`n = r + 1`$. From this table we
   recover both $`c_6(J)`$ (via even-edge-set generating polynomials and
   triangle-pair corrections) and the full multiset of series-class sizes
   (hence $`p(J)`$).

## Statistics from the Tutte polynomial

Substituting $`x = 1 + u`$ and $`y = 1 + v`$ turns $`T_J(1 + u, 1 + v)`$ into
the generating function for edge subsets by size and rank. Its highest
$`u`$-exponent is $`r`$, its highest $`v`$-exponent is $`m - r`$, and its
coefficients give the table

```math
N(k, s) = \#\{A \subseteq E : |A| = k,\; r(A) = s\}
        = [u^{r - s} v^{k - s}]\, T_J(1 + u, 1 + v).
```

When $`J`$ is connected and nonempty, $`T_J`$ also determines the order
$`n = r + 1`$.

An edge set is *even* if every vertex has even degree in it. Write
$`\mathcal{Z}(A)`$ for the $`\mathbb{F}_2`$-vector space of even subsets of
$`A`$ under symmetric difference (allowing multigraphs, where a loop adds $`2`$
to degree and counts as a $`1`$-cycle, and parallel edges form a $`2`$-cycle).
Choosing any subset of edges outside a spanning forest of $`(V, A)`$ determines
a unique completion to an even set using forest edges, so

```math
\dim \mathcal{Z}(A) = |A| - r(A).
```

Every nonempty even set decomposes into edge-disjoint cycles, and the cycles
are precisely the inclusion-minimal nonempty even sets.

**Lemma 1.** For any finite simple graph $`J`$, its Tutte polynomial determines
the number $`c_6(J)`$ of $`6`$-cycles.

*Proof.* Consider the polynomial

```math
W(z) = \sum_{k, s} N(k, s)\, 2^{k - s} z^k (1 - z)^{m - k}.
```

Since $`2^{k - s} = |\mathcal{Z}(A)|`$ for every $`k`$-edge subset $`A`$ of
rank $`s`$, summing first over an even set $`D`$ and then over all supersets
$`A \supseteq D`$ gives

```math
\sum_{D \subseteq A \subseteq E} z^{|A|} (1 - z)^{m - |A|} = z^{|D|},
```

so $`[z^6]W(z)`$ counts even edge sets of size $`6`$. Because $`J`$ is simple,
each such set is either a $`6`$-cycle or the union of two edge-disjoint
triangles (which meet in at most one vertex, so the pair is unique).

There are $`N(3, 2)`$ triangles. Moreover, unordered pairs of distinct
triangles sharing an edge are counted by $`N(5, 3)`$: their union is $`K_4`$
minus an edge, and conversely any $`5`$-edge simple graph of rank $`3`$ must
have a single nontrivial component of $`4`$ vertices and $`5`$ edges (splitting
rank $`3`$ across multiple components allows at most $`3 + 1 = 4`$ edges).
Subtracting all pairs of triangles and adding back those sharing an edge gives

```math
c_6(J) = [z^6]W(z) - \binom{N(3, 2)}{2} + N(5, 3). \qquad \square
```

**Lemma 2.** For any finite simple bridgeless graph $`J`$, its Tutte polynomial
determines the multiset of sizes of its series classes, and hence $`p(J)`$.

*Proof.* By cycle decomposition, two edges are in series if and only if their
coordinate functions agree on $`\mathcal{Z}(E)`$. For a nonempty set
$`S \subseteq E`$ of size $`j`$, restricting $`\mathcal{Z}(E)`$ to the
coordinates in $`S`$ has kernel $`\mathcal{Z}(E \setminus S)`$, so its image
has dimension

```math
(m - r) - \bigl((m - j) - r(E \setminus S)\bigr) = j - r + r(E \setminus S).
```

Because $`J`$ is bridgeless, every edge lies on a cycle, so no coordinate
vanishes identically on $`\mathcal{Z}(E)`$. Thus the image has dimension $`1`$
if and only if its sole nonzero vector is the all-ones vector—that is, all
edges of $`S`$ lie in a single series class.

Let $`a_i`$ count series classes of size $`i`$. Counting such sets $`S`$ by
their complements $`E \setminus S`$ gives

```math
N(m - j,\; r + 1 - j) = \sum_{i = j}^{m} \binom{i}{j} a_i
\qquad (1 \le j \le m).
```

This upper-triangular system has $`1`$s on the diagonal, so solving from
$`j = m`$ downward recovers every $`a_i`$, and hence
$`p(J) = \sum_{i = 1}^{m} a_i \lfloor i / 2 \rfloor`$. $`\square`$

## A criterion for 2-connected graphs

Here *2-connected* means connected on at least $`3`$ vertices with no cut
vertex. Every 2-connected graph has minimum degree at least $`2`$ and is
bridgeless.

**Proposition 1.** Let $`J`$ be a finite simple 2-connected graph with
$`n \ge 6`$ vertices and $`m`$ edges. Every cycle of $`J`$ has length at most
$`5`$ if and only if

```math
m \ge 2n - 5, \qquad p(J) \ge n - 4, \qquad \text{and} \qquad c_6(J) = 0.
```

We prove necessity in Lemma 3 and sufficiency via Lemmas 4 and 5.

**Lemma 3 (Necessity).** Under the hypotheses of Proposition 1, if every cycle
of $`J`$ has length at most $`5`$, then $`m \ge 2n - 5`$ and
$`p(J) \ge n - 4`$.

*Proof.* Let $`C`$ be a longest cycle in $`J`$, of length $`h`$
($`3 \le h \le 5 < n`$). Any path with distinct ends on $`C`$ and internal
vertices outside $`C`$ has length at most $`\lfloor h / 2 \rfloor`$; otherwise
combining it with the longer arc of $`C`$ would yield a cycle longer than
$`h`$.

Every component $`D`$ of $`J - V(C)`$ has at least two neighbors on $`C`$ by
2-connectivity. If $`|V(D)| \ge 2`$, then 2-connectivity also yields two
vertex-disjoint edges between $`D`$ and $`C`$, and connecting their endpoints
inside $`D`$ produces a path of length at least $`3 > \lfloor h / 2 \rfloor`$
between distinct vertices of $`C`$, impossible. Hence $`J - V(C)`$ is an
independent set. Each outside vertex has at least two neighbors on $`C`$, and
no two of its neighbors can be adjacent on $`C`$ (otherwise replacing that edge
of $`C`$ with the 2-edge path through the outside vertex would lengthen $`C`$).

This forces $`h \in \{4, 5\}`$ and degree exactly $`2`$ for every outside
vertex. Therefore

```math
m \ge h + 2(n - h) = 2n - h \ge 2n - 5.
```

The two edges incident to each outside vertex form $`n - h`$ pairwise
edge-disjoint series pairs, which already gives $`p(J) \ge n - 4`$ when
$`h = 4`$.

When $`h = 5`$, label $`C`$ in cyclic order as $`0, 1, 2, 3, 4, 0`$ so that
some outside vertex $`x`$ is adjacent to $`0`$ and $`2`$ (Figure 1(a)). We
claim vertex $`1`$ has degree $`2`$. Any other neighbor of $`1`$ would yield a
path $`P`$ from $`1`$ to $`3`$ or $`4`$—either a chord of $`C`$ or a 2-edge
path through an outside vertex other than $`x`$. By symmetry, assume $`P`$ ends
at $`3`$; then $`0\text{–}x\text{–}2\text{–}1 \xrightarrow{P} 3\text{–}4\text{–}0`$
is a simple cycle of length $`5 + |E(P)| \ge 6`$ (Figure 1(b)), a
contradiction. Thus $`\{01, 12\}`$ provides one extra series pair disjoint from
the $`n - 5`$ outside pairs, giving $`p(J) \ge n - 4`$. $`\square`$

**Lemma 4 (Series contraction).** Suppose a finite simple connected bridgeless
graph $`J`$ has $`b`$ disjoint series pairs $`\{e_i, f_i\}`$. Contract every
$`e_i`$ (retaining any resulting loops or parallel edges) to form a multigraph
$`Q`$, giving each $`f_i`$ weight $`2`$ and every other edge weight $`1`$. Then
$`|V(Q)| = |V(J)| - b`$, and the cycles of $`J`$ correspond bijectively to the
cycles of $`Q`$, with length in $`J`$ equal to total weight in $`Q`$. In
particular, the weight-$`1`$ edges form a simple graph.

*Proof.* The set $`F = \{e_1, \dots, e_b\}`$ contains no cycle (any cycle using
$`e_i`$ must also use its absent mate $`f_i`$), so $`F`$ is a forest and
contracting it reduces the vertex count by $`b`$. Deleting the coordinates in
$`F`$ maps $`\mathcal{Z}(E(J))`$ linearly into $`\mathcal{Z}(E(Q))`$. The map
is injective (since $`F`$ contains no nonempty even set) and surjective (both
edge count and rank drop by $`b`$, preserving dimension). By the series
property, its inverse is $`D \mapsto D \cup \{e_i : f_i \in D\}`$. Both maps
preserve inclusion, so they induce a bijection between cycles whose lengths
match the weight rule. A weight-$`1`$ loop or parallel weight-$`1`$ edges would
lift to a cycle of length $`1`$ or $`2`$ in $`J`$, impossible since $`J`$ is
simple. $`\square`$

**Lemma 5 (Four-vertex weighted multigraphs).** Let $`Q`$ be a multigraph on
$`4`$ vertices with edge weights $`1`$ and $`2`$. Suppose the weight-$`1`$
edges form a simple graph with at least $`3`$ edges. If $`Q`$ has a cycle of
total weight at least $`6`$, then it has a cycle of total weight exactly $`6`$.

![Two cases of Lemma 5 on a four-vertex weighted multigraph](figure2.svg)

*Figure 2. Finding a weight-$`6`$ cycle (solid edges) from a heavier 4-cycle:
(a) two sides have weight-$`1`$ edges; (b) both diagonals have weight-$`1`$
edges.*

*Proof.* Suppose $`Q`$ has a cycle of weight greater than $`6`$. Since every
edge has weight at most $`2`$, this cycle must visit all $`4`$ vertices with
$`4`$ edges, at least three of which have weight $`2`$. Call a side of this
4-cycle *available* if its endpoints are joined by a weight-$`1`$ edge
(possibly the edge already used on that side).

- If at least two sides are available, pick two available sides (including any
  side already used at weight $`1`$), take weight-$`1`$ edges on those two
  sides, and keep weight-$`2`$ edges on the other two (Figure 2(a)). The
  resulting 4-cycle has weight $`2 + 2 + 1 + 1 = 6`$.
- Otherwise at most one side is available. Since the simple weight-$`1`$ graph
  occupies at least $`3`$ of the $`6`$ vertex pairs on $`4`$ vertices, **both
  diagonals** must carry weight-$`1`$ edges. Among the at least three
  weight-$`2`$ sides of the cycle, some two are opposite; combining those two
  opposite weight-$`2`$ sides with the two weight-$`1`$ diagonals yields a
  4-cycle of weight $`6`$ (Figure 2(b)). $`\square`$

*Proof of Proposition 1.* Necessity is Lemma 3 together with $`c_6(J) = 0`$.
Conversely, assume $`m \ge 2n - 5`$, $`p(J) \ge n - 4`$, and $`c_6(J) = 0`$.
Select exactly $`n - 4`$ disjoint series pairs and apply Lemma 4 to obtain a
weighted multigraph $`Q`$ on $`4`$ vertices with
$`m - 2(n - 4) \ge 3`$ weight-$`1`$ edges forming a simple graph. Any cycle of
length at least $`6`$ in $`J`$ projects to a cycle of weight at least $`6`$ in
$`Q`$, which by Lemma 5 yields a cycle of weight $`6`$ in $`Q`$, lifting back
to a $`6`$-cycle in $`J`$—contradicting $`c_6(J) = 0`$. $`\square`$

## Block reduction and proof of the theorem

Decompose a finite simple graph $`G`$ into its edge-bearing *blocks*—maximal
subgraphs with at least one edge and no cut vertex (each block is either a
single edge or a 2-connected graph)—ignoring isolated vertices. Because rank is
additive across components and cut vertices, the subset sum defining $`T_G`$
factors over the blocks:

```math
T_G(x, y) = \prod_{B\ \text{block}} T_B(x, y).
```

By [[2, Theorem 1 and Corollary 1]][ref], the Tutte polynomial of every
connected matroid—and in particular of every block $`B`$—is irreducible in
$`\mathbb{Q}[x, y]`$. (In brief: ear decomposition
shows $`[x^1 y^0]T_B > 0`$, while the multiplicative transform
$`P^*(t) = t^{\deg_y P} P(1 + t, 1 + t^{-1})`$ sends $`T_B`$ to $`(1 + t)^m`$;
any nontrivial factorization $`T_B = PR`$ forces both $`P^*`$ and $`R^*`$ to
vanish at $`-1`$, giving $`P(0, 0) = R(0, 0) = 0`$ and contradicting the
nonzero linear term.) Since the highest power of $`x`$ in every loopless block
has coefficient $`1`$, unique factorization in $`\mathbb{Q}[x, y]`$ ensures
that $`T_G = T_H`$ implies identical multisets of block Tutte polynomials.

*Proof of Theorem 1.* Match the edge-bearing blocks of $`G`$ and $`H`$ so that
each matched pair has equal Tutte polynomials. By the rank-size table above,
matched blocks have the same order $`n = r + 1`$ and the same edge count $`m`$.
If $`n \le 5`$, neither block can contain a cycle of length at least $`6`$. If
$`n \ge 6`$, both blocks are 2-connected and bridgeless; Lemmas 1 and 2 show
they have the same values of $`c_6`$ and $`p`$, so Proposition 1 gives the same
answer for both. Since every cycle lies entirely in a single block, $`G`$ has a
cycle of length at least $`6`$ if and only if $`H`$ does. $`\square`$

## References

1. Andrew J. Goodall, Anna de Mier, Steven D. Noble, and Marc Noy,
   "[The Tutte Polynomial Characterizes Simple Outerplanar
   Graphs](https://doi.org/10.1017/S0963548311000113)," *Combinatorics,
   Probability and Computing* **20** (2011), 609–616.
2. Criel Merino, Anna de Mier, and Marc Noy,
   "[Irreducibility of the Tutte Polynomial of a Connected
   Matroid](https://doi.org/10.1006/jctb.2001.2058)," *Journal of Combinatorial
   Theory, Series B* **83** (2001), 298–304.

[ref]: #references

## Lean formalization

**Status:** Complete (verified end-to-end with no `sorry`).

[`lean/Tutte.lean`](../../lean/Tutte.lean) proves Theorem 1
(`tutteDetectsCycleSix`), with all supporting lemmas in
[`lean/Tutte`](../../lean/Tutte). The formal proof works with the cycle matroid
of a graph rather than its blocks, and proves the irreducibility theorem
[[2]][ref] from scratch instead of citing it. The statement:

```lean
/-- Graphic rank on the entire vertex type, including isolated vertices. -/
noncomputable def rank [Finite V] (G : SimpleGraph V) : ℕ :=
  Nat.card V - Nat.card G.ConnectedComponent

/-- The Tutte polynomial of a finite simple graph, with variables `0` and `1`
representing `x` and `y`. -/
noncomputable def tutte [Finite V] (G : SimpleGraph V) : MvPolynomial (Fin 2) ℤ :=
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  let x : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  ∑ A ∈ G.edgeFinset.powerset,
    let r := rank (SimpleGraph.fromEdgeSet (A : Set (Sym2 V)))
    (x - 1) ^ (rank G - r) * (y - 1) ^ (A.card - r)

/-- `G` contains a simple cycle of length at least `6` (chords allowed). -/
def hasLongCycle (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ 6 ≤ p.length

/-- **Theorem 1:** Equal Tutte polynomials imply equal existence of a cycle
of length at least `6`. -/
def TutteDetectsCycleSix : Prop :=
  ∀ (V W : Type) [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W),
    tutte G = tutte H → (hasLongCycle G ↔ hasLongCycle H)

theorem tutteDetectsCycleSix : TutteDetectsCycleSix
```
