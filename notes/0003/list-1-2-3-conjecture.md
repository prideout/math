---
date: 2026-12-19
pdf: true
abstract: >-
  We prove the List 1-2-3 Conjecture. In a finite simple graph without isolated
  edges, one can label each edge from its own list of three distinct real
  numbers so that adjacent vertices have different sums of incident labels. As
  Wong and Zhu conjectured, this remains true with a prescribed real offset
  added to each vertex sum. We satisfy the inequalities on a matching greedily.
  Wu and Yang's weighted permanent theorem and Alon's Combinatorial
  Nullstellensatz give the remaining labels. We also extend the result to
  weighted neighborhood sums on claw-free graphs.
---

# A Proof of the List 1-2-3 Conjecture

- [Introduction](#introduction)
- [Proof sketch](#proof-sketch)
- [A lemma on affine forms](#a-lemma-on-affine-forms)
- [Proof of Theorems 1 and 2](#proof-of-theorems-1-and-2)
- [Claw-free graphs](#claw-free-graphs)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

Let $`G = (V, E)`$ be a finite simple graph with no isolated edge, so every
edge shares a vertex with another edge. Give each edge $`e`$ a list $`L(e)`$ of
three distinct real numbers. For a choice of labels $`x_e \in L(e)`$, write
$`s(v) = \sum_{e \ni v} x_e`$ for the sum of the labels at $`v`$.

**Theorem 1** (List 1-2-3 Conjecture [[1]][ref]). One can choose labels with
$`s(u) \neq s(v)`$ for all $`uv \in E`$.

This can be viewed as a two-step game:

1. An adversary assigns each edge $`e`$ *any* three distinct real numbers as its
   list $`L(e)`$—positive, negative, or zero, possibly different on every edge.
2. After seeing the lists, we pick one label $`x_e \in L(e)`$ for each edge so
   that adjacent vertices get different sums of incident labels (non-adjacent
   vertices may tie).

Theorem 1 says we can always win, no matter how the adversary chooses the lists.
In particular, when every list is $`\{1, 2, 3\}`$, this reduces to choosing edge
labels from $`1, 2, 3`$.

Three small graphs illustrate these conditions (Figure 1):

- On $`K_2`$ (an isolated edge), any label $`x`$ gives both endpoints sum $`x`$,
  so isolated edges must be excluded.
- On the two-edge path $`P_3`$, labeling both edges $`1`$ gives sums
  $`1, 2, 1`$, which is valid since the tied vertices are not adjacent.
- On the triangle $`K_3`$, each vertex sum is the total of all three labels
  minus the opposite edge's label, so all three edges need distinct labels. A
  common list $`\{1, 2\}`$ therefore fails.

![Labelings of K2, P3, and K3](figure1.svg)

*Figure 1. Any label $`x`$ fails on $`K_2`$; $`P_3`$ allows tied non-adjacent
sums; a common list $`\{1, 2\}`$ fails on $`K_3`$.*

Figure 2 shows a larger example in which every edge has a different list.

![Two choices of labels from the same lists](figure2.svg)

*Figure 2. The bold choices in (a) are invalid because both ends of the red
edge have sum $`1`$. Changing the upper left label from $`1`$ to $`2`$ gives
the valid labeling in (b).*

**Theorem 2** ([[2]][ref]). Given a real offset $`b_v`$ at each vertex $`v`$,
one can choose the labels so that $`b_u + s(u) \neq b_v + s(v)`$ for every edge
$`uv \in E`$.

In [[2]][ref], this property is called *$`(1,3)`$-choosability*, since each
vertex has one prescribed value and each edge has three choices. Theorem 1 is
the case of zero offsets. Viewing the edges of $`G`$ as vertices also yields a
generalization to claw-free graphs (Theorem 3).

## Proof sketch

We prove Theorem 2 directly and recover Theorem 1 by setting all offsets to
zero. On any edge $`uv`$, the edge's own label cancels from
$`b_u + s(u) \neq b_v + s(v)`$, leaving a linear inequality in the labels of its
neighboring edges.

Our main tool (the lemma below) solves a system of such inequalities from
three-element lists whenever every $`k`$ inequalities together involve at least
$`k`$ variables. A graph can violate this condition, as Figure 3 shows:

![A three-edge path P4 and a tree with five pendant edges](figure3.svg)

*Figure 3. In both trees, the blue edges form a matching with more edges than
orange neighbors.*

- On the three-edge path $`P_4`$ in (a), canceling $`x_1`$ on the left blue edge
  gives $`x_2 \neq b_1 - b_2`$, and canceling $`x_3`$ on the right gives
  $`x_2 \neq b_4 - b_3`$: two inequalities in one orange variable $`x_2`$.
- On the tree in (b), the five blue pendant edges depend only on the four orange
  spine edges: five inequalities in four variables.

In both cases the blue edges form a *matching* (no two share a vertex), so each
orange edge touches at most two of them. The proof splits any graph the same
way:

1. Find a matching of edges with the largest surplus of inequalities over
   neighboring variables.
2. Label its neighboring edges greedily: each affects at most two matching
   inequalities, leaving at least one valid choice out of three.
3. Apply the lemma to the remaining edges, which by step 1 now satisfy its
   condition.

## A lemma on affine forms

An *affine form* is a linear combination of variables plus a constant. It
involves just the variables with nonzero coefficients.

**Lemma.** Let $`f_1,\ldots,f_r`$ be real affine forms such that any $`k`$ of
them together involve at least $`k`$ distinct variables. Given a list of three
distinct real numbers for each variable, one can choose from the lists so
that all the forms are nonzero.

*Proof.* We want $`P=\prod_i f_i`$ to be nonzero at some choice from the lists.
By the Combinatorial Nullstellensatz [[3, Theorem 1.2]][ref], it suffices to
find a monomial of maximum total degree in $`P`$ with nonzero coefficient and
every exponent smaller than the corresponding list size, here three.

Assume $`r>0`$, since otherwise $`P=1`$. Let $`\ell_i`$ be the linear part of
$`f_i`$. The terms of degree $`r`$ in $`P`$ come from $`\prod_i \ell_i`$, since
using any constant term lowers the degree.

Apply the weighted permanent theorem [[4, Theorem 1.2]][ref] to the $`\ell_i`$
with all powers $`p_i=1`$ and all exponent bounds $`c_j=2`$. For $`k`$ forms
involving $`m`$ variables, its hypothesis becomes $`2m \ge 2k`$. It gives a
monomial in $`\prod_i \ell_i`$ with nonzero coefficient and every exponent at
most two, as required. $`\square`$

## Proof of Theorems 1 and 2

Order the ends of each edge $`e=uv`$ arbitrarily. Theorem 2 asks that

```math
f_e = (b_u + s(u)) - (b_v + s(v)) \neq 0.
```

Call two distinct edges *neighbors* if they share a vertex. In $`f_e`$ the
label $`x_e`$ cancels. Each neighbor of $`e`$ meets exactly one of its ends
since $`G`$ is simple, so its label has coefficient $`1`$ or $`-1`$. No other
variables occur.

**Choose a matching.** For $`F \subseteq E`$, let $`N(F)`$ be the set of all
neighbors of edges in $`F`$. The $`|F|`$ forms indexed by $`F`$ together involve
$`|N(F)|`$ variables. Choose $`F`$ maximizing $`|F|-|N(F)|`$, allowing the empty
set.

Discard every edge of $`F`$ that meets another edge of $`F`$, leaving a
matching $`M`$. Each discarded edge belonged to $`N(F)`$ and meets no edge
of $`M`$, so it disappears from the neighborhood too. Thus the neighborhood
shrinks by at least as much as the edge set, and $`M`$ also maximizes the
difference.

**Label the neighbors of the matching.** Assign labels to the edges in
$`D=N(M)`$ in any order. Each such edge meets at most one edge of $`M`$ at
each end. Whenever we assign the last variable of a form $`f_e`$ with
$`e \in M`$, we avoid the unique value that makes $`f_e=0`$. At most two values
are forbidden at each step, so a choice remains. Every edge of $`M`$ has a
neighbor, and all its neighbors lie in $`D`$. Thus every form indexed by
$`M`$ is now fixed and nonzero.

**Label the remaining edges.** Let $`S \subseteq E \setminus M`$. The affine
forms $`f_e`$ with $`e \in S`$ now involve precisely the variables indexed by
$`N(S) \setminus D`$. We have
$`|N(S) \setminus D| \ge |S|`$, since otherwise adjoining $`S`$ to $`M`$ would
add fewer neighbors than edges, increasing the difference we maximized.
The lemma now supplies the labels outside $`D`$ that make every remaining
form nonzero. This proves Theorem 2, and setting $`b_v=0`$ for every $`v`$
gives Theorem 1. $`\square`$

The [Lean proof](../../lean/List123.lean) uses the independent proof of the
Saxton–Yu permanent theorem in [[5]][ref]. It establishes the exponent bound
for the product of *all* the differences, including those on the matching,
before choosing any labels.

## Claw-free graphs

The *line graph* of $`G`$ has one vertex for each edge of $`G`$, with two
vertices adjacent when the edges share an end. A matching in $`G`$ becomes
an *independent set* in the line graph, meaning a set of pairwise
nonadjacent vertices (Figure 4).

![A graph and its claw-free line graph](figure4.svg)

*Figure 4. A graph with a blue matching and orange neighbors (a), and its
claw-free line graph (b), where the matching becomes an independent set $`I`$
whose orange neighbors each meet at most two vertices of $`I`$.*

Theorem 2 asks that each weighted neighborhood sum in the line graph avoid
one forbidden value. At $`e=uv`$, the neighbors meeting $`u`$ have weight
$`1`$, those meeting $`v`$ have weight $`-1`$, and the forbidden value is
$`b_v-b_u`$.

Since $`G`$ has no isolated edges, its line graph has no isolated vertices.
It is also *claw-free*, meaning that no vertex has three pairwise nonadjacent
neighbors. Indeed, two of any three neighbors of an edge must meet the same
end.

**Theorem 3.** Let $`H`$ be a finite simple claw-free graph without isolated
vertices. Give each vertex $`v`$ a list $`L(v)`$ of three distinct real numbers
and a forbidden real value $`c_v`$. For each ordered pair of adjacent vertices
$`v \sim u`$, fix a nonzero real weight $`w_{vu}`$. Then one can choose
$`x_v \in L(v)`$ for every vertex so that

```math
\sum_{u \sim v} w_{vu}\,x_u \neq c_v \qquad \text{for every vertex } v.
```

As with Theorem 1, this can be viewed as a two-step game on $`H`$:

1. An adversary assigns each vertex $`v`$ *any* three distinct real numbers as
   its list $`L(v)`$ and a forbidden value $`c_v`$, and assigns each ordered
   pair of adjacent vertices $`v \sim u`$ a nonzero real weight $`w_{vu}`$
   (which need not equal $`w_{uv}`$).
2. After seeing the lists, forbidden values, and weights, we pick one label
   $`x_v \in L(v)`$ for each vertex so that every vertex's weighted
   neighborhood sum $`\sum_{u \sim v} w_{vu}\,x_u`$ avoids $`c_v`$.

Theorem 3 says we can always win, no matter how the adversary chooses the
lists, forbidden values, and weights. Three small graphs with all weights equal
to $`1`$ show why each hypothesis is needed (Figure 5):

- On an isolated vertex $`K_1`$, the empty neighborhood sum is always $`0`$, so
  forbidding $`0`$ defeats any label $`x`$.
- On $`P_3`$, if the center has only a two-element list $`\{1, 2\}`$ and the
  leaves forbid $`1`$ and $`2`$, then either choice fails at one leaf.
- On the *claw* $`K_{1,3}`$ (a star with three leaves), each leaf's sum is the
  label at the center. Give the center the list $`\{1, 2, 3\}`$ and forbid
  $`1`$, $`2`$, and $`3`$ at the three leaves, respectively; every choice fails
  at one leaf.

![Failure cases on K1, P3, and the claw K1,3](figure5.svg)

*Figure 5. Unit weights: forbidding $`0`$ fails on $`K_1`$; a two-element
center list fails on $`P_3`$; even a three-element list fails on the claw
$`K_{1,3}`$.*

Figure 6 shows an example of the game on a claw-free graph with varying lists,
forbidden values, and nonzero weights (taken symmetric here, $`w_{vu}=w_{uv}`$,
for simplicity).

![Two choices of vertex labels on a claw-free graph](figure6.svg)

*Figure 6. The bold choices in (a) are invalid because the weighted
neighborhood sum at the right vertex equals its forbidden value $`4`$. Changing
the top label from $`1`$ to $`2`$ gives the valid labeling in (b).*

*Proof.* Maximize $`|F|-|N(F)|`$ over vertex sets $`F`$, where $`N(F)`$
is the set of all neighbors of vertices in $`F`$. As in Figure 4, discarding
the vertices of $`F`$ with a neighbor in $`F`$ leaves an independent set $`I`$
that still attains the maximum. Since $`H`$ is claw-free, each vertex has at
most two neighbors in $`I`$. We can therefore label $`N(I)`$ greedily to
satisfy the inequalities at $`I`$. For any vertex set $`S`$ disjoint from
$`I`$, maximality gives $`|N(S) \setminus N(I)| \ge |S|`$, so the affine
forms lemma handles the rest. $`\square`$

## References

1. Tomasz Bartnicki, Jarosław Grytczuk, and Stanisław Niwczyk,
   "[Weight choosability of graphs](https://doi.org/10.1002/jgt.20354),"
   *Journal of Graph Theory* **60**(3) (2009), 242–256.
2. Tsai-Lien Wong and Xuding Zhu,
   "[Total weight choosability of graphs](https://doi.org/10.1002/jgt.20500),"
   *Journal of Graph Theory* **66**(3) (2011), 198–212.
3. Noga Alon, "[Combinatorial Nullstellensatz][alon],"
   *Combinatorics, Probability and Computing* **8**(1–2) (1999), 7–29.
4. Hehui Wu and Ningyuan Yang, "Proof of the weighted permanent conjecture,"
   preprint (2026), [arXiv:2612.29378](https://arxiv.org/pdf/2612.29378#page=1).
5. Cinna Davis, "[A logarithmic period for the Saxton–Yu permanent
   conjecture][davis]," online manuscript, written argument by OpenAI Codex
   (2026).

[ref]: #references
[alon]: https://web.math.princeton.edu/~nalon/PDFS/null2.pdf#page=2
[davis]: https://itsdavis.com/solved-conjectures/results/saxton-yu/proof/

## Lean formalization

**Status:** Complete (verified end-to-end with no `sorry`).

[`lean/List123.lean`](../../lean/List123.lean) proves Theorem 1 (`list123`),
Theorem 2 (`list123_with_offsets`), and Theorem 3 (`list123_clawFree`) using
the formalized permanent theorem in [`lean/Saxton`](../../lean/Saxton).

```lean
theorem list123_with_offsets {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hG : ∀ c : G.ConnectedComponent,
      IsEmpty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (L : Sym2 V → Finset ℝ) (hL : ∀ e ∈ G.edgeSet, #(L e) = 3) (b : V → ℝ) :
    ∃ x : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, x e ∈ L e) ∧ ∀ u v, G.Adj u v →
      b u + ∑ e ∈ G.incidenceFinset u, x e ≠
        b v + ∑ e ∈ G.incidenceFinset v, x e

/-- Theorem 3. The first hypothesis says that `H` has no induced claw. -/
theorem list123_clawFree {V : Type} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (claw : ¬ completeBipartiteGraph (Fin 1) (Fin 3) ⊴ H)
    (isolated : ∀ v, ¬ H.IsIsolated v)
    (L : V → Finset ℝ) (hL : ∀ v, #(L v) = 3) (c : V → ℝ)
    (w : V → V → ℝ) (hw : ∀ v u, H.Adj v u → w v u ≠ 0) :
    ∃ x : V → ℝ, (∀ v, x v ∈ L v) ∧
      ∀ v, ∑ u ∈ H.neighborFinset v, w v u * x u ≠ c v
```
