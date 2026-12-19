# A Proof of the List 1-2-3 Conjecture

- [Introduction](#introduction)
- [Proof sketch](#proof-sketch)
- [From labels to a polynomial](#from-labels-to-a-polynomial)
- [Products of linear forms](#products-of-linear-forms)
- [Choosing the matching](#choosing-the-matching)
- [Combining the two parts](#combining-the-two-parts)
- [When the matching is needed](#when-the-matching-is-needed)
- [A generalization](#a-generalization)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

Let $`G = (V, E)`$ be a finite simple graph. If every edge $`e`$ has a real
number $`x_e`$ as its *label*, let

```math
s(v) = \sum_{e \ni v} x_e
```

be the sum of the labels of the edges incident to a vertex $`v`$. This note
proves two conjectures, which say that the labels can be chosen from given lists
so that adjacent vertices have different sums.

**Theorem 1** (List 1-2-3 Conjecture). Suppose that no connected component of
$`G`$ is isomorphic to $`K_2`$, and let each edge $`e`$ be assigned a list
$`L(e)`$ of three distinct real numbers. Then one can choose a label
$`x_e \in L(e)`$ for every edge $`e`$ such that $`s(u) \neq s(v)`$ for every
edge $`uv \in E`$.

This was conjectured by Bartnicki, Grytczuk, and Niwczyk [3]. Each edge may have
its own list, with no numbers in common with the others. Figure 1 shows an
example.

![Two choices of labels from the same lists](figure1.svg)

*Figure 1: Each edge has a list, with the chosen label in bold, and each vertex
shows its sum. (a) Two adjacent sums are equal; (b) a valid choice.*

Wong and Zhu [4] conjectured a stronger statement, in which every vertex $`v`$
also has a fixed real number $`b_v`$, its *offset*, that is added to its sum. In
their terminology, it says that every graph without a component $`K_2`$ is
*(1,3)-choosable*.

**Theorem 2** (Wong–Zhu Conjecture). Let $`G`$ and the lists $`L(e)`$ be as in
Theorem 1, and let each vertex $`v`$ be assigned a real number $`b_v`$. Then one
can choose a label $`x_e \in L(e)`$ for every edge $`e`$ such that
$`b_u + s(u) \neq b_v + s(v)`$ for every edge $`uv \in E`$.

Theorem 1 is the case of Theorem 2 in which every offset is $`0`$. We therefore
prove both by proving Theorem 2. The offsets do not make this any harder: the
proof is about the terms of highest degree of a polynomial, and the offsets only
change the other terms. At the end of the note, the same method gives a more
general statement about claw-free graphs (Theorem 3).

The hypotheses cannot be weakened much:

- **The graph $`K_2`$.** Its two vertices have the same sum for every label, so
  Theorem 1 does not hold for it.
- **Lists of two numbers.** In a triangle $`uvw`$ we have
  $`s(u) - s(v) = x_{uw} - x_{vw}`$, so the sums are different if and only if
  the three labels are. This is impossible if every list is $`\{1, 2\}`$.

The special case of Theorem 1 in which every list is $`\{1, 2, 3\}`$ is a
theorem of Keusch [6]. Cao [7] proved Theorem 2 with 17 numbers per edge instead
of three, and Zhu [8] with five. Lists of three were known to be enough for some
classes of graphs: Theorem 2 for large Eulerian graphs of high minimum degree
[9], and Theorem 1 for regular graphs whose edges all have the same list [10].
See [11] for a survey, and [12] for a variant in which the edges and the
vertices have lists of two numbers.

The proof below is short because it relies on a recent theorem about permanents.
That theorem has two independent proofs from December 2026: a preprint of Wu and
Yang [1], and a proof by Davis [2] that has been formalized in Lean. The proof
of Theorems 1 and 2 below has been formalized too, on top of the formalization
by Davis.

## Proof sketch

We prove Theorem 2, which contains Theorem 1, in four steps.

1. **Polynomial.** Treat the labels as variables, and let $`P`$ be the product
   of $`s(u) - s(v)`$ over all edges $`uv`$. By the Combinatorial
   Nullstellensatz, it is enough that $`P`$ contains a monomial in which every
   exponent is at most 2, whatever the lists and the offsets are (Lemma 1).
2. **Linear forms.** A product of linear forms contains such a monomial if any
   $`k`$ of the forms together involve at least $`k`$ variables (Lemma 2). This
   step uses the theorem about permanents.
3. **Matching.** The factors of $`P`$ may violate this condition. A set of edges
   that violates it the most can be chosen as a matching $`M`$. The factors of
   the edges in $`M`$ involve only a small set $`D`$ of variables, and each
   variable occurs in at most two of these factors. The other factors satisfy
   the condition, even after the variables in $`D`$ are deleted (Lemma 3).
4. **Combination.** Any monomial from the factors in $`M`$, times a monomial
   that Lemma 2 finds in the other factors, is the required monomial of $`P`$.

Figure 2 shows how the lemmas are used. The permanent theorem and the
Combinatorial Nullstellensatz are known results that we do not prove here.

```mermaid
flowchart TD
    N[Combinatorial Nullstellensatz] --> L1[Lemma 1: a monomial is enough]
    P[Permanent theorem] --> L2[Lemma 2: products of linear forms]
    L3[Lemma 3: the matching M] --> A[Monomial from the edges in M]
    L3 --> B[Monomial from the other edges]
    L2 --> B
    A --> C[Monomial of P]
    B --> C
    C --> T2[Theorem 2]
    L1 --> T2
    T2 --> T1[Theorem 1]
```

*Figure 2: The structure of the proof.*

## From labels to a polynomial

A polynomial *contains* a monomial if the coefficient of the monomial is not
zero. A monomial is *cube-free* if each of its exponents is at most 2.

From now on, the $`x_e`$ are variables. Orient every edge arbitrarily. The
*difference* of an edge $`e`$ that is oriented from $`u`$ to $`v`$ is the linear
form

```math
\Delta_e = s(u) - s(v) = \sum_{f \ni u} x_f - \sum_{f \ni v} x_f,
\qquad \text{and we put } P = \prod_{e \in E} \Delta_e.
```

The variable $`x_e`$ cancels in $`\Delta_e`$. Every other edge $`f`$ that shares
a vertex with $`e`$ contains exactly one of $`u`$ and $`v`$, because $`G`$ is
simple, so $`x_f`$ has coefficient $`1`$ or $`-1`$. No other variables occur.

**Lemma 1.** If $`P`$ contains a cube-free monomial, then Theorem 2 holds for
$`G`$, with any lists and offsets.

*Proof.* Let $`P_b`$ be the product of $`\Delta_e + b_u - b_v`$ over all edges
$`e`$, oriented from $`u`$ to $`v`$. A choice of labels is valid if and only if
$`P_b`$ does not vanish there. The degree of $`P_b`$ is $`|E|`$, and its terms
of this degree are exactly those of $`P`$. Hence $`P_b`$ contains a monomial
$`\prod_e x_e^{\alpha_e}`$ of maximum degree with $`\alpha_e \le 2 < |L(e)|`$
for every $`e`$. By the Combinatorial Nullstellensatz [5], there are
$`x_e \in L(e)`$ at which $`P_b`$ is not zero. $`\square`$

For example, the triangle has
$`P = (x_1 - x_2)(x_2 - x_3)(x_3 - x_1)`$, up to sign. The coefficient of
$`x_1 x_2 x_3`$ is $`1 - 1 = 0`$, but $`P`$ contains the cube-free monomial
$`x_1^2 x_2`$.

## Products of linear forms

The *permanent* of an $`r \times r`$ matrix $`(c_{ij})`$ is
$`\sum_\sigma \prod_i c_{i \sigma(i)}`$, where $`\sigma`$ runs over all
permutations of $`1, \ldots, r`$. It is the coefficient of $`x_1 \cdots x_r`$ in
$`\prod_i (c_{i1} x_1 + \cdots + c_{ir} x_r)`$.

**Permanent theorem** (Wu–Yang [1], Davis [2])**.** Let $`C`$ be a real matrix
with $`r`$ rows. If any $`k`$ rows of $`C`$ together have nonzero entries in at
least $`2k`$ columns, for every $`k`$, then $`C`$ has an $`r \times r`$
submatrix with nonzero permanent.

A linear form *involves* the variables that have nonzero coefficients in it.

**Lemma 2.** Let $`\ell_1, \ldots, \ell_r`$ be real linear forms such that any
$`k`$ of them together involve at least $`k`$ variables, for every $`k`$. Then
$`\ell_1 \cdots \ell_r`$ contains a cube-free monomial.

If no coefficient is negative, then this follows from Hall's theorem, which
finds distinct variables $`x_{j_1}, \ldots, x_{j_r}`$ such that $`\ell_i`$
involves $`x_{j_i}`$. The difficulty is that terms with different signs may
cancel, as they do in the triangle.

*Proof.* Let $`C`$ be the coefficient matrix, with one row for each form.
Substitute $`x_j = y_j + z_j`$ for every $`j`$, where $`y_j`$ and $`z_j`$ are
new variables. The new coefficient matrix consists of two copies of $`C`$ side
by side, so any $`k`$ rows have nonzero entries in at least $`2k`$ columns. By
the permanent theorem, $`\ell_1 \cdots \ell_r`$ now contains a product $`\mu`$
of $`r`$ distinct new variables. A monomial $`\prod_j x_j^{\alpha_j}`$ turns
into $`\prod_j (y_j + z_j)^{\alpha_j}`$, which can only contain $`\mu`$ if
$`\alpha_j`$ is the number of variables among $`y_j, z_j`$ in $`\mu`$. So
$`\mu`$ comes from a single monomial of $`\ell_1 \cdots \ell_r`$, and its
exponents are at most 2. $`\square`$

## Choosing the matching

For a set $`F \subseteq E`$, let $`N(F)`$ be the set of all edges $`f \in E`$
that share a vertex with some edge $`e \in F`$, $`e \neq f`$. The differences
$`\Delta_e`$ with $`e \in F`$ together involve exactly the variables $`x_f`$
with $`f \in N(F)`$.

If $`|N(F)| \ge |F|`$ for every $`F`$, then Lemma 2 applies to $`P`$. But this
may fail. For the path in Figure 3(a), we have $`P = -x_2^2 (x_1 - x_3)`$, and
the differences of the two outer edges only involve $`x_2`$. Still, $`P`$
contains a cube-free monomial, because $`x_2`$ occurs in only two factors. The
next lemma shows that this is typical.

![A matching and its neighboring edges in two trees](figure3.svg)

*Figure 3: A matching $`M`$ (blue) with $`|N(M)| < |M|`$, and the set $`N(M)`$
(orange).*

**Lemma 3.** There is a matching $`M \subseteq E`$, possibly empty, with the
following properties, where $`D = N(M)`$:

- **(a)** Every variable occurs in at most two of the differences $`\Delta_e`$
  with $`e \in M`$.
- **(b)** $`|N(S) \setminus D| \ge |S|`$ for every
  $`S \subseteq E \setminus M`$.

*Proof.* Choose $`F \subseteq E`$ such that $`|F| - |N(F)|`$ is as large as
possible. Let $`M`$ consist of the edges in $`F`$ that share no vertex with
another edge in $`F`$. Then $`M`$ is a matching. Both $`F \setminus M`$ and
$`N(M)`$ are subsets of $`N(F)`$, and they are disjoint, because no edge in
$`F \setminus M`$ shares a vertex with an edge in $`M`$. Hence
$`|N(F)| \ge |F| - |M| + |N(M)|`$, or

```math
|M| - |N(M)| \ge |F| - |N(F)|,
```

so $`M`$ also attains the maximum.

(a) If $`x_f`$ occurs in $`\Delta_e`$, then $`e`$ contains an end of $`f`$. Each
of the two ends of $`f`$ is in at most one edge of $`M`$.

(b) The set $`N(M \cup S)`$ is the disjoint union of $`D`$ and
$`N(S) \setminus D`$. As $`M`$ attains the maximum,

```math
|M| + |S| - |D| - |N(S) \setminus D| \le |M| - |D|. \qquad \square
```

## Combining the two parts

Let $`M`$ and $`D`$ be as in Lemma 3. Let $`A`$ be the product of the
differences $`\Delta_e`$ with $`e \in M`$. Let $`B`$ be the product of the other
differences after setting $`x_f = 0`$ for every $`f \in D`$. An empty product is
$`1`$. Figure 4 shows which coefficients occur in $`A`$ and in $`B`$.

![Blocks of the coefficient matrix of the differences](figure4.svg)

*Figure 4: The coefficients of the differences, with a row for each edge $`e`$
and a column for each variable $`x_f`$.*

- **Every monomial in $`A`$ is cube-free**, by Lemma 3(a). There is at least
  one, because no $`\Delta_e`$ is zero: $`e`$ shares a vertex with another edge,
  as its component is not $`K_2`$. All variables in $`A`$ belong to $`D`$.
- **$`B`$ contains a cube-free monomial.** The factors of $`B`$ that belong to a
  set $`S \subseteq E \setminus M`$ together involve the variables in
  $`N(S) \setminus D`$. By Lemma 3(b), there are at least $`|S|`$ of them, so
  Lemma 2 applies. No variable in $`B`$ belongs to $`D`$.

*Proof of Theorems 1 and 2.* Consider the terms of $`P`$ whose total degree in
the variables from $`D`$ is $`|M|`$. The $`|M|`$ differences in $`A`$ only
involve these variables, so they already contribute degree $`|M|`$, and the
other differences must contribute none. Hence the sum of these terms is $`AB`$.
Since $`A`$ and $`B`$ have no variable in common, the product of a monomial in
$`A`$ and a monomial in $`B`$ has a nonzero coefficient in $`AB`$, and therefore
in $`P`$. So $`P`$ contains a cube-free monomial, and Lemma 1 proves Theorem 2.
Theorem 1 is the case in which $`b_v = 0`$ for every vertex $`v`$. $`\square`$

## When the matching is needed

In a connected graph with at least two edges, $`|N(F)| \ge |F|`$ for every
$`F \subseteq E`$, unless the graph is a tree with a perfect matching. For all
other connected graphs, Lemma 2 applies to $`P`$ directly.

To see this, suppose that $`|N(F)| < |F|`$ for some $`F`$. By the proof of Lemma
3, there is a nonempty matching $`M`$ with $`|N(M)| < |M| = k`$. Contract each
edge in $`M`$ to a vertex, and merge all vertices that are not covered by
$`M`$, if there are any, into one further vertex. The resulting multigraph is
connected, and its edges, apart from loops, are exactly those in $`N(M)`$. If
the further vertex exists, then there are $`k + 1`$ vertices, and so at least
$`k`$ edges, a contradiction. Hence $`M`$ is a perfect matching. Then $`G`$ has
$`2k`$ vertices and $`|N(M)| + k < 2k`$ edges, so it is a tree.

## A generalization

The proof above uses which variables occur in which differences, but not that
their coefficients are $`1`$ and $`-1`$. The *line graph* of $`G`$ describes
which variables occur. Its vertices are the edges of $`G`$, and two of them are
adjacent if they share a vertex of $`G`$. So $`\Delta_e`$ is a signed sum over
the neighbors of $`e`$ in the line graph.

A graph is *claw-free* if no vertex has three pairwise nonadjacent neighbors.
Line graphs are claw-free, because two of any three neighbors of $`f`$ contain
the same end of $`f`$. This is the only special property of line graphs that the
proof needs, for Lemma 3(a).

**Theorem 3.** Let $`H`$ be a finite simple claw-free graph without isolated
vertices. Let each vertex $`v`$ be assigned a list $`L(v)`$ of three distinct
real numbers, a real number $`c_v`$, and a nonzero real weight $`w_{vu}`$ for
every neighbor $`u`$ of $`v`$, written $`u \sim v`$. Then one can choose a
number $`x_v \in L(v)`$ for every vertex $`v`$ such that

```math
\sum_{u \sim v} w_{vu}\, x_u \neq c_v \quad \text{for every vertex } v.
```

Less formally: with three choices per vertex, every neighborhood sum can avoid a
given value.

Theorem 2 is the case in which $`H`$ is the line graph of $`G`$, the weights are
the coefficients of the differences, and $`c_e = b_v - b_u`$ for an edge $`e`$
that is oriented from $`u`$ to $`v`$. The line graph has no isolated vertices,
because no component of $`G`$ is $`K_2`$.

The proof uses a lemma that also covers larger stars than the claw. A graph is
*$`K_{1,k+1}`$-free* if no vertex has $`k + 1`$ pairwise nonadjacent neighbors,
so claw-free graphs are the case $`k = 2`$.

**Lemma 4.** Let $`k \ge 2`$, and let $`H`$ be a finite simple
$`K_{1,k+1}`$-free graph without isolated vertices. For every vertex $`v`$, let
$`\ell_v`$ be a real linear form that involves $`x_u`$ for every neighbor $`u`$
of $`v`$, possibly also $`x_v`$, and no other variables. Then
$`\prod_v \ell_v`$ contains a monomial in which every exponent is at most $`k`$.

*Proof.* For a set $`F`$ of vertices, let $`N(F)`$ be the set of all $`u`$ for
which $`x_u`$ occurs in some $`\ell_v`$ with $`v \in F`$. Note that $`x_u`$
occurs in $`\ell_v`$ if and only if $`x_v`$ occurs in $`\ell_u`$. Choose $`F`$
such that $`|F| - |N(F)|`$ is as large as possible, and let
$`M = F \setminus N(F)`$ and $`D = N(M)`$. If $`v \in M`$ and $`u \in F`$, then
$`x_u`$ does not occur in $`\ell_v`$, since otherwise $`v \in N(F)`$. This has
two consequences:

- The vertices in $`M`$ are pairwise nonadjacent, and $`x_v`$ does not occur in
  $`\ell_v`$ for $`v \in M`$. So if $`x_u`$ occurs in $`\ell_v`$ with
  $`v \in M`$, then $`v`$ is a neighbor of $`u`$. As $`H`$ is
  $`K_{1,k+1}`$-free, there are at most $`k`$ such $`v`$ for each $`u`$.
- The sets $`F \setminus M`$ and $`D`$ are disjoint subsets of $`N(F)`$. As in
  Lemma 3, it follows that $`M`$ also attains the maximum, and that
  $`|N(S) \setminus D| \ge |S|`$ for every set $`S`$ of vertices outside $`M`$.

Let $`A`$ be the product of the $`\ell_v`$ with $`v \in M`$, and let $`B`$ be
the product of the others after setting $`x_u = 0`$ for every $`u \in D`$. No
$`\ell_v`$ is zero, as $`H`$ has no isolated vertices. So $`A`$ contains a
monomial, and its exponents are at most $`k`$. By Lemma 2, $`B`$ contains a
cube-free monomial. As in the proof of Theorem 2, the product of the two
monomials has a nonzero coefficient in $`\prod_v \ell_v`$. $`\square`$

*Proof of Theorem 3.* Let $`\ell_v`$ be the weighted sum at $`v`$. By Lemma 4
with $`k = 2`$, the product of all $`\ell_v`$ contains a cube-free monomial. The
numbers $`c_v`$ do not change the terms of highest degree in
$`\prod_v (\ell_v - c_v)`$. So the Combinatorial Nullstellensatz gives
$`x_v \in L(v)`$ at which no factor is zero, as in Lemma 1. $`\square`$

**Larger stars.** By the same proof, Theorem 3 holds for $`K_{1,k+1}`$-free
graphs if each list has $`k + 1`$ numbers. Lists of $`k`$ numbers are not
enough. To see this, let $`H`$ be the star with $`k`$ leaves and all weights
$`1`$. The sum at each leaf is the number chosen at the center. If the $`k`$
numbers in the list of the center are the values $`c_v`$ of the $`k`$ leaves,
then every choice fails at some leaf. For $`k = 3`$, this star is the claw, so
Theorem 3 does not hold for all graphs.

**Including the vertex itself.** Since $`\ell_v`$ may involve $`x_v`$ in Lemma
4, Theorem 3 also holds if some of the sums include a multiple of $`x_v`$
itself. For line graphs, this means that an edge may contribute different
multiples of its label to the sums at its two ends.

**Corollary.** Let $`G`$, $`L(e)`$, and $`b_v`$ be as in Theorem 2, and let
$`a_{v,e}`$ be a nonzero real number for every edge $`e`$ and each end $`v`$ of
$`e`$. Then one can choose a label $`x_e \in L(e)`$ for every edge $`e`$ such
that

```math
b_u + \sum_{e \ni u} a_{u,e}\, x_e \neq b_v + \sum_{e \ni v} a_{v,e}\, x_e
\quad \text{for every edge } uv \in E.
```

*Proof.* Consider the difference of the two sums for an edge $`e = uv`$. If
$`f \neq e`$ shares a vertex with $`e`$, then $`f`$ contains exactly one of
$`u`$ and $`v`$, so $`x_f`$ has the coefficient $`a_{u,f}`$ or $`-a_{v,f}`$,
which is not zero. The only other variable that may occur is $`x_e`$. So this is
a weighted sum over the neighbors of $`e`$ in the line graph of $`G`$, which may
include a multiple of $`x_e`$ itself. $`\square`$

## References

1. Hehui Wu and Ningyuan Yang, "Proof of the weighted permanent conjecture,"
   preprint (2026), [arXiv:2612.29378](https://arxiv.org/abs/2612.29378).
   The permanent theorem is Theorem 1.1.
2. Cinna Davis, "A logarithmic period for the Saxton–Yu permanent conjecture,"
   online manuscript, written argument by OpenAI Codex (2026),
   [proof](https://github.com/1337isnot1337/solved-conjectures/blob/4ac5c62fe0e10d05029ec5fd2d95460cbaf655ba/results/saxton-yu/PROOF.md)
   and
   [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/blob/4ac5c62fe0e10d05029ec5fd2d95460cbaf655ba/lean/Conjectures/SaxtonMain.lean).
3. Tomasz Bartnicki, Jarosław Grytczuk, and Stanisław Niwczyk, "Weight
   choosability of graphs," *Journal of Graph Theory* **60**(3) (2009), 242–256.
4. Tsai-Lien Wong and Xuding Zhu, "Total weight choosability of graphs,"
   *Journal of Graph Theory* **66**(3) (2011), 198–212.
5. Noga Alon, "Combinatorial Nullstellensatz," *Combinatorics, Probability and
   Computing* **8**(1–2) (1999), 7–29.
6. Ralph Keusch, "A solution to the 1-2-3 conjecture," *Journal of Combinatorial
   Theory, Series B* **166** (2024), 183–202.
7. Lu Cao, "Total weight choosability of graphs: Towards the 1-2-3-conjecture,"
   *Journal of Combinatorial Theory, Series B* **149** (2021), 109–146.
8. Xuding Zhu, "Every nice graph is (1,5)-choosable," *Journal of Combinatorial
   Theory, Series B* **157** (2022), 524–551.
9. Huajing Lu and Xuding Zhu, "Dense Eulerian graphs are (1,3)-choosable," *The
   Electronic Journal of Combinatorics* **29**(2) (2022), Paper #P2.54.
10. Kecai Deng, "Regular graphs are universally 3-edge-weightable," preprint
    (2026), [arXiv:2602.06659](https://arxiv.org/abs/2602.06659).
11. Ben Seamone, "The 1-2-3 Conjecture and related problems: a survey," preprint
    (2012), [arXiv:1211.5122](https://arxiv.org/abs/1211.5122).
12. Kecai Deng and Hongyuan Qiu, "Every graph is uniform-span (2,2)-choosable:
    Beyond the 1-2 conjecture," preprint (2025),
    [arXiv:2506.14253](https://arxiv.org/abs/2506.14253).

## Lean formalization

Theorems 1 and 2 and their proofs are formalized in
[`lean/List123.lean`](../../lean/List123.lean), as `list123` and
`list123_with_offsets`. The sections on when the matching is needed and on the
generalization are not formalized. The permanent theorem is not assumed: its
proof by Davis [2] is included in [`lean/Saxton`](../../lean/Saxton). This is
the statement of Theorem 2:

```lean
/-- The **List 1-2-3 Conjecture** with offsets: if no component of a finite
graph `G` is `K₂`, and every edge has a list of three real numbers, then one can
choose a label from each list such that the sums `b v + ∑ x e` over the edges at
`v` are different at any two adjacent vertices. -/
theorem list123_with_offsets {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hG : ∀ c : G.ConnectedComponent,
      IsEmpty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (L : Sym2 V → Finset ℝ) (hL : ∀ e ∈ G.edgeSet, #(L e) = 3) (b : V → ℝ) :
    ∃ x : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, x e ∈ L e) ∧ ∀ u v, G.Adj u v →
      b u + ∑ e ∈ G.incidenceFinset u, x e ≠
        b v + ∑ e ∈ G.incidenceFinset v, x e
```
