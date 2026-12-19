# The List 1-2-3 Conjecture

- [Introduction](#introduction)
- [Proof sketch](#proof-sketch)
- [From labels to a polynomial](#from-labels-to-a-polynomial)
- [Products of linear forms](#products-of-linear-forms)
- [Choosing the matching](#choosing-the-matching)
- [Combining the two parts](#combining-the-two-parts)
- [Remarks](#remarks)
- [References](#references)

## Introduction

**Theorem.** Let $`G = (V, E)`$ be a finite simple graph with no connected
component isomorphic to $`K_2`$. Let each edge $`e`$ be assigned a list
$`L(e)`$ of three distinct real numbers, and each vertex $`v`$ a real number
$`b_v`$. Then one can choose a label $`x_e \in L(e)`$ for every edge $`e`$ such
that

```math
b_u + s(u) \neq b_v + s(v) \quad \text{for every edge } uv \in E,
\qquad \text{where } s(v) = \sum_{e \ni v} x_e.
```

The **List 1-2-3 Conjecture** of Bartnicki, Grytczuk, and Niwczyk [3] is the
case in which every *offset* $`b_v`$ is $`0`$: adjacent vertices can be given
different sums of labels, even when every edge has its own three permitted
labels. The version with offsets was conjectured by Wong and Zhu [4].

![Two choices of labels from the same lists](figure1.svg)

*Figure 1: Each edge has a list, with the chosen label in bold, and each vertex
shows its sum. (a) Two adjacent sums are equal; (b) a valid choice.*

The hypotheses cannot be weakened much:

- **The graph $`K_2`$.** Its two vertices have the same sum for every label, so
  it has to be excluded if there are no offsets.
- **Lists of two numbers.** In a triangle $`uvw`$ we have
  $`s(u) - s(v) = x_{uw} - x_{vw}`$, so a choice is valid without offsets if and
  only if the three labels are distinct. This is impossible if every list is
  $`\{1, 2\}`$.

The special case in which every list is $`\{1, 2, 3\}`$ and there are no offsets
is a theorem of Keusch [6]. For arbitrary lists, Cao [7] proved the statement
with 17 numbers per edge instead of three, and Zhu [8] with five. Lists of three
were known to be enough for some classes of graphs, such as large Eulerian
graphs of high minimum degree [9], and regular graphs whose edges all have the
same list [10]. See [11] for a survey, and [12] for a variant in which the edges
and the vertices have lists of two numbers.

The proof below is short because it relies on a recent theorem about permanents.
That theorem has two independent proofs from December 2026: a preprint of Wu and
Yang [1], and a proof by Davis [2] that has been formalized in Lean.

## Proof sketch

1. **Polynomial.** Treat the labels as variables, and let $`P`$ be the product
   of $`s(u) - s(v)`$ over all edges $`uv`$. By the Combinatorial
   Nullstellensatz, it is enough that $`P`$ contains a monomial in which every
   exponent is at most 2 (Lemma 1).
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

```mermaid
flowchart TD
    N[Combinatorial Nullstellensatz] --> L1[Lemma 1: a monomial is enough]
    P[Permanent theorem] --> L2[Lemma 2: products of linear forms]
    L3[Lemma 3: the matching M] --> A[Monomial from the edges in M]
    L3 --> B[Monomial from the other edges]
    L2 --> B
    A --> C[Monomial of P]
    B --> C
    C --> T[Theorem]
    L1 --> T
```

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

**Lemma 1.** If $`P`$ contains a cube-free monomial, then the Theorem holds for
$`G`$.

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
may fail. For the path in Figure 2(a), we have $`P = -x_2^2 (x_1 - x_3)`$, and
the differences of the two outer edges only involve $`x_2`$. Still, $`P`$
contains a cube-free monomial, because $`x_2`$ occurs in only two factors. The
next lemma shows that this is typical.

![A matching and its neighboring edges in two trees](figure2.svg)

*Figure 2: A matching $`M`$ (blue) with $`|N(M)| < |M|`$, and the set $`N(M)`$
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
$`1`$.

![Blocks of the coefficient matrix of the differences](figure3.svg)

*Figure 3: The coefficients of the differences, with a row for each edge $`e`$
and a column for each variable $`x_f`$.*

- **Every monomial in $`A`$ is cube-free**, by Lemma 3(a). There is at least
  one, because no $`\Delta_e`$ is zero: $`e`$ shares a vertex with another edge,
  as its component is not $`K_2`$. All variables in $`A`$ belong to $`D`$.
- **$`B`$ contains a cube-free monomial.** The factors of $`B`$ that belong to a
  set $`S \subseteq E \setminus M`$ together involve the variables in
  $`N(S) \setminus D`$. By Lemma 3(b), there are at least $`|S|`$ of them, so
  Lemma 2 applies. No variable in $`B`$ belongs to $`D`$.

*Proof of the Theorem.* Consider the terms of $`P`$ whose total degree in the
variables from $`D`$ is $`|M|`$. The $`|M|`$ differences in $`A`$ only involve
these variables, so they already contribute degree $`|M|`$, and the other
differences must contribute none. Hence the sum of these terms is $`AB`$. Since
$`A`$ and $`B`$ have no variable in common, the product of a monomial in $`A`$
and a monomial in $`B`$ has a nonzero coefficient in $`AB`$, and therefore in
$`P`$. So $`P`$ contains a cube-free monomial, and Lemma 1 completes the proof.
$`\square`$

## Remarks

**When the matching is needed.** In a connected graph with at least two edges,
$`|N(F)| \ge |F|`$ for every $`F \subseteq E`$, unless the graph is a tree with
a perfect matching. For all other connected graphs, Lemma 2 applies to $`P`$
directly.

To see this, suppose that $`|N(F)| < |F|`$ for some $`F`$. By the proof of Lemma
3, there is a nonempty matching $`M`$ with $`|N(M)| < |M| = k`$. Contract each
edge in $`M`$ to a vertex, and merge all vertices that are not covered by
$`M`$, if there are any, into one further vertex. The resulting multigraph is
connected, and its edges, apart from loops, are exactly those in $`N(M)`$. If
the further vertex exists, then there are $`k + 1`$ vertices, and so at least
$`k`$ edges, a contradiction. Hence $`M`$ is a perfect matching. Then $`G`$ has
$`2k`$ vertices and $`|N(M)| + k < 2k`$ edges, so it is a tree.

**A generalization.** The proof only uses which variables occur in which forms,
and not the values of the nonzero coefficients. Let $`H`$ be a finite simple
graph without isolated vertices that is *claw-free*, i.e. no vertex has three
pairwise nonadjacent neighbors. For every vertex $`i`$ of $`H`$, let
$`\ell_i`$ be a real linear form that involves exactly the variables $`x_j`$
with $`j`$ adjacent to $`i`$. Then $`\prod_i \ell_i`$ contains a cube-free
monomial. The proof is the same, except that $`M`$ is now a set of pairwise
nonadjacent vertices, and Lemma 3(a) holds because $`H`$ is claw-free. The
Theorem uses the case in which $`H`$ is the line graph of $`G`$, whose vertices
are the edges of $`G`$.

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
