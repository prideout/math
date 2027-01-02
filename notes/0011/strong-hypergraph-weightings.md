---
date: 2026-12-21
pdf: true
abstract: >-
  We prove that every finite hypergraph whose edges have size at most $r$
  ($r \ge 2$) and contain no pair of twin vertices admits a strong edge
  weighting from arbitrary real lists of size $r(r - 1) + 1$, even when
  arbitrary real offsets are added to the vertex sums: any two distinct vertices
  sharing an edge receive different sums. This resolves the list and offset
  strengthening of Conjecture 1.5 of Bennett, Dudek, Frieze, and Helenius. The
  bound $r(r - 1) + 1$ is sharp whenever $r - 1$ is a prime power, as shown by
  the point-line incidence hypergraph of a projective plane of order $r - 1$.
  Dualizing vertices and edges yields a matching bound for Grytczuk's Conjecture
  14: in any finite family of distinct sets where each element lies in at most
  $r$ sets, arbitrary real lists of size $r(r - 1) + 1$ suffice to give distinct
  sums to all intersecting pairs. The proof combines the Wu–Yang weighted
  permanent theorem and Alon's Combinatorial Nullstellensatz with a
  minimal-counterexample reduction, showing that internal and external vertex
  pairs together contribute at most $r(r - 1)|D|$ ordered incidences.
---

# Strong List Weightings of Hypergraphs and Intersecting Set Families

- [Introduction](#introduction)
- [Proof sketch](#proof-sketch)
- [The affine forms lemma and dense reduction](#the-affine-forms-lemma-and-dense-reduction)
- [Proof of Theorem 1](#proof-of-theorem-1)
- [Sharpness and the dual form](#sharpness-and-the-dual-form)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

Let $`H = (V, E)`$ be a finite hypergraph (allowing repeated edges with
separate labels). Given real edge labels $`x : E \to \mathbb{R}`$ and real
vertex offsets $`b : V \to \mathbb{R}`$, define the offset vertex sum at
$`v \in V`$ by

```math
b_v + s(v), \qquad s(v) = \sum_{e \in E :\, v \in e} x_e.
```

A labeling is a **strong weighting** of $`H`$ if any two distinct vertices
sharing an edge receive different sums—that is, every edge is rainbow in the
vertex sums. Two distinct vertices are *twins* if they belong to exactly the
same edges; twins always have equal sums $`s(u) = s(v)`$, so no edge may
contain twins if a strong weighting (with zero offsets) is to exist.

It was conjectured in [[1, Conjecture 1.5]][ref] that for every $`r \ge 3`$
there is a constant $`w(r)`$ such that every $`r`$-uniform hypergraph without
twins admits a strong weighting from $`\{1, \dots, w(r)\}`$, and shown there
that $`w(r)`$ must be at least $`r(r - 1) + 1`$ whenever $`r - 1`$ is a prime
power [[1, Theorem 1.1]][ref]. We prove that $`w(r) = r(r - 1) + 1`$ always
suffices, in a stronger list version with arbitrary real offsets, edges of size
at most $`r`$, and twins allowed as long as no edge contains both.

**Theorem 1.** *Let $`H = (V, E)`$ be a finite hypergraph whose edges all have
size at most $`r`$ ($`r \ge 2`$), such that no edge contains a pair of twins.
Given a list $`L(e)`$ of $`r(r - 1) + 1`$ distinct real numbers for each edge
$`e \in E`$ and an arbitrary real offset $`b_v`$ for each vertex $`v \in V`$,
there exist labels $`x_e \in L(e)`$ such that $`b_u + s(u) \ne b_v + s(v)`$
whenever distinct vertices $`u, v`$ share an edge.*

For $`r = 2`$, $`r(r - 1) + 1 = 3`$ recovers the List 1-2-3 Conjecture with
arbitrary vertex offsets; for $`r = 3`$, lists of size $`7`$ suffice. The bound
$`r(r - 1) + 1`$ is sharp whenever $`r - 1`$ is a prime power: the point-line
incidence hypergraph of a projective plane of order $`r - 1`$—whose vertices
are the incident point-line *flags* and whose edges correspond to points and
lines—has $`r(r - 1) + 1`$ point edges, every two of which meet a common line
edge, forcing all $`r(r - 1) + 1`$ point edges to take distinct labels
(Figure 1).

![The Fano plane incidence hypergraph and its 7 point edges](figure1.svg)

*Figure 1. The Fano plane ($`r = 3`$) gives a $`3`$-uniform incidence
hypergraph whose seven point edges must all receive distinct labels.*

Dualizing the incidence relation—swapping vertices and edges—immediately
resolves Conjecture 14 of [[4]][ref] on distinguishing intersecting sets.

**Corollary 1.** *Let $`\mathcal{F}`$ be a finite family of distinct finite
sets in which every element belongs to at most $`r`$ sets ($`r \ge 2`$). Given
a list $`L(a)`$ of $`r(r - 1) + 1`$ distinct real numbers for each element $`a`$
and an arbitrary real offset $`b_S`$ for each set $`S \in \mathcal{F}`$, one
can choose $`x_a \in L(a)`$ so that*

```math
b_S + \sum_{a \in S} x_a \ne b_T + \sum_{a \in T} x_a
```

*for all distinct intersecting sets $`S, T \in \mathcal{F}`$.*

## Proof sketch

1. **Affine forms lemma and dense reduction.** The weighted permanent theorem
   [[2]][ref] and the Combinatorial Nullstellensatz [[3]][ref] solve any system
   of real affine forms from lists of size $`c + 1`$ if $`2|S| \le c\,|D(S)|`$
   for every subfamily $`S`$. Taking an inclusion-minimal failing subfamily
   $`R`$ yields a *dense* obstruction: $`2|R| > c\,|D(R)|`$, and every variable
   in $`D(R)`$ appears in at least $`c + 1`$ forms of $`R`$.
2. **Separating internal and external pairs.** Set $`c = r(r - 1)`$ and form
   one affine form $`b_u + s(u) - b_v - s(v)`$ per unordered pair $`uv`$ sharing
   an edge. In a minimal failing family $`R`$, call a vertex *internal* if all
   edges through it lie in $`D = D(R)`$. Because edges outside $`D`$ cannot
   separate any pair in $`R`$, every pair in $`R`$ has either both ends
   internal or neither end internal.
3. **Double counting against $`r(r - 1)|D|`$.** Using the minimum occurrence
   condition $`c + 1 = r(r - 1) + 1`$, every edge $`f \in D`$ contains at least
   one internal vertex ($`k_f \ge 1`$). Internal pairs contribute at most
   $`\sum_{f \in D} k_f(k_f - 1)`$ incidences, while each connected component
   of non-internal pairs lies inside a single edge outside $`D`$ and has at
   most one vertex missing $`D`$ (by twin-freeness), contributing at most
   $`\sum_{f \in D} r(r - k_f)`$ incidences. Summing gives
   $`2|R| \le r(r - 1)|D|`$, contradicting the dense reduction.

## The affine forms lemma and dense reduction

Consider finitely many real affine forms in variables $`x_j`$, each equipped
with a list $`L_j`$ of $`c + 1`$ distinct real numbers. For a subfamily $`S`$,
write $`D(S)`$ for the set of variables occurring with nonzero coefficient in
at least one form of $`S`$.

**Lemma 1** (Affine forms lemma). *One can choose $`x_j \in L_j`$ so that every
form is nonzero whenever*

```math
2|S| \le c\,|D(S)| \qquad \text{for every subfamily } S.
```

*Proof.* By the weighted permanent theorem [[2, Theorem 1.2]][ref]
(independently [[5]][ref]), the product of the linear parts of the forms
contains a monomial with nonzero coefficient in which every variable has
exponent at most $`c`$. This monomial survives in the top degree of the product
of the affine forms, and the Combinatorial Nullstellensatz
[[3, Theorem 1.2]][ref] produces a choice from lists of size $`c + 1`$ where
the product is nonzero. $`\square`$

**Lemma 2** (Dense minimal counterexample). *If a finite system of affine forms
fails to have a solution from lists of size $`c + 1`$, then an
inclusion-minimal failing subfamily $`R`$ satisfies:*

1. $`2|R| > c\,|D(R)|`$, *and*
2. *every variable in $`D(R)`$ occurs with nonzero coefficient in at least
   $`c + 1`$ forms of $`R`$.*

*Proof.* Maximize $`2|S| - c\,|D(S)|`$ over all $`S \subseteq R`$. By Lemma 1
the maximum is strictly positive. If a maximizer $`S`$ were proper, we could
satisfy $`S`$ by minimality of $`R`$ and freeze all variables in $`D(S)`$. For
any $`T \subseteq R \setminus S`$, comparing $`S \cup T`$ with $`S`$ yields

```math
2|T| \le c\,|D(T) \setminus D(S)|,
```

so Lemma 1 would satisfy the remaining forms on $`R \setminus S`$, a
contradiction. Hence $`S = R`$ and $`2|R| > c\,|D(R)|`$.

For the second claim, suppose some variable $`x_j \in D(R)`$ occurred in at
most $`c`$ forms of $`R`$. Removing those forms leaves a proper subfamily
satisfiable by minimality of $`R`$. Keeping all other variables fixed and
choosing $`x_j`$ last, each of the at most $`c`$ removed forms forbids at most
one value of $`x_j`$, leaving at least one valid choice in $`L_j`$, a
contradiction. $`\square`$

## Proof of Theorem 1

For each unordered pair $`uv`$ of distinct vertices sharing at least one edge
of $`H`$, introduce the affine form

```math
F_{uv}(x) = b_u + s(u) - b_v - s(v).
```

An edge variable $`x_f`$ occurs with nonzero coefficient ($`\pm 1`$) in
$`F_{uv}`$ precisely when $`f`$ *separates* $`u`$ and $`v`$, meaning
$`|f \cap \{u, v\}| = 1`$.

Set $`c = r(r - 1)`$, and suppose for contradiction that the system of forms
$`F_{uv}`$ has no solution from lists of size $`c + 1`$. By Lemma 2, take an
inclusion-minimal failing family $`R`$ of vertex pairs and put $`D = D(R)`$.
Call two vertices *partners* if they form a pair in $`R`$.

Call a vertex $`v`$ *internal* if every edge of $`H`$ containing $`v`$ belongs
to $`D`$, and *external* otherwise. Every edge $`e \notin D`$ fails to separate
every pair in $`R`$, so $`e`$ contains either both endpoints or neither
endpoint of each pair in $`R`$. Consequently, any two partners have the same
status: both are internal, or both are external.

For each edge $`f \in D`$, let $`k_f`$ be the number of internal vertices in
$`f`$. We claim that $`k_f \ge 1`$ for every $`f \in D`$. Suppose to the
contrary that every vertex $`v \in f`$ is external. Then $`v`$ lies in some
edge $`e_v \notin D`$, and since $`e_v`$ cannot separate $`v`$ from any of its
partners, every partner of $`v`$ also belongs to $`e_v`$. Because
$`|e_v| \le r`$, $`v`$ has at most $`r - 1`$ partners. Each pair in $`R`$
separated by $`f`$ has one endpoint in $`f`$ and the other outside $`f`$, so
$`f`$ separates at most $`|f|(r - 1) \le r(r - 1) = c`$ pairs in $`R`$. This
contradicts Lemma 2(2). Thus $`1 \le k_f \le |f| \le r`$ for every $`f \in D`$.

Now double-count the $`2|R|`$ ordered pairs $`(u, v)`$ with $`uv \in R`$,
splitting into internal pairs and external pairs.

**Internal pairs.** Every pair $`uv \in R`$ shares at least one edge of $`H`$;
when $`u`$ and $`v`$ are internal, that edge lies in $`D`$. Each edge
$`f \in D`$ contains $`k_f(k_f - 1)`$ ordered pairs of internal vertices, so
internal pairs contribute at most

```math
\sum_{f \in D} k_f(k_f - 1).
```

**External pairs.** Form the graph on external vertices whose edges are the
external pairs in $`R`$. Membership in any edge $`e \notin D`$ propagates
across pairs in $`R`$, so every connected component $`C`$ of this graph lies
inside a single edge $`e \notin D`$. In particular, $`t = |C| \le r`$, and
$`C`$ contributes at most $`t(t - 1)`$ ordered pairs to $`2|R|`$. Moreover,
all vertices of $`C`$ belong to exactly the same edges outside $`D`$. At most
one vertex of $`C`$ can miss $`D`$ altogether: two such vertices would belong
to the exact same edges of $`H`$ while sharing $`e`$, contradicting the
no-twins hypothesis. Therefore at least $`t - 1`$ vertices of $`C`$ lie in at
least one edge of $`D`$, so $`C`$ accounts for at least $`t - 1`$ incidences
between external vertices and edges of $`D`$. Since
$`t(t - 1) \le r(t - 1)`$, summing over all components $`C`$ bounds the
number of ordered external pairs by $`r`$ times the total number of
external-vertex incidences in $`D`$:

```math
\sum_{f \in D} r(|f| - k_f) \le \sum_{f \in D} r(r - k_f).
```

Combining both contributions yields

```math
2|R| \le \sum_{f \in D} \bigl(k_f(k_f - 1) + r(r - k_f)\bigr)
     = r(r - 1)|D| - \sum_{f \in D} (k_f - 1)(r - k_f)
     \le r(r - 1)|D|,
```

using $`1 \le k_f \le r`$ in the last inequality. This contradicts Lemma 2(1)
and completes the proof. $`\square`$

## Sharpness and the dual form

**Sharpness.** Suppose $`q = r - 1`$ is a prime power, and let $`\Pi`$ be the
projective plane of order $`q`$ [[1, Theorem 1.1]][ref]. It has
$`q^2 + q + 1 = r(r - 1) + 1`$ points and as many lines, with $`r`$ points per
line and $`r`$ lines through each point. Form an $`r`$-uniform hypergraph
$`H`$ whose vertices are the *flags*, the incident point-line pairs
$`(p, \ell)`$. Create one *point edge* $`e_p`$ for each point $`p`$ (consisting
of all $`r`$ flags containing $`p`$) and one *line edge* $`e_\ell`$ for each
line $`\ell`$ (consisting of all $`r`$ flags containing $`\ell`$).

Every vertex $`(p, \ell)`$ has degree $`2`$ and sum $`x_p + x_\ell`$, and no
two vertices are twins since distinct flags differ in either their point or
their line. Any two distinct points $`p, p'`$ determine a unique line
$`\ell`$; the two flags $`(p, \ell)`$ and $`(p', \ell)`$ both lie in
$`e_\ell`$, so $`x_p + x_\ell \ne x_{p'} + x_\ell`$ forces $`x_p \ne x_{p'}`$.
Hence all $`r(r - 1) + 1`$ point edges must receive pairwise distinct labels,
showing that no common list of size $`r(r - 1)`$ can succeed.

*Proof of Corollary 1.* Given a finite family $`\mathcal{F}`$ of distinct
finite sets with every element belonging to at most $`r`$ sets, define a
hypergraph $`H`$ whose vertices are the sets $`S \in \mathcal{F}`$ and whose
edges are indexed by the ground elements $`a`$, with edge
$`e_a = \{S \in \mathcal{F} : a \in S\}`$. (Elements occurring in the same
sets give repeated edges, which Theorem 1 permits by giving them separate
variables.) Every edge has size at most $`r`$, two sets
$`S, T \in \mathcal{F}`$ share an edge precisely when
$`S \cap T \ne \varnothing`$, and no two distinct sets are twins because the
sets in $`\mathcal{F}`$ are distinct. Applying Theorem 1 to $`H`$ yields labels
$`x_a \in L(a)`$ distinguishing $`b_S + \sum_{a \in S} x_a`$ across all
distinct intersecting pairs $`S, T \in \mathcal{F}`$. $`\square`$

This settles Conjecture 14 of [[4, Section 5]][ref] with the explicit bound
$`C(r) = r(r - 1) + 1`$.

## References

1. Patrick Bennett, Andrzej Dudek, Alan Frieze, and Laars Helenius,
   "[Weak and strong versions of the 1-2-3 conjecture for uniform
   hypergraphs][bdfh]," *The Electronic Journal of Combinatorics* **23**(2)
   (2016), Paper #P2.46. Numbering follows the arXiv version.
2. Hehui Wu and Ningyuan Yang, "Proof of the weighted permanent conjecture,"
   preprint (2026), [arXiv:2612.29378](https://arxiv.org/abs/2612.29378).
3. Noga Alon, "[Combinatorial Nullstellensatz][alon],"
   *Combinatorics, Probability and Computing* **8**(1–2) (1999), 7–29.
4. Jarosław Grytczuk, "[From the 1-2-3 Conjecture to the Riemann
   Hypothesis][grytczuk]," Section 5 (2020),
   [arXiv:2003.02887](https://arxiv.org/abs/2003.02887).
5. Cinna Davis, "[A logarithmic period for the Saxton–Yu permanent
   conjecture][davis]," online manuscript, written argument by OpenAI Codex
   (2026).

[ref]: #references
[bdfh]: https://arxiv.org/pdf/1511.04569v2#page=3
[alon]: https://web.math.princeton.edu/~nalon/PDFS/null2.pdf#page=2
[grytczuk]: https://arxiv.org/pdf/2003.02887#page=10
[davis]: https://itsdavis.com/solved-conjectures/results/saxton-yu/proof/

## Lean formalization

**Status:** Complete (verified end-to-end with no `sorry`).

[`lean/StrongWeighting.lean`](../../lean/StrongWeighting.lean) proves
Theorem 1 (`strong_list_multi`), Corollary 1 (`distinguish_intersecting_sets`),
and the sharpness of the bound for projective planes (`strong_list_sharp`). It
uses the dense reduction in
[`lean/Hypergraph123.lean`](../../lean/Hypergraph123.lean), the affine forms
lemma from [`lean/Antimagic.lean`](../../lean/Antimagic.lean), and the
permanent theorem in [`lean/Saxton`](../../lean/Saxton).

```lean
/-- Theorem 1, for edges `e : E` with vertex sets `F e`, possibly repeated. -/
theorem strong_list_multi {V E : Type} [Fintype E] [DecidableEq V] {r : ℕ}
    (F : E → Finset V) (rank : ∀ e, #(F e) ≤ r)
    (noTwins : ∀ e, ∀ u ∈ F e, ∀ v ∈ F e, u ≠ v → ∃ f, ¬(u ∈ F f ↔ v ∈ F f))
    (b : V → ℝ) (L : E → Finset ℝ) (length : ∀ e, r * (r - 1) < #(L e)) :
    ∃ x : E → ℝ, (∀ e, x e ∈ L e) ∧ ∀ e, ∀ u ∈ F e, ∀ v ∈ F e, u ≠ v →
      b u + ∑ f with u ∈ F f, x f ≠ b v + ∑ f with v ∈ F f, x f

/-- Corollary 1. -/
theorem distinguish_intersecting_sets {α : Type} [DecidableEq α] {r : ℕ}
    (𝓕 : Finset (Finset α)) (degree : ∀ a, #{s ∈ 𝓕 | a ∈ s} ≤ r)
    (b : Finset α → ℝ) (L : α → Finset ℝ) (length : ∀ a, r * (r - 1) < #(L a)) :
    ∃ x : α → ℝ, (∀ a, x a ∈ L a) ∧ ∀ s ∈ 𝓕, ∀ t ∈ 𝓕, (s ∩ t).Nonempty → s ≠ t →
      b s + ∑ a ∈ s, x a ≠ b t + ∑ a ∈ t, x a

/-- Sharpness: the flag hypergraph of a projective plane of order `r - 1`. -/
theorem strong_list_sharp {r : ℕ} (hr : IsPrimePow (r - 1)) :
    ∃ (α : Type) (_ : Fintype α) (H : Hypergraph α),
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (∀ u v, H.Adj u v → u ≠ v → ∃ e ∈ H.edgeSet, ¬(u ∈ e ↔ v ∈ e)) ∧
      ∀ S : Finset ℝ, #S ≤ r * (r - 1) →
        ¬∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ S) ∧
          ∀ u v, H.Adj u v → u ≠ v → color H x u ≠ color H x v
```
