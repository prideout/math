# The cut criterion

- [Overview](#overview)
- [A cut criterion for arbitrary lists](#a-cut-criterion-for-arbitrary-lists)
- [Using the edges of a maximum cut](#using-the-edges-of-a-maximum-cut)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation. Numbers in brackets refer to the [references](references.md).

A [cut criterion][cuts] covers some dense graphs, including every clique with
a matching removed.

On any graph, [a maximum cut][maxcut] supplies enough edge variables to handle
all inequalities within the two sides.

The proof of the criterion introduces two tools that most other topics use to
find squarefree coefficients. They are the [span lemma](#a-span-of-products)
and the [pairing](#pairing-a-polynomial-with-itself) of $`D_G`$ with products
of vertex and edge forms.

## A cut criterion for arbitrary lists

Write $`e(A)`$ for the number of edges inside $`A`$ and $`e(A,B)`$ for
the number between disjoint sets $`A,B`$.

**Theorem 6.** The polynomial $`P_G`$ has a nonzero squarefree coefficient
if, for every pair of disjoint vertex sets,

```math
e(A,B)-e(A)-e(B)\le |A|+|B|. \tag{2}
```

Thus the List 1-2 Conjecture holds for these graphs. In particular, we
may delete a matching of any size from a clique. Indeed, in a clique
the left side is

```math
\frac{|A|+|B|-(|A|-|B|)^2}{2}.
```

Deleting a matching increases this by at most $`(|A|+|B|)/2`$. The
criterion also covers line graphs of simple graphs. Partition the edges
of a line graph into the cliques on the edges incident to each original
vertex. Each line graph vertex belongs to two of these cliques. Summing
the clique bound gives (2).

### A span of products

Here is the fact from zonotopal algebra that we need [12, Theorem 4.10].
We give a short proof using all directions. For a list $`X`$ of linear
forms in $`z`$, let $`\mathcal P(X)`$ be the real span of all products
of sublists, including the empty product. Write $`\deg_a f`$ for the
degree in $`t`$ of $`f(z+ta)`$, with $`z`$ still indeterminate.

**Lemma.** $`f\in\mathcal P(X)`$ if and only if in every direction $`a`$,

```math
\deg_a f\le \#\{\ell\in X:\ell(a)\ne0\}.
```

*Proof.* Each product satisfies the bounds. For the converse discard
zero forms and induct on the length of $`X`$. An empty list allows
only constants. Remove one form $`\ell`$, leaving $`Y`$. Restrict to
the hyperplane $`\ell=0`$. In directions parallel to this hyperplane,
the degree cannot increase and $`\ell`$ contributed nothing to the
bound. By induction the restriction is a combination of products from
the restricted list $`Y`$. Lift these same products to a polynomial
$`g\in\mathcal P(Y)`$. Then $`f-g=\ell h`$. In each direction with
$`\ell(a)\ne0`$, division lowers the degree by one. In the remaining
directions it leaves the degree unchanged. Thus $`h`$ satisfies the
bounds for $`Y`$. Induction gives $`h\in\mathcal P(Y)`$, as required.
$`\square`$

### Pairing a polynomial with itself

Put

```math
D_G(z)=\prod_{ij\in E}(z_i-z_j), \qquad
X_G=(z_i:i\in V)\ \cup\ (z_i+z_j:ij\in E).
```

Use the real inner product
$`\langle f,g\rangle=(g(\partial)f)(0)`$, in which distinct monomials
are orthogonal and $`\langle z^\alpha,z^\alpha\rangle=\prod_i\alpha_i!`$.
The squarefree coefficients of $`P_G`$ are exactly the pairings of
$`D_G`$ with products of $`m`$ members of $`X_G`$ taken without
replacement. This follows by taking one derivative per selected variable
in $`P_G`$. In particular, if $`D_G\in\mathcal P(X_G)`$, at least one
pairing is nonzero since $`\langle D_G,D_G\rangle>0`$.

The directional degree of $`D_G`$ counts the edges with $`a_i\ne a_j`$.
Compare this with the number of nonzero members of $`X_G`$ at $`a`$.
An edge contributes equally to the two counts unless its endpoint
values are equal or opposite and nonzero. Group the vertices with
each absolute value $`r>0`$ into $`A_r=\{i:a_i=r\}`$ and
$`B_r=\{i:a_i=-r\}`$. The first count minus the second is

```math
\sum_{r>0}\big(e(A_r,B_r)-e(A_r)-e(B_r)-|A_r|-|B_r|\big),
```

where we sum over absolute values present. By (2) this is nonpositive.
The lemma proves Theorem 6. Conversely, directions with entries in
$`\{0,1,-1\}`$ show that (2) is necessary for this particular span
membership. It is stronger than goodness. For example, $`K_{3,3}`$
is cubic but its two parts violate (2). $`\square`$

## Using the edges of a maximum cut

**Theorem 7.** Let $`B`$ be the edges crossing a maximum cut of any
finite simple graph and let $`H`$ be the spanning graph of all other
edges. Fix the vertex labels and the labels on $`H`$ arbitrarily.
From any two-element real lists on $`B`$, we can choose labels making
the sums different on every edge of $`H`$.

*Proof.* Write $`\delta_F(U)`$ for the edges of $`F`$ with exactly
one endpoint in $`U`$. Flipping all vertices of $`U`$ to the other
side of the cut gives

```math
|\delta_H(U)|\le|\delta_B(U)| \qquad (U\subseteq V).
```

Take any direction $`a`$. Sum these inequalities over the level sets
$`\{i:a_i=c\}`$ of $`a`$. Each edge with unequal endpoint values
is counted twice. Thus $`D_H`$ satisfies the directional bounds for
the list $`(z_i-z_j:ij\in B)`$. By the lemma it is a combination
of products of these differences taken without replacement.

Negate the variables on one side of the cut. Each edge of $`H`$
lies within one side, so $`D_H`$ changes only by an overall sign.
Each difference on $`B`$ becomes a sum up to sign. Pairing with
$`D_H`$ now gives a nonzero squarefree coefficient using only edges
of $`B`$. The fixed labels affect only lower degrees. Apply the
Combinatorial Nullstellensatz. $`\square`$

### When parity settles the crossing edges

For example, suppose the vertex lists have odd integer gaps and
the lists on $`B`$ have even integer gaps. All offsets and all lists
on $`H`$ can be arbitrary reals. First fix the labels on $`H`$ and
temporarily use the lower labels on $`B`$. Choose the vertex labels
to make the floors of the sums even on one side and odd on the other.
Changing labels on $`B`$ preserves those parities. Theorem 7 finishes
all remaining comparisons.

In general Theorem 7 leaves the comparisons on $`B`$ open. Even on
a triangle, two crossing edges with lists $`\{0,1\}`$ and all fixed
labels zero illustrate the difficulty. The third edge requires the
crossing labels to differ, which forces a tie on a crossing edge. Here
we need the freedom to change some of the fixed labels too.

[cuts]: #a-cut-criterion-for-arbitrary-lists
[maxcut]: #using-the-edges-of-a-maximum-cut
