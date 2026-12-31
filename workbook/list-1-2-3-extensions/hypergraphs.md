# Weak and strong list weightings

- [Overview](#overview)
- [The affine forms lemma](#the-affine-forms-lemma)
- [Weak weightings](#weak-weightings)
- [Strong weightings](#strong-weightings)
- [Weak weightings with offsets](#weak-weightings-with-offsets)
- [What changes with negative labels](#what-changes-with-negative-labels)
- [Verification](#verification)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation. Numbers in brackets refer to the [references](references.md).

Two questions of Bennett, Dudek, Frieze and Helenius [1, Conjectures 1.6 and
1.5] yield to the affine forms lemma from the proof of List 1-2-3. The two
resulting list theorems have [Lean proofs][lean].

Let $`H=(V,E)`$ be finite, with distinct edges $`e\subseteq V`$. A labeling
chooses $`x_e\in L(e)`$ and gives $`v`$ the sum $`s(v)=\sum_{e\ni v}x_e`$. An
edge is *isolated* if it meets no other edge. Two vertices are *twins* if they
belong to exactly the same edges. Assume $`r\ge2`$ in the table.

| Goal within each edge | Hypotheses | Sufficient list size |
| :--- | :--- | :--- |
| Weak, two sums differ | Size $`r`$, no isolated edge | $`3`$ positive reals |
| Strong, all differ | Size $`\le r`$, no adjacent twins | $`r(r-1)+1`$ reals |

For triples, these bounds are three and seven. Both are sharp. The strong
bound also allows a fixed offset at each vertex. For weak weightings,
[offsets](#weak-weightings-with-offsets) can force us to use $`r+1`$ labels.
Even without offsets, allowing negative labels makes a difference starting at
[edge size four](#a-four-uniform-obstruction).

## The affine forms lemma

Consider finitely many real affine forms in variables with lists of
$`c+1`$ distinct real numbers. For a subfamily $`S`$, write $`D(S)`$ for
the variables with a nonzero coefficient in some member of $`S`$.

**Lemma.** One can choose from the lists so that every form is nonzero if

```math
2|S|\le c\,|D(S)| \qquad \text{for every } S.
```

Indeed, Wu and Yang [2, Theorem 1.2] give a monomial with nonzero coefficient
in the product of the linear parts, with every exponent at most $`c`$. It
survives in the top degree of the product of the affine forms. Apply Alon's
Combinatorial Nullstellensatz [3, Theorem 1.2]. The case $`c=2`$ is the
lemma in [note 0003][note].

**A useful reduction.** Suppose some system fails. Take an inclusion-minimal
failing family $`R`$. Then

```math
2|R|>c\,|D(R)|,
```

and every variable in $`D(R)`$ occurs in at least $`c+1`$ forms of $`R`$.

For the first claim, maximize $`2|S|-c|D(S)|`$ over $`S\subseteq R`$.
The maximum is positive by the lemma. If a maximizer is proper, satisfy it
by minimality and freeze its variables. For $`T\subseteq R\setminus S`$,
comparison with $`S\cup T`$ gives

```math
2|T|\le c\,|D(T)\setminus D(S)|.
```

The lemma now satisfies the remaining forms, a contradiction. For the second
claim, leave a variable occurring in at most $`c`$ forms to the end. The other
forms can be satisfied by minimality, and each deferred form forbids just one
value.

## Weak weightings

**Theorem 1.** Suppose every edge has size $`r\ge2`$ and no edge is isolated.
From arbitrary lists of three distinct positive reals one can choose labels
so that no edge is monochromatic in the vertex sums.

The common list $`\{1,2,3\}`$ gives [1, Conjecture 1.6]. Kalkowski,
Karoński and Pfender ask for the triple case in [4, Conjecture 10].

*Proof.* If $`e`$ contains a vertex of degree one, its sum is $`x_e`$.
Some other vertex of $`e`$ belongs to a second edge, so its sum exceeds
$`x_e`$. Keep all the variables, but require a test only for edges whose
vertices all have degree at least two.

Choose $`a_e\in e`$ on each such edge and require

```math
F_e=\sum_{v\in e}s(v)-r\,s(a_e)\ne0.
```

Equal sums would make $`F_e=0`$. The coefficient of $`x_f`$ is
$`|e\cap f|-r\,\mathbf{1}_{a_e\in f}`$. It vanishes for $`f=e`$ and for
disjoint edges. For every other $`f`$ the intersection has size between
$`1`$ and $`r-1`$, so the coefficient is nonzero.

For any set $`S`$ of tested edges let $`D=D(S)`$, identifying variables with
edges. Write $`d_S(v)`$ for the number of edges of $`S`$ through $`v`$.
We have $`d_S(v)\le d_D(v)`$ at every vertex.

- If $`d_S(v)=1`$, a second edge through $`v`$ belongs to $`D`$.
- If $`d_S(v)\ge2`$, all those edges belong to $`D`$ since they meet one
  another.

Summing gives $`r|S|\le r|D|`$. The lemma with $`c=2`$ finishes the proof.
$`\square`$

**Why three?** In a six-cycle, replace alternate vertices by groups of
$`r-1`$ twins, enlarging each incident edge accordingly [1, 4]. Each edge
now has size $`r`$. Its two neighboring edges must have different labels,
since their labels are the only contributions beyond its own. In particular
the three alternate edges must have pairwise different labels.

## Strong weightings

**Theorem 2.** Suppose all edges have size at most $`r`$ and no edge
contains twins. Lists of $`r(r-1)+1`$ distinct real numbers suffice to make
all sums within each edge pairwise distinct, even with an arbitrary real
offset $`b_v`$ added to each $`s(v)`$.

This gives [1, Conjecture 1.5] by taking uniform edges, zero offsets and
the common list $`\{1,\ldots,r(r-1)+1\}`$.

*Proof.* Take one form $`b_u+s(u)-b_v-s(v)`$ for each unordered pair
$`uv`$ of distinct vertices sharing an edge. Its variables are the edges
that separate the pair, meaning they contain just one endpoint.

Suppose $`R`$ is a minimal failing family of pairs. Put $`D=D(R)`$ and
$`c=r(r-1)`$. Call a vertex *internal* if every edge through it lies in
$`D`$. Every edge outside $`D`$ contains either both ends or neither end
of each pair in $`R`$. Thus both ends of a pair have the same status.
Call these two ends *partners*.

Write $`k_f`$ for the number of internal vertices in $`f\in D`$. In fact
$`k_f\ge1`$. Otherwise each vertex of $`f`$ lies in some edge outside
$`D`$, which contains all its partners in $`R`$. It has at most $`r-1`$
partners, so $`x_f`$ occurs in at most $`r(r-1)`$ forms, contradicting
the reduction.

Count the two types of pairs separately.

- Each internal pair shares some edge of $`D`$. Counting both ends gives
  at most $`\sum_{f\in D} k_f(k_f-1)`$ incidences.
- In the graph of the other pairs, each connected component lies in a
  single edge outside $`D`$, since membership propagates along pairs. A
  component on $`t\le r`$ vertices has at most $`t(t-1)`$ pair incidences.
  At most one vertex misses $`D`$ altogether, since two such vertices
  would be twins. So the component contributes at least $`t-1`$ vertex
  incidences with $`D`$. This bounds its pair incidences by $`r`$ times
  that number.

Together these give

```math
2|R|\le \sum_{f\in D} \bigl(k_f(k_f-1)+r(r-k_f)\bigr)
\le r(r-1)|D|.
```

The slack in each summand is $`(k_f-1)(r-k_f)\ge0`$. This contradicts the
first inequality of the reduction. $`\square`$

**Sharpness.** Use the projective plane of order $`r-1`$ when $`r-1`$ is
a prime power [1, Theorem 1.1]. Its incident point-line pairs are the
vertices. Make an edge for each point and each line, consisting of all its
incident pairs. These edges have size $`r`$. The sum at $`(p,\ell)`$ is
$`x_p+x_\ell`$. Any two points share a line, so their point edges must
have different labels. There are $`r(r-1)+1`$ points.

**Dual form.** In a family of distinct sets with each element in at most
$`r`$ sets, label the elements so that intersecting sets have different
sums. Take a vertex for each set and an edge for each element, containing
the sets it belongs to. Elements with identical incidence give repeated
edges, which the proof allows by keeping their variables separate. This
gives $`C(r)=r(r-1)+1`$ as a sufficient bound in Grytczuk's Conjecture 14
[5].

## Weak weightings with offsets

**Claim.** In the setting of Theorem 1, allow arbitrary real offsets
$`b_v`$ and test the sums $`b_v+s(v)`$. Then $`r+1`$ arbitrary real choices
per edge are sufficient and sometimes necessary. At $`r=2`$ this is
Theorem 2 of [List 1-2-3][note].

**Reduction to disjoint edges.** Suppose each list has at least three
elements. Take an inclusion-minimal family $`R`$ of edges on which we
cannot avoid monochromatic sums. We claim the edges of $`R`$ are pairwise
disjoint. All edge labels remain available throughout this argument.

For $`S\subseteq R`$, write $`N(S)`$ for the union of the open neighborhoods
of $`S`$ in the edge intersection graph. Maximize $`|S|-|N(S)|`$. Removing
from $`S`$ all edges meeting another member deletes at least as many
neighbors, since all the removed edges leave $`N(S)`$ too. Thus some
maximizer $`M`$ consists of disjoint edges.

If $`M`$ is proper, satisfy its tests by minimality and freeze the labels
in $`N(M)`$. This preserves the tests since each edge's own label cancels.
For every $`T\subseteq R\setminus M`$, comparison with $`M\cup T`$ gives

```math
|T|\le |N(T)\setminus N(M)|.
```

Use the forms $`F_e`$ of Theorem 1 with the offsets included. The right
side counts exactly the unfrozen variables occurring in the forms for
$`T`$. Thus the affine forms lemma with $`c=2`$ satisfies the remaining
tests. This contradicts failure, so $`R=M`$.

**Upper bound.** Every edge of $`R`$ meets some other edge $`f`$. By
disjointness, $`f`$ meets at most $`r`$ members of $`R`$. Satisfy the tests
avoiding $`x_f`$ by minimality, then choose $`x_f`$ last. Each remaining
test forbids at most one value, since $`f`$ meets a proper nonempty part
of that edge. One of the $`r+1`$ choices works.

**Lower bound.** Take a central edge $`\{v_1,\ldots,v_r\}`$. At each
$`v_i`$ add a pendant edge containing $`r-1`$ new vertices. Give every
edge the list $`\{1,\ldots,r\}`$. Put offset zero at the central vertices
and offset $`i`$ at all new vertices on pendant edge $`i`$. Choosing
$`i`$ on the central edge makes that pendant edge monochromatic, whatever
its own label. $`\square`$

## What changes with negative labels

In Theorem 1, positivity only handles vertices of degree one. If every
nonisolated vertex has degree at least two, the proof already works for any
three real labels, even with fixed vertex offsets. In general the following
example separates the weak list problem from its positive version.

### A four-uniform obstruction

Take four variable edges $`A,B,C,D`$ with lists $`\{0,1,2\}`$ on $`A,B`$
and $`\{0,-1,-2\}`$ on $`C,D`$. Make one vertex for each of the nine words

```math
A,\quad B,\quad C,\quad D,\quad AD,\quad BD,\quad BC,\quad ABC,\quad ACD.
```

Each variable edge consists of the four words containing its letter. For
each word, add a test edge containing that vertex and three fresh vertices
used nowhere else. Give all test edges the list $`\{1,2,3\}`$.

Each test edge is monochromatic exactly when the labels of the letters in
its word sum to zero. The singletons force nonzero labels. The three pairs
force $`|x_A|=|x_B|`$ and $`|x_C|=|x_D|`$, with the two magnitudes different.
If $`x_A=1`$, then $`ABC`$ sums to zero. If $`x_A=2`$, then $`ACD`$ does.
This rules out all $`3^4=81`$ choices. Adding fresh vertices to each edge
gives the same obstruction in every larger uniformity.

### Why triples escape

**Claim.** For $`r\ge3`$, lists of $`r`$ distinct arbitrary reals suffice
for a weak weighting of an $`r`$-uniform hypergraph without isolated edges.
In particular the worst-case list sizes for triples and quadruples are
exactly three and four.

Take a minimal failing family as in the preceding reduction. On each
tested edge, subtract its own label from all its sums. A test asks that
the resulting $`r`$ sums are not all equal. Each variable that occurs in
the tests occurs at most $`r`$ times, since the tested edges are disjoint.
It must occur exactly $`r`$ times. Otherwise, as before, we can label it
last.

Thus each variable meets just one vertex of each test it occurs in. At a
test, group the variables according to this vertex. An empty group has
sum zero. Call a test *simple* if it has only one nonempty group, in which
case that group's sum must be nonzero.

**Simple tests.** These can all be met even with one extra requirement
that a nonempty group sum avoid a specified constant, provided each variable
still occurs at most $`r`$ times in total. Delete duplicate singleton tests.
In any subfamily of $`m`$ requirements on $`n`$ variables, at most $`n+1`$
are singletons. Counting occurrences gives

```math
2m\le rn+n+1,\qquad m\le (r-1)n
```

by integrality and $`r\ge3`$. Hall's theorem with $`r-1`$ copies of each
variable assigns each requirement a variable in its sum. In the product
of the linear parts the resulting monomial cannot cancel, since all
coefficients are positive. Apply the Combinatorial Nullstellensatz.

**Separating the groups.** Form the bipartite incidence graph of tests and
variables in the minimal failing family. It is connected by minimality.
Remove any nonsimple test $`T`$. No remaining component can meet two of
its groups. To see this, suppose variables $`x,y`$ in different groups
were still connected. Replace $`T`$ by the stronger requirement that the
group sum of $`y`$ differ from the sum of a third group, possibly empty.
This omits $`x`$ and retains $`y`$.

The modified system still fails. Any minimal failing subfamily must contain
the new requirement, since the original tests other than $`T`$ are
satisfiable. Again every variable it uses must occur in $`r`$ requirements.
Starting at $`y`$, this forces every test along the path to $`x`$ into
the subfamily. But $`x`$ now occurs at most $`r-1`$ times, a contradiction.

**Finishing.** If there is a nonsimple test, choose such a $`T`$ and a
component of its deletion of smallest possible order, minimizing over all
choices of $`T`$. That component has only simple tests. Otherwise deleting
a nonsimple test in it would yield a smaller component away from $`T`$,
by the separation just proved.

Satisfy all tests outside this component except $`T`$ by minimality. Only
one group of $`T`$ meets the component. Require its sum to differ from
another group's now fixed sum. Subtracting any fixed contributions leaves
one extra requirement on the variables inside the component. It replaces
one occurrence of $`T`$ for each variable it uses. The simple-test argument
now satisfies everything, a contradiction. $`\square`$

## Verification

[`lean/Hypergraph123.lean`][lean] imports the affine forms lemma from
[`Antimagic.lean`](../../lean/Antimagic.lean). To check it from the repo root,
run

```sh
cd lean
lake build Antimagic
lake env lean -DwarningAsError=true Hypergraph123.lean
```

This standalone file is outside the default `Notes` target. In the
namespace `LittleGrasshopper.Hypergraph123`, `exists_choice_of_dense`
formalizes the reduction, `weak_list123` and `strong_list` prove Theorems
1 and 2, and `distinguish_intersecting` proves the dual form. The arguments
about sharpness, offsets in weak weightings and arbitrary signs are
handwritten.

[note]: ../../notes/0003/list-1-2-3-conjecture.md
[lean]: ../../lean/Hypergraph123.lean
