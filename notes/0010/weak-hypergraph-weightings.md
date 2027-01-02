---
date: 2026-12-21
pdf: true
abstract: >-
  We prove three sharp list-weighting theorems for weak edge weightings of
  finite $r$-uniform hypergraphs without isolated edges, where each vertex
  receives the sum of its incident edge labels and no edge may be monochromatic.
  First, arbitrary lists of three distinct positive real numbers per edge always
  suffice, settling the list strengthening of conjectures of Bennett, Dudek,
  Frieze, and Helenius and of Kalkowski, Karoński, and Pfender; this bound is
  sharp via a twin six-cycle construction. The proof applies the Wu–Yang
  weighted permanent theorem and Alon's Combinatorial Nullstellensatz to one
  linear form per edge without degree-one vertices. Second, when arbitrary real
  vertex offsets are added to the sums, lists of $r + 1$ arbitrary real numbers
  are both sufficient and sometimes necessary, proved via a reduction to
  pairwise disjoint edges in a minimal failing family. Third, without offsets or
  positivity, lists of $r$ arbitrary real numbers suffice for all $r \ge 3$,
  while three signed real labels can fail for every $r \ge 4$; the proof
  combines Hall's marriage theorem on simple tests with a separation property of
  nonsimple tests in the bipartite incidence graph.
---

# Weak List Weightings of Uniform Hypergraphs

- [Introduction](#introduction)
- [Proof sketch](#proof-sketch)
- [The affine forms lemma](#the-affine-forms-lemma)
- [Positive three-element lists](#positive-three-element-lists)
- [Arbitrary vertex offsets](#arbitrary-vertex-offsets)
- [Arbitrary real labels without positivity](#arbitrary-real-labels-without-positivity)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

Let $`H = (V, E)`$ be a finite simple hypergraph—a finite vertex set $`V`$
together with a family $`E`$ of distinct nonempty subsets of $`V`$. The
hypergraph is *$`r`$-uniform* if every edge has size $`r`$, and an edge is
*isolated* if it is disjoint from every other edge. Given real edge labels
$`x : E \to \mathbb{R}`$, define the *vertex sum* at $`v \in V`$ by

```math
s(v) = \sum_{e \in E :\, v \in e} x_e.
```

A labeling is a **weak weighting** of $`H`$ if no edge is monochromatic in the
vertex sums—that is, every edge $`e \in E`$ contains two vertices $`u, v \in e`$
with $`s(u) \ne s(v)`$. When $`r = 2`$, $`H`$ is an ordinary graph and a weak
weighting simply separates the endpoints of every edge.

It was conjectured in [[1, Conjecture 1.6]][ref] that every $`r`$-uniform
hypergraph ($`r \ge 3`$) without isolated edges admits a weak weighting from
$`\{1, 2, 3\}`$; the $`3`$-uniform case was posed in [[4, Conjecture 10]][ref].
For $`r = 2`$, the same statement is the 1-2-3 Conjecture for graphs. We prove
the stronger list version for every $`r \ge 2`$.

**Theorem 1.** *Let $`H = (V, E)`$ be a finite $`r`$-uniform hypergraph
($`r \ge 2`$) with no isolated edge. Given a list $`L(e)`$ of three distinct
positive real numbers for each edge $`e \in E`$, there exist labels
$`x_e \in L(e)`$ forming a weak weighting of $`H`$.*

The bound of three labels is sharp for every $`r \ge 2`$: take a $`6`$-cycle
and replace three alternate vertices by groups of $`r - 1`$ *twins* (vertices
belonging to the same edges), enlarging each incident edge to size $`r`$
(Figure 1). Each edge has only two neighboring edges, and their labels are the
sole contributions distinguishing its degree-$`2`$ vertices from one another,
so the two edges neighboring any given edge must receive different labels. Thus
the three alternate edges in each parity class around the cycle must receive
pairwise distinct labels, ruling out any common two-element list.

![Twin 6-cycle obstruction for 3-uniform weak weightings](figure1.svg)

*Figure 1. A $`3`$-uniform twin $`6`$-cycle with a valid weak weighting from
$`\{1, 2, 3\}`$; two labels cannot separate all six edges.*

Two natural relaxations of Theorem 1—adding arbitrary real vertex offsets
$`b_v`$ and dropping the positivity requirement on the lists—behave differently
once $`r \ge 3`$, and we determine their exact thresholds as well.

**Theorem 2** (Weak weightings with offsets). *Under the hypotheses of
Theorem 1, assign an arbitrary real offset $`b_v`$ to each vertex $`v \in V`$
and test the offset sums $`b_v + s(v)`$. Then lists of $`r + 1`$ distinct
arbitrary real numbers per edge always suffice, and lists of size $`r`$ can
fail for every $`r \ge 2`$.*

**Theorem 3** (Arbitrary real signs without offsets). *For every $`r \ge 3`$
and every finite $`r`$-uniform hypergraph with no isolated edge, lists of $`r`$
distinct arbitrary real numbers suffice for a weak weighting. For $`r \ge 4`$,
lists of three arbitrary real numbers can fail.*

In particular, the worst-case list size over arbitrary reals is $`3`$ for
$`3`$-uniform hypergraphs (triples) and $`4`$ for $`4`$-uniform hypergraphs
(quadruples).

## Proof sketch

All three theorems rest on a single algebraic tool: an **affine forms lemma**
combining the weighted permanent theorem [[2]][ref] with the Combinatorial
Nullstellensatz [[3]][ref].

1. **Positive three-element lists (Theorem 1).** Any edge containing a
   degree-$`1`$ vertex is automatically non-monochromatic when labels are
   positive, since some other vertex on the edge has degree at least $`2`$. On
   every remaining edge $`e`$, a single linear form
   $`F_e = \sum_{v \in e} s(v) - r\,s(a_e)`$ involves every intersecting edge
   $`f \ne e`$ with a nonzero coefficient. Double-counting incidences shows
   $`|S| \le |D(S)|`$ for every edge subset $`S`$, so the affine forms lemma
   with $`c = 2`$ succeeds from lists of size $`3`$.
2. **Arbitrary vertex offsets (Theorem 2).** Take an inclusion-minimal failing
   family $`R`$ of tested edges. Maximizing $`|S| - |N(S)|`$ in the edge
   intersection graph shows that the edges of $`R`$ must be pairwise disjoint;
   otherwise freezing a proper maximizer lets the affine forms lemma finish the
   rest. Every non-isolated edge of $`R`$ meets some edge $`f`$, which by
   disjointness touches at most $`r`$ tests in $`R`$, so labeling $`f`$ last
   from a list of size $`r + 1`$ succeeds. A star of $`r`$ pendant edges around
   a central edge gives the matching lower bound.
3. **Arbitrary real signs (Theorem 3).** A $`4`$-uniform gadget with four
   variable edges ($`\{0, 1, 2\}`$ and $`\{0, -1, -2\}`$) and nine test edges
   shows that three signed labels can fail for $`r \ge 4`$. On the positive
   side, in a minimal failing family for list size $`r \ge 3`$, every
   participating variable meets exactly $`r`$ disjoint test edges, one vertex
   each. Simple tests (where only one vertex of the test sees active variables)
   are handled by Hall's marriage theorem and positive monomials, and a
   connectivity separation argument reduces any nonsimple test to a minimal
   component containing only simple tests.

## The affine forms lemma

Consider finitely many real affine forms in variables $`x_j`$, each equipped
with a list $`L_j`$ of $`c + 1`$ distinct real numbers. For a subfamily $`S`$
of forms, write $`D(S)`$ for the set of variables occurring with nonzero
coefficient in at least one member of $`S`$.

**Lemma 1.** *One can choose $`x_j \in L_j`$ for every $`j`$ so that every form
is nonzero whenever*

```math
2|S| \le c\,|D(S)| \qquad \text{for every subfamily } S.
```

*Proof.* By the weighted permanent theorem [[2, Theorem 1.2]][ref]
(independently [[5]][ref]), the expansion condition $`2|S| \le c\,|D(S)|`$
guarantees that the product of the linear parts of the forms contains a
monomial with nonzero coefficient in which every variable has exponent at most
$`c`$. This monomial has maximum total degree, so adding constant terms to the
forms does not alter its coefficient in the product of the affine forms. Since
every list has size $`c + 1`$, the Combinatorial Nullstellensatz
[[3, Theorem 1.2]][ref] supplies a valid choice from the lists making the
product—and hence every form—nonzero. $`\square`$

## Positive three-element lists

*Proof of Theorem 1.* If an edge $`e \in E`$ contains a vertex $`u`$ of degree
$`1`$, then $`s(u) = x_e`$. Because $`e`$ is not isolated, some other vertex
$`v \in e`$ belongs to a second edge $`f \ne e`$. Since all edge labels are
strictly positive, $`s(v) \ge x_e + x_f > x_e = s(u)`$, so $`e`$ is never
monochromatic.

Keep all edge variables $`x_e`$ ($`e \in E`$), but impose a test only on the
set $`E^* \subseteq E`$ of edges whose vertices all have degree at least $`2`$.
On each edge $`e \in E^*`$, choose an arbitrary vertex $`a_e \in e`$ and define
the linear form

```math
F_e(x) = \sum_{v \in e} s(v) - r\,s(a_e).
```

If all vertices of $`e`$ have the same sum, then $`F_e(x) = 0`$; thus
$`F_e(x) \ne 0`$ guarantees that $`e`$ is not monochromatic. Expanding $`F_e`$
in the edge variables, the coefficient of $`x_f`$ is

```math
|e \cap f| - r\,\mathbf{1}_{a_e \in f}.
```

This vanishes when $`f = e`$ (giving $`r - r = 0`$) and when
$`e \cap f = \varnothing`$. For every other edge $`f \ne e`$ intersecting $`e`$,
distinctness and $`r`$-uniformity give $`1 \le |e \cap f| \le r - 1`$, so the
coefficient is nonzero regardless of whether $`a_e \in f`$. Thus
$`D(\{F_e\})`$ consists precisely of all edges $`f \ne e`$ that intersect
$`e`$.

Now take any subset $`S \subseteq E^*`$ and write $`D = D(S)`$. For each vertex
$`v \in V`$, let $`d_S(v)`$ and $`d_D(v)`$ denote the numbers of edges of $`S`$
and $`D`$, respectively, containing $`v`$. We claim $`d_S(v) \le d_D(v)`$ for
every $`v \in V`$:

- If $`d_S(v) = 0`$, the inequality is trivial.
- If $`d_S(v) = 1`$, the unique edge $`e \in S`$ through $`v`$ lies in $`E^*`$,
  so $`v`$ has degree at least $`2`$ in $`H`$; any second edge $`f \ne e`$
  through $`v`$ belongs to $`D`$, giving $`d_D(v) \ge 1 = d_S(v)`$.
- If $`d_S(v) \ge 2`$, every edge of $`S`$ through $`v`$ meets another edge of
  $`S`$ at $`v`$, so all of them belong to $`D`$, giving
  $`d_D(v) \ge d_S(v)`$.

Summing over all $`v \in V`$ and using $`r`$-uniformity gives

```math
r|S| = \sum_{v \in V} d_S(v) \le \sum_{v \in V} d_D(v) = r|D|,
```

hence $`|S| \le |D(S)|`$. Applying Lemma 1 with $`c = 2`$ completes the proof.
$`\square`$

## Arbitrary vertex offsets

*Proof of Theorem 2.* We first prove a general reduction that applies to both
Theorem 2 and Theorem 3.

**Lemma 2** (Reduction to disjoint edges). *Let $`H = (V, E)`$ be a finite
$`r`$-uniform hypergraph ($`r \ge 2`$) with no isolated edge, arbitrary real
offsets $`b_v`$, and lists $`L(e)`$ of at least three distinct real numbers. If
$`H`$ fails to have a weak weighting, let $`R \subseteq E`$ be an
inclusion-minimal set of edges on which monochromatic sums cannot be avoided
(keeping all edge variables in $`E`$ available). Then the edges of $`R`$ are
pairwise disjoint.*

*Proof.* For $`S \subseteq R`$, let $`N(S) \subseteq E`$ denote the union of
the open neighborhoods of edges of $`S`$ in the edge intersection graph—that
is, $`f \in N(S)`$ iff $`f \ne e`$ and $`f \cap e \ne \varnothing`$ for some
$`e \in S`$. Choose $`M \subseteq R`$ maximizing $`|S| - |N(S)|`$, and among
maximizers choose one of minimum size. If two edges of $`M`$ intersected,
removing every edge of $`M`$ that intersects another member of $`M`$ would
remove all such edges from $`N(M)`$ as well, preserving or increasing
$`|M| - |N(M)|`$ while decreasing $`|M|`$. Hence the edges of $`M`$ are
pairwise disjoint.

Suppose for contradiction that $`M \subsetneq R`$. By minimality of $`R`$, we
can choose labels $`x_e \in L(e)`$ making every edge of $`M`$ non-monochromatic.
Freeze the labels of all edges in $`N(M)`$; because an edge's own label cancels
from differences of vertex sums on that edge, the tests on $`M`$ remain
satisfied regardless of how edges outside $`N(M)`$ are subsequently relabeled.
For every subset $`T \subseteq R \setminus M`$, maximality of $`M`$ compared to
$`M \cup T`$ gives

```math
|M| - |N(M)| \ge |M| + |T| - |N(M) \cup N(T)|,
```

so $`|T| \le |N(T) \setminus N(M)|`$. On each edge $`e \in R \setminus M`$,
take the affine form

```math
F_e(x) = \sum_{v \in e} (b_v + s(v)) - r\,(b_{a_e} + s(a_e))
```

for an arbitrary $`a_e \in e`$. As in the proof of Theorem 1, its active
unfrozen variables are precisely $`N(\{e\}) \setminus N(M)`$. Thus
$`|T| \le |D(T)|`$ holds for all $`T \subseteq R \setminus M`$, and Lemma 1
with $`c = 2`$ satisfies all remaining tests on $`R \setminus M`$,
contradicting the failure of $`R`$. Hence $`R = M`$ consists of pairwise
disjoint edges. $`\square`$

**Upper bound.** Suppose every list has size at least $`r + 1`$, and let
$`R \subseteq E`$ be a minimal failing family. By Lemma 2, the edges of $`R`$
are pairwise disjoint. Pick any $`e \in R`$; since $`e`$ is not isolated, some
edge $`f \in E \setminus \{e\}`$ intersects $`e`$. Because the edges of $`R`$
are pairwise disjoint and $`|f| = r`$, $`f`$ intersects at most $`r`$ edges of
$`R`$.

By minimality of $`R`$, choose labels satisfying all edges of $`R`$ that are
disjoint from $`f`$, leaving $`x_f`$ to be chosen last. For each edge
$`e' \in R`$ intersecting $`f`$, distinctness gives
$`1 \le |e' \cap f| \le r - 1`$, so $`x_f`$ appears in some vertex sums of
$`e'`$ and not others; thus making $`e'`$ monochromatic forbids at most one
value of $`x_f`$. At most $`r`$ values in $`L(f)`$ are forbidden, so at least
one of the $`r + 1`$ choices in $`L(f)`$ succeeds, a contradiction.

**Lower bound.** Take a central edge $`e_0 = \{v_1, \dots, v_r\}`$, and at each
$`v_i`$ attach a pendant edge $`e_i`$ consisting of $`v_i`$ and $`r - 1`$ fresh
vertices. Give every edge the list $`\{1, \dots, r\}`$, assign offset $`0`$ to
each $`v_i`$, and assign offset $`i`$ to all $`r - 1`$ fresh vertices of
$`e_i`$. Whatever value $`i \in \{1, \dots, r\}`$ is assigned to $`x_{e_0}`$,
every vertex of $`e_i`$ receives offset sum $`i + x_{e_i}`$, making $`e_i`$
monochromatic regardless of $`x_{e_i}`$. $`\square`$

## Arbitrary real labels without positivity

In Theorem 1, positivity was used only to handle vertices of degree $`1`$; if
every vertex has degree at least $`2`$, the proof already works for arbitrary
real lists of size $`3`$ (even with arbitrary vertex offsets). When degree-$`1`$
vertices are present and negative labels are allowed, $`r = 3`$ and $`r \ge 4`$
separate.

### A four-uniform obstruction

Take four *variable edges* $`A, B, C, D`$ with lists $`\{0, 1, 2\}`$ on
$`A, B`$ and $`\{0, -1, -2\}`$ on $`C, D`$. Create one vertex for each of the
nine words

```math
A,\quad B,\quad C,\quad D,\quad AD,\quad BD,\quad BC,\quad ABC,\quad ACD.
```

Let each variable edge consist of the four words containing its letter (so each
variable edge has size $`4`$). For each of the nine words $`w`$, add a *test
edge* consisting of the vertex $`w`$ together with three fresh degree-$`1`$
vertices, and give every test edge the list $`\{1, 2, 3\}`$.

No edge is isolated. A test edge on word $`w`$ is monochromatic precisely when
the sum of the labels of the variable edges appearing in $`w`$ equals $`0`$
(since the three fresh vertices receive only the test edge's own label).
Avoiding monochromaticity on all nine test edges requires:

- $`x_A, x_B \in \{1, 2\}`$ and $`x_C, x_D \in \{-1, -2\}`$ (from the four
  singletons $`A, B, C, D`$).
- $`x_A + x_D \ne 0`$, $`x_B + x_D \ne 0`$, and $`x_B + x_C \ne 0`$, which
  forces $`x_A = x_B`$ and $`x_C = x_D`$ with $`|x_A| \ne |x_C|`$.
- If $`x_A = x_B = 1`$ and $`x_C = x_D = -2`$, then $`x_A + x_B + x_C = 0`$
  (word $`ABC`$ fails).
- If $`x_A = x_B = 2`$ and $`x_C = x_D = -1`$, then $`x_A + x_C + x_D = 0`$
  (word $`ACD`$ fails).

All $`3^4 = 81`$ labelings of $`A, B, C, D`$ fail. Adding $`r - 4`$ fresh
degree-$`1`$ vertices to every edge extends this counterexample to every
uniformity $`r \ge 4`$.

### Proof of Theorem 3

Let $`r \ge 3`$, give every edge a list of $`r`$ distinct arbitrary real
numbers, and suppose for contradiction that no weak weighting exists. Take an
inclusion-minimal failing family $`R \subseteq E`$ of tested edges. By Lemma 2,
the edges of $`R`$ are pairwise disjoint.

On each tested edge $`e \in R`$, subtract its own label $`x_e`$ from all vertex
sums in $`e`$; the test asks that the $`r`$ remaining sums are not all equal.
Let $`V_{\text{var}}`$ be the set of edges (variables) appearing in at least
one test of $`R`$. Because the edges of $`R`$ are pairwise disjoint and each
variable edge has size $`r`$, every variable $`f \in V_{\text{var}}`$ meets at
most $`r`$ edges of $`R`$. Moreover, $`f`$ must meet *exactly* $`r`$ edges of
$`R`$: if it met at most $`r - 1`$ of them, we could satisfy all other tests of
$`R`$ by minimality and pick $`x_f`$ last from its list of size $`r`$.

Consequently, each variable $`f \in V_{\text{var}}`$ meets every test edge
$`e \in R`$ that it touches in *exactly one vertex*. At each test $`e \in R`$,
partition the variables touching $`e`$ into groups according to which vertex of
$`e`$ they meet (empty groups have sum $`0`$). Call a test *simple* if it has
only one nonempty group; since $`r \ge 3`$, an empty group always exists, so a
simple test simply requires that its unique group's sum be nonzero.

**Step 1: Simple tests.** We claim that any family of simple tests—together
with at most one extra requirement that a nonempty group sum avoid a prescribed
real constant—can be satisfied from lists of size $`r`$, provided every
variable occurs in at most $`r`$ requirements in total. Indeed, delete any
duplicate singleton requirements (which impose the same condition
$`x_f \ne 0`$). In any subfamily of $`m`$ remaining requirements involving
$`n`$ variables, at most $`n + 1`$ requirements have size $`1`$ (at most one
singleton $`x_f \ne 0`$ per variable, plus at most the one extra requirement).
Counting variable occurrences gives

```math
2m \le rn + n + 1.
```

Since $`r \ge 3`$ and $`m, n`$ are integers,
$`2m \le (r + 1)n + 1 \le 2(r - 1)n + 1`$, so $`m \le (r - 1)n`$. By Hall's
theorem applied to $`r - 1`$ copies of each variable, we can assign to each
requirement a variable appearing in its sum so that each variable is assigned at
most $`r - 1`$ times. Because every coefficient in every requirement's linear
part is $`+1`$, the resulting monomial in the product of the linear parts cannot
cancel with any other term.
The Combinatorial Nullstellensatz [[3, Theorem 1.2]][ref] therefore yields
valid labels from lists of size $`r`$.

**Step 2: Separating the groups of a nonsimple test.** Consider the bipartite
incidence graph $`B`$ between the tests in $`R`$ and the variables in
$`V_{\text{var}}`$; it is connected by minimality of $`R`$. We claim that
deleting any nonsimple test $`T \in R`$ disconnects $`B`$ so that no remaining
connected component touches two distinct groups of $`T`$.

Suppose to the contrary that variables $`x`$ and $`y`$ from two different
groups of $`T`$ lie in the same component of $`B - T`$. Because $`r \ge 3`$,
there is a third group of $`T`$ (possibly empty) disjoint from the groups of
$`x`$ and $`y`$. Replace $`T`$ by the stronger requirement $`T'`$ that the sum
of $`y`$'s group differ from the sum of this third group. Notice that $`T'`$
retains $`y`$ and omits $`x`$. The modified system still has no solution. Let
$`R'`$ be an inclusion-minimal failing subfamily; since $`R \setminus \{T\}`$
is satisfiable, $`T' \in R'`$. Every variable used in $`R'`$ must still occur
in $`r`$ requirements of $`R'`$ (otherwise we could label it last). Starting
from $`y \in T'`$ and walking along the path in $`B - T`$ from $`y`$ to $`x`$,
every edge along the path is forced into $`R'`$ (since every variable in
$`B - T`$ has degree $`r`$ in $`B`$ and must keep all $`r`$ of its incident
tests to stay at degree $`r`$). This forces $`x`$ into $`R'`$, yet $`x`$ now
occurs in at most $`r - 1`$ requirements of $`R'`$ because $`T'`$ omits it—a
contradiction.

**Step 3: Finishing the proof.** If $`R`$ contains no nonsimple test, Step 1
immediately satisfies $`R`$. Otherwise, choose a nonsimple test $`T \in R`$ and
a connected component $`C`$ of $`B - T`$ of minimum order over all choices of
$`T`$ and $`C`$. Every test inside $`C`$ must be simple: if $`C`$ contained a
nonsimple test $`T_1`$, then by Step 2 deleting $`T_1`$ from $`B`$ would split
$`T_1`$'s neighbors into separate components, at least one of which avoids
$`T`$ and therefore lies strictly inside $`C`$, contradicting minimality of
$`C`$.

By minimality of $`R`$, satisfy all tests outside $`C \cup \{T\}`$, freezing
all variables outside $`C`$. By Step 2, $`C`$ meets only one group of $`T`$, so
the other groups of $`T`$ now have fixed sums. Pick one other group of $`T`$
and require the sum of $`C`$'s group to differ from that fixed sum; subtracting
any frozen contributions from outside $`C`$ turns this into one extra
requirement on the variables inside $`C`$, replacing the occurrence of $`T`$
for each variable it uses. Every variable inside $`C`$ now appears in at most
$`r`$ requirements (all simple tests in $`C`$ plus this one extra requirement),
so Step 1 satisfies $`C \cup \{T\}`$ without disturbing any frozen variables.
This contradicts the failure of $`R`$ and proves Theorem 3. $`\square`$

## References

1. Patrick Bennett, Andrzej Dudek, Alan Frieze, and Laars Helenius,
   "[Weak and strong versions of the 1-2-3 conjecture for uniform
   hypergraphs][bdfh]," *The Electronic Journal of Combinatorics* **23**(2)
   (2016), Paper #P2.46. Numbering follows the arXiv version.
2. Hehui Wu and Ningyuan Yang, "Proof of the weighted permanent conjecture,"
   preprint (2026), [arXiv:2612.29378](https://arxiv.org/abs/2612.29378).
3. Noga Alon, "[Combinatorial Nullstellensatz][alon],"
   *Combinatorics, Probability and Computing* **8**(1–2) (1999), 7–29.
4. Maciej Kalkowski, Michał Karoński, and Florian Pfender,
   "[The 1-2-3 conjecture for hypergraphs][kkp],"
   *Journal of Graph Theory* **85** (2017), 706–715. Numbering follows the
   arXiv version.
5. Cinna Davis, "[A logarithmic period for the Saxton–Yu permanent
   conjecture][davis]," online manuscript, written argument by OpenAI Codex
   (2026).

[ref]: #references
[bdfh]: https://arxiv.org/pdf/1511.04569v2#page=3
[alon]: https://web.math.princeton.edu/~nalon/PDFS/null2.pdf#page=2
[kkp]: https://arxiv.org/pdf/1308.0611#page=10
[davis]: https://itsdavis.com/solved-conjectures/results/saxton-yu/proof/

## Lean formalization

**Status:** Complete (verified end-to-end with no `sorry`).

[`lean/WeakWeighting.lean`](../../lean/WeakWeighting.lean) proves Theorem 1
(`weak_list123`), Theorem 2 (`weak_offsets`), Theorem 3 (`weak_signed`), and
Lemma 2 (`minimal_failing_disjoint`), together with the three constructions
that show the list sizes are sharp: the twin $`6`$-cycle
(`weak_list123_sharp`), the star (`weak_offsets_sharp`), and the four-uniform
gadget (`weak_signed_sharp`). It uses the affine forms lemma from
[`lean/Antimagic.lean`](../../lean/Antimagic.lean), the permanent theorem in
[`lean/Saxton`](../../lean/Saxton), and the reductions in
[`lean/Hypergraph123.lean`](../../lean/Hypergraph123.lean).

```lean
/-- Theorem 1. -/
theorem weak_list123 (hr : 2 ≤ r) (uniform : ∀ e ∈ H.edgeSet, e.ncard = r)
    (notIsolated : ∀ e ∈ H.edgeSet, ∃ f, e ≠ f ∧ H.EAdj e f)
    (L : H.edgeSet → Finset ℝ) (length : ∀ e, 2 < #(L e))
    (pos : ∀ e, ∀ t ∈ L e, 0 < t) :
    ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧
      ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, color H x u ≠ color H x v

/-- Theorem 2, upper bound. -/
theorem weak_offsets (hr : 2 ≤ r) (uniform : ∀ e ∈ H.edgeSet, e.ncard = r)
    (notIsolated : ∀ e ∈ H.edgeSet, ∃ f, e ≠ f ∧ H.EAdj e f) (b : α → ℝ)
    (L : H.edgeSet → Finset ℝ) (length : ∀ e, r < #(L e)) :
    ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧
      ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, b u + color H x u ≠ b v + color H x v

/-- Theorem 3, upper bound. -/
theorem weak_signed (hr : 3 ≤ r) (uniform : ∀ e ∈ H.edgeSet, e.ncard = r)
    (notIsolated : ∀ e ∈ H.edgeSet, ∃ f, e ≠ f ∧ H.EAdj e f)
    (L : H.edgeSet → Finset ℝ) (length : ∀ e, r ≤ #(L e)) :
    ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧
      ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, color H x u ≠ color H x v
```
