# Two weights on hypergraphs

- [Overview](#overview)
- [Two weights without twins](#two-weights-without-twins)
- [Two weights with small intersections](#two-weights-with-small-intersections)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation. Numbers in brackets refer to the [references](references.md).

In a *weak weighting* the edges get labels so that every edge contains two
vertices with different sums, where the sum at a vertex adds the labels of the
edges containing it. Two vertices are *twins* if they belong to exactly the
same edges.

The closest hypergraph question is [two weights without twins][two]. On
sufficiently large uniform edges, does excluding vertices with identical
incidences let us drop the third weight from the palette $`\{1,2,3\}`$? There
is now a [proposed proof][full] of this conjecture of Kalkowski, Karoński and
Pfender. Below are shorter arguments for bounded degrees and [small
intersections][small], including an explicit bound for linear hypergraphs.

The next question I'd try is the [list version][versions]. Can each edge have
an arbitrary pair of positive real numbers? We can handle polynomially bounded
degrees, or lists drawn from a fixed finite positive palette with no degree
bound.

**Builds on** [Theorem 1](hypergraphs.md#weak-weightings) at vertices of
degree one.

## Two weights without twins

**[Conjecture 12][kkp12]** (Kalkowski, Karoński and Pfender [4]).
For all sufficiently large $`r`$, every twin-free $`r`$-uniform hypergraph
has a weak weighting with labels in $`\{1,2\}`$.

The [proposed proof][full] treats arbitrary degrees and intersections.
Here we develop the rank and probability estimates on two special cases.

The six-cycle example depends on twins. The simplest place to test what
replaces it is where all vertices have degree two. Make one graph vertex
per hyperedge and one graph edge per original vertex, joining its two
incident hyperedges. The result is a simple $`r`$-regular graph, since
parallel edges would be twins in the original hypergraph.

The label of a graph vertex adds the same amount to every sum in its
hyperedge. Hence **every open neighborhood must contain both colors**.
These neighborhoods, counted with multiplicities, form an $`r`$-uniform
$`r`$-regular hypergraph. This is the setting of Thomassen's theorem for
$`r\ge4`$ discussed in [4].

### A bound from the rank of an incidence matrix

Suppose the maximum vertex degree is $`d\ge2`$. Let $`K`$ be the smallest
nonnegative integer with

```math
\sum_{j=0}^{d-1}\binom{K}{j}\ge r.
```

**Claim.** Even arbitrary two-element real lists suffice if

```math
2^K\ge \mathrm e \bigl(1+r^2(d-1)^2\bigr).
```

For example, $`r=200`$ and $`d=3`$ give $`K=20`$, and
$`2^{20}>\mathrm e\cdot160001`$.

*Proof.* For each edge $`e`$, take the incidence matrix with rows indexed
by $`v\in e`$ and columns by $`f\ne e`$. Its rows are distinct since there
are no twins. Subtract the first row from all rows, and let $`k`$ be the
real rank of the result. Pick $`k`$ columns that span the column space.
The original rows remain distinct on those columns. If two agreed there,
the corresponding difference would vanish on every column. Each original
row has at most $`d-1`$ ones, so $`k\ge K`$.

Choose all labels independently and uniformly from their lists. Condition
on all choices except the $`k`$ selected ones. A monochromatic edge would
give a linear system of rank $`k`$ in those $`k`$ labels. There is at most
one solution, so the probability is at most $`2^{-K}`$.

The event uses at most $`r(d-1)`$ labels, because its own label cancels.
Each label occurs in at most that many events. Joining events that share
a variable gives a dependency graph of maximum degree at most
$`r^2(d-1)^2`$. Apply the symmetric Lovász local lemma [9]. $`\square`$

### Using fewer vertices in a test

Here is a stronger asymptotic bound. Put $`K=\lceil3\log_2 r\rceil`$.
For a twin-free hypergraph, arbitrary two-element real lists suffice if

```math
d-1\le\frac{r}{20K^2}.
```

For each edge $`e`$ we will test equality only on a subset $`U_e`$.
Let $`W_e`$ be the labels on which this test depends, those whose edges
meet a proper nonempty part of $`U_e`$. Write $`B(e)`$ for the event
that all sums on $`U_e`$ agree. We also choose at most $`K`$ labels in
$`W_e`$ to leave undecided. Whatever the other labels, the probability of
$`B(e)`$ is at most $`q_e/2`$ for the bounds below.

- If the rank of the difference matrix is at least $`K`$, use all of
  $`e`$. Leave $`K`$ independent columns undecided and put $`q_e=2r^{-3}`$.
- Otherwise, whenever a column has between one and $`r/(2K)`$ ones on
  the current rows, delete those rows. This lowers the rank of the
  differences, since the new differences vanish on that column and some
  previous difference did not. Thus fewer than $`K`$ steps leave a set
  $`U_e`$ of more than $`r/2`$ vertices. If the remaining rank is $`k`$,
  then $`2^k\ge|U_e|`$ by distinctness on the pivot columns. Leave those
  $`k`$ labels undecided and put $`q_e=4/r`$.

For a fixed $`f`$, at most $`r(d-1)`$ tests of the first kind use it.
Each test of the second kind using $`f`$ accounts for at least $`r/(2K)`$
incidences on $`f`$, so there are at most $`2K(d-1)`$ of them. Hence

```math
\rho=\max_f \sum_{e:\, f\in W_e} q_e
  \le (d-1)(2/r^2+8K/r) \le 1/(2K).
```

We claim that given avoidance of any set $`S`$ of other tests, the
conditional probability of $`B(e)`$ is at most $`q_e`$. Induct on
$`|S|`$. First omit all tests using an undecided label of $`e`$. Under
this weaker conditioning these labels remain independent and fair, so the
bound is $`q_e/2`$. If anything was omitted, induction and a union bound
show that the probability of any omitted bad event under this conditioning
is at most $`K\rho\le1/2`$. Reinstating the tests therefore costs at most
a factor of two. The same induction gives positive probability of
avoiding $`S`$, by adding one member at a time. $`\square`$

For example, this handles unbounded vertex degrees as $`r`$ grows. With
the original palette we can drop any degree bound if the intersections
are small enough.

## Two weights with small intersections

**Claim.** For all sufficiently large $`r`$, a twin-free $`r`$-uniform
hypergraph has a weak weighting from $`\{1,2\}`$ if distinct edges meet in
at most

```math
c=1+\frac{r-2}{4096}
```

vertices. There is no maximum degree assumption. For *linear* hypergraphs,
where two edges meet in at most one vertex, $`r\ge256`$ suffices.

**Idea.** An edge whose vertices have high degree can depend on many
labels that also occur in tests at low-degree vertices. We leave some
labels undecided at each of several vertices. Once the other labels are
fixed, the remaining low-degree tests act on the reserved labels one at
a time. Either there are enough free choices to make a tie unlikely, or
many low-degree tests are each one change away from a tie. We bound the
second probability by induction.

### Which edges can be monochromatic?

Choose all labels independently and uniformly from $`\{1,2\}`$. Keep as
*candidates* only edges $`e`$ where the minimum degree is at least two and the
maximum degree is at most twice the minimum. A vertex of degree one was
handled in [Theorem 1](hypergraphs.md#weak-weightings). The other restriction
follows from $`\deg(v)\le s(v)\le2\deg(v)`$.

Put $`t_e=\min_{v\in e}\deg(v)-1`$. Use the same notation $`U_e`$, $`W_e`$
and $`B(e)`$ as above, with two choices of tests.

- For $`t_e\le r^{1/4}`$, use the preceding construction with its bounds
  $`q_e`$ and at most $`K=\lceil3\log_2 r\rceil`$ reserved labels.
- For $`t_e>r^{1/4}`$, take $`U_e=e`$ and set $`q_e=r^{-3}t_e^{-2}`$.

Call these candidates small and large, respectively. For every $`v\in e`$
we have $`t_e\le\deg(v)-1\le 3t_e`$. Consequently

```math
|W_e|\le3rt_e,\qquad
\sum_{g:\, f\in W_g}\frac{1}{t_g}\le 3r.
```

Indeed, at a vertex of $`f`$ of degree $`D+1`$ there are at most $`D`$
terms, each at most $`3/D`$ when $`D>0`$. Thus at most $`3ru`$ tests
with $`t_g\le u`$ use $`f`$. In the preceding estimate for $`\rho`$ we
can use $`3r^{1/4}`$ in place of $`d-1`$ for the small candidates, since
any vertex on such an edge has at most that many other incident edges.
Adding the large candidates gives

```math
\rho=\max_f\sum_{g:\,f\in W_g} q_g
\le 3r^{1/4}(2/r^2+8K/r)+3r^{-2}
=O(r^{-3/4}\log r).
```

### Reserving labels for a large candidate

Fix a large candidate $`e`$ and put $`t=t_e`$. We can choose $`M=512`$
vertices of $`e`$ each with at least $`t/2`$ labels other than $`e`$ that
touch none of the other chosen vertices. Take $`2M`$ vertices uniformly
without replacement. Given that $`v`$ was chosen, any other edge through
it meets another chosen vertex with probability at most

```math
\frac{(2M-1)(c-1)}{r-1}<\frac14.
```

By Markov's inequality the expected number of chosen vertices losing more
than half their labels is less than $`M`$. Keep $`M`$ of the others.

Set $`h=\lfloor t^{1/16}\rfloor`$ and $`L(t)=t^{1/8}/(3r)`$. We want
to reserve $`h`$ labels at each of the $`M`$ vertices. They must stay
separate even when we recurse on candidates $`g`$ with $`t_g\le L(t)`$.
Define sets of labels recursively by

```math
B_t(f)=\{f\}\cup
   \bigcup_{g:\, f\in W_g,\ t_g\le L(t)} D_g,
\qquad D_g=\bigcup_{j\in W_g} B_{t_g}(j).
```

This is well defined since $`L(t)<t`$. Both $`|B_t(f)|`$ and the number
of $`f`$ for which $`B_t(f)`$ contains a specified label are at most
$`t^{1/3}`$. To see this, put $`L=L(t)`$. For $`L<1`$ the sets are
singletons. Otherwise, in either direction the inductive bound is

```math
1+(3rL)^2 L^{1/3}\le1+t^{7/24}\le t^{1/3},
```

since $`t\ge(3r)^8`$. Going forward we choose $`g`$, then $`j`$, then a
member of $`B_{t_g}(j)`$. Going backward from a label, first find the
$`j`$ whose $`B_{\lfloor L\rfloor}(j)`$ contains it, then choose $`g`$
and $`f`$. Here we used that $`B_t(j)`$ grows with $`t`$.

Reserve the labels so that their $`B_t(f)`$ are pairwise disjoint.
For $`L<1`$ just choose distinct labels, since $`h\le\lceil t/2\rceil`$.
Otherwise each previous choice rules out at most $`t^{2/3}`$ labels.
Greedy selection works since $`Mh t^{2/3}\le rt^{19/24}<t/2`$.

### The conditional bound

For a set $`S`$ of candidates, let $`\Pr_S`$ denote conditioning on the
avoidance of all $`B(g)`$ for $`g\in S`$. A *target* $`A_e`$ is $`B(e)`$
or the same test performed after flipping one specified label, exchanging
one and two. We claim the conditioning event has positive probability
and, whenever the sets $`D_e`$ for $`e\in T`$ are pairwise disjoint,

```math
\Pr_S\left(\bigcap_{e\in T} A_e\right)\le \prod_{e\in T}q_e.
```

Induct first on $`|S|`$, then on $`\sum_{e\in T}t_e`$. Positivity follows
by adding one member to a smaller $`S`$ and using the singleton bound
there. Empty $`T`$ is immediate.

Take $`e\in T`$. Put $`Q=\prod_{g\in T\setminus\{e\}}q_g`$. The other
targets use none of the reserved labels of $`e`$. If $`e`$ is small,
omit all constraints in $`S`$ using those labels as in the preceding
section. The reserved labels remain fair, even with one flipped. The
probability of the intersection is at most $`Qq_e/2`$ under the weaker
conditioning by induction on the other targets. Returning to $`S`$ costs
at most a factor of two since $`K\rho=o(1)`$.

If $`e`$ is large, put $`t=t_e`$, $`L=L(t)`$. From $`S`$ temporarily remove
every $`g`$ with $`t_g>L`$ whose $`W_g`$ contains a reserved label. Write
$`S'`$ for what remains. If we removed anything, induction for $`S'`$
bounds the probability of any removed bad event by the sum of their
$`q_g`$. This is uniformly $`o(1)`$.

- If $`L\le r^{1/4}`$, use $`Mh\rho`$, since
  $`h\le\sqrt{3}\,r^{5/8}`$.
- If $`L>r^{1/4}`$, only large candidates were removed. Use
  $`Mh\,r^{-3}(3r/L)\le9M/r`$ by the weighted estimate.

Thus returning to $`S`$ again costs at most a factor of two. We bound
the probability under $`\Pr_{S'}`$ in two cases.

**Enough free labels.** Reveal all unreserved labels. Each remaining
constraint involves at most one reserved label, by disjointness of the
$`B_t(f)`$. Hence under $`\Pr_{S'}`$ the reserved labels are conditionally
independent, each forced or fair. The other targets are already determined.

If every chosen vertex has at least $`h/2`$ fair labels, the maximum
point probability of its sum is at most $`2t^{-1/32}`$. Indeed, the
largest atom of a fair binomial on $`n\ge1`$ trials is at most
$`1/\sqrt n`$, and $`h\ge t^{1/16}/2`$. The chosen sums are conditionally
independent. After fixing the first, all the rest must match. By induction
on the other targets this case contributes at most

```math
Q(2t^{-1/32})^{511}=o(Qq_e),
```

since $`r^3 t^2\le t^{14}`$ and $`511/32>14`$.

**Many forced labels.** Otherwise one vertex has at least $`h/2`$ forced
labels. Each such $`f`$ has a witness $`g\in S'`$ whose test would fail
if $`f`$ took the other value. Thus the corresponding flipped target
holds, $`t_g\le L`$, and $`D_g\subseteq B_t(f)`$. For distinct reserved
labels these witnesses have disjoint $`D_g`$, also disjoint from the sets
of the other targets. We may replace $`e`$ in the induction by these
witnesses since $`hL<t`$.

For each forced label the sum of $`q_g`$ over possible witnesses is at
most $`\rho`$. A union bound over the vertex, the subset of labels and
the witnesses costs at most

```math
Q M 2^h \rho^{h/2}=o(Qq_e).
```

Indeed $`h`$ grows as $`t^{1/16}`$, $`4\rho`$ tends to zero and
$`1/q_e\le t^{14}`$. All estimates are uniform in the hypergraph.
Adding the two bounds and restoring the removed constraints proves the
induction. Taking $`S`$ to be all candidates proves the claim for large
$`r`$. $`\square`$

### Explicit bounds for linear hypergraphs

When $`r\ge256`$ we can instead treat every candidate as large. Use
$`M=\lceil20\log_2 r\rceil`$, $`h=\lfloor t^{1/8}\rfloor`$ and
$`q_e=r^{-5}t^{-2}`$. The same proof works even with twins if there is
no isolated edge and distinct edges intersect in at most
$`1+(r-2)/(8M)`$ vertices. Indeed, for linear hypergraphs all $`r`$
vertices already have separate labels, and otherwise the intersection
bound permits the same sample of $`2M`$ vertices.

Here $`\rho\le3r^{-4}`$ and the cost of omitted events in probability is
at most $`Mh\,r^{-5}(3r/L)\le9/r^2`$. With enough free labels the point
probability at a vertex is bounded by

```math
\min(1/2,2t^{-1/16})\le 2^{-1/2}t^{-1/64}.
```

Raising this to $`M-1`$ gives at most $`q_e/4`$. The forced-label case
costs at most $`Qr(12r^{-4})^{h/2}\le Qq_e/4`$. For the last step a
witness requires $`L\ge1`$, hence $`h\ge3r`$. Now
$`t^2<(h+1)^{16}\le 2^{8h}\le r^h`$ and $`4r^6\le r^{h/2}`$.

### Beyond small intersections

The [full argument][full] uses the following dichotomy. If a pair of
vertices shares a large fraction of its incident edges but differs on
many others, we have enough variables to forbid a whole interval of
differences between the two sums. Each label participates in few such
pairs. After removing the edges settled by those pairs, we can test
either a set of vertices with many private labels or a large group of
similar incidence rows.

The proof alternates between the two kinds of tests, settling them in
order of increasing size. Rounding controls how many labels can still
change each difference. It also gives [two list versions][versions].
The case of completely unrestricted positive pairs and unbounded
degrees remains a question.

[two]: #two-weights-without-twins
[full]: ../two-weights-without-twins.md
[versions]: ../two-weights-without-twins.md#two-element-lists
[small]: #two-weights-with-small-intersections
[kkp12]: https://arxiv.org/pdf/1308.0611#page=11
