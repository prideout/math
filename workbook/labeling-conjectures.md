# Attack Plan: Tree Labeling Conjectures

- [Where to start](#where-to-start)
- [Variants and status](#variants-and-status)
- [Rosa's hierarchy](#rosas-hierarchy)
- [A range of three halves](#a-range-of-three-halves)
- [Completing to a graceful tree](#completing-to-a-graceful-tree)
- [A barrier for bipartite labelings](#a-barrier-for-bipartite-labelings)
- [Every tree comes close to the barrier](#every-tree-comes-close-to-the-barrier)
- [Zero at a chosen vertex](#zero-at-a-chosen-vertex)
- [Repeated vertex labels](#repeated-vertex-labels)
- [Gracious labelings](#gracious-labelings)
- [Adjacent conjectures](#adjacent-conjectures)
- [An equivalent form](#an-equivalent-form)
- [The asymptotic claims](#the-asymptotic-claims)
- [Open questions](#open-questions)
- [Next milestones](#next-milestones)
- [Reproducing the checks](#reproducing-the-checks)
- [References](#references)

## Where to start

Let $`T`$ be a tree with $`m`$ edges, and label its vertices by distinct
integers from $`0`$ to $`N`$. The *length* of an edge is the absolute difference
of its two labels. If all $`m`$ lengths are distinct, this is a *range-relaxed*
labeling with range $`N`$. If also $`N = m`$, it is *graceful*, and the lengths
are exactly $`1, \ldots, m`$.

**Graceful Tree Conjecture** (Rosa, 1967 [17]). *Every tree has a graceful
labeling.*

This entry is mostly about the relaxations, where short arguments still make
progress, and about the [neighboring conjectures](#adjacent-conjectures) on
other labelings of trees. The main points are:

1. A range of $`\lfloor (3m-1)/2 \rfloor`$ always suffices. This is a
   [greedy argument of Toosi](#a-range-of-three-halves) from December 2026,
   which answers a question of Van Bussel from 2002. A later preprint [40]
   gives a range below $`7m/5`$ for $`m\ge3`$.
2. The same labeling always extends to a graceful tree without enlarging the
   range ([Theorem 2](#completing-to-a-graceful-tree)). So every tree with
   $`m`$ edges is a subtree of a graceful tree with at most
   $`\lfloor (3m-1)/2 \rfloor`$ edges. This answers a question of Okechukwu [6].
3. Labelings of this kind keep the two sides of the tree apart, and those
   cannot get below $`7m/6`$ in general
   ([Theorem 3](#a-barrier-for-bipartite-labelings)). The trees behind this
   barrier are comets, and we find the
   [exact smallest range](#the-exact-range-for-comets) for each of them.
4. For large trees, $`7/6`$ is the right constant. Every tree with $`m`$ edges
   has a bipartite labeling with range $`7m/6 + o(m)`$, and one with labels
   $`0, \ldots, m`$ and $`5m/6 - o(m)`$ distinct lengths
   ([Theorem 8](#every-tree-comes-close-to-the-barrier)). The proof is new and
   needs an independent check.
5. On trees of diameter at most five, or with at most 16 vertices, one
   extra label is always enough to put $`0`$ at [any chosen
   vertex](#zero-at-a-chosen-vertex).
6. Two copies of $`K_4`$ joined by an edge answer another question of Van
   Bussel [in the negative](#repeated-vertex-labels).
7. Every tree is also conjectured to have a
   [*gracious* labeling](#gracious-labelings), which is stronger than a graceful
   one. The barrier in point 3 does not apply to these labelings, and point 5
   still holds for them on trees with at most 14 vertices.
8. For large graphs, gracious labelings waste only $`o(m)`$ labels
   ([Theorem 12](#an-asymptotic-theorem)). This holds for all trees, and also
   for many graphs with cycles, such as bipartite planar graphs without vertices
   of very high degree. The proof is in [Note 0014][n14]. It is new and needs an
   independent check.
9. Three preprints current in December 2026 claim that every sufficiently
   large tree is graceful. A fourth gives a numerical cutoff. These claims
   would answer a second question of Van Bussel on [vertex-relaxed
   labelings](#the-asymptotic-claims). A [direct construction using paths
   and repeated subtrees](vertex-relaxed-graceful.md) gives improved bounds
   in several regimes.
10. For the original conjecture, try [inserting leaves in a graceful
    order](graceful-gaps.md). We reduce the problem to certain leaves near
    the ends of diameters and prove insertion at every vertex of every
    tree on Van Bussel's list of exceptions to 0-rotatability. We can
    [attach a path with leaves](graceful-caterpillars.md) at any vertex
    of a tree of diameter at most five or of any tree on that list.
    We [determine exactly](graceful-rotations.md) which vertices can
    receive 0 throughout the list. On a [double broom with centers
    at least three edges apart](graceful-double-brooms.md), every
    vertex can receive 0. A [walk on a grid](graceful-center-walks.md)
    handles [two mixed centers](graceful-diameter-five.md).
    Together the [mixed](graceful-mixed-centers.md) and
    [pure](graceful-pure-centers.md) cases give the classification
    of 0-rotatability through diameter five.
    Two grid walks put 0 at the center of a class of
    [complete trees of diameter six](graceful-diameter-six.md).
    We can [allow any odd number of grandchildren][balanced]
    at a center of degree at least three in a complete tree,
    using [binary row reduction](graceful-even-centers.md)
    for large even degrees and [short tables](graceful-small-centers.md)
    for degrees three and four. A
    [two-pass construction](graceful-early-leaves.md) allows
    earlier leaves in some groups with odd numbers of members.
    We can [stop early](graceful-one-group.md) and [use either
    end](graceful-two-groups.md) to cover all groups having
    [odd active sizes](graceful-odd-active.md) in this setting.
    Skolem and Langford sequences help with [even active
    sizes](graceful-even-active.md), including zero. Either
    result permits arbitrary [groups with no active
    members](graceful-inactive-groups.md). We can also mix
    both parities of positive active sizes if the active members
    in groups of odd active size all have even child counts.
    The proof handles [uniform marks](graceful-unmarked.md)
    and [mixed pairs](graceful-mixed-pairs.md) separately.
    On a general graceful tree, two
    exact criteria for alternating extensions tell us when we can
    [restore a path ending in leaves](graceful-brooms.md) and when
    we can also [give its last parent 0](graceful-terminal-zero.md).
    With the old labels fixed,
    [restoring leaves at prescribed parents](graceful-leaf-extensions.md)
    has a linear time test for two parents and is NP-complete in general.
    [Combinatorial Nullstellensatz](graceful-nullstellensatz.md) gives
    sharp list bounds. A [single gap](graceful-mixed-gaps.md) can also
    accommodate several parents and still allow another insertion.
    With [one leaf per parent](graceful-distinct-parents.md) we
    have a sum test and a [classification of the next
    cuts](graceful-consecutive-parents.md) for consecutive groups.
    For three parents we use [dimers](graceful-dimers.md) or
    [ladders](graceful-ladders.md) according to their directions.
    An [entropy argument](graceful-entropy.md) bounds the number
    of completions for prescribed counts. See [polynomial
    methods](graceful-polynomial-methods.md) for the obstacle to
    carrying this result over to the full tree. For [a group of
    stars](graceful-star-groups.md) in a gap of threshold $`k\ge2`$,
    $`9(k-1)`$ extra leaves at the root suffice regardless of the
    sizes and number of stars. By [moving whole
    branches](graceful-branch-transfer.md) we can insert some
    trees of unbounded height without any extra leaves.

Peng and Wu [31] have an earlier and weaker form of the barrier in point 3, with
$`25m/24`$. We have not found points 2, 4, 6 and 8, the constant $`7/6`$, or
the exact range for comets in the literature, but the search was not exhaustive,
and the area is moving fast. The next step is to have the proofs of Theorems 8
and 12 checked. After that, we would try what is left of
[Question A](#open-questions): is the excess at most $`m/6 + O(1)`$, and is
there a bound that is explicit for every $`m`$?

The [graceful sliding conjecture](graceful-sliding.md) fails on 53
vertices. See [the research overview](graceful-tree-conjecture.md) for
what transfers to the Graceful Tree Conjecture, which recent preprints
help, and where a proof still has to preserve the shape of a given tree.

## Variants and status

Each variant gives up one of the requirements. The bounds are for every tree
with $`m`$ edges. We checked the proof in [5], but [7], [9] and [31] are recent
preprints that we did not check.

| Variant | What is relaxed | Best bound for all $`m`$ | Large $`m`$ |
| :--- | :--- | :--- | :--- |
| Range-relaxed | Labels up to $`N \ge m`$ | $`N < 7m/5`$ for $`m\ge3`$ [40] | $`N \le m + o(m)`$ [7], [31] |
| Edge-relaxed | Lengths may repeat | At least $`5m/7`$ lengths [8] | $`(1 - o(1))\,m`$ lengths [2] |
| Vertex-relaxed | Labels may repeat | At least $`\max(a,b)+\lfloor(d+1)/2\rfloor`$ labels [proof][vr] | |
| Supertree | $`T`$ is part of a graceful tree | $`\lfloor (3m-1)/2 \rfloor`$ edges, Theorem 2 | $`m + o(m)`$ edges [9] |
| Range-relaxed, gracious | Labels up to $`N \ge m`$ | $`N < 7m/5`$ for $`m\ge3`$ [40] | $`N \le m + o(m)`$, Theorem 12 |

Two variants ask for more than a graceful labeling:

- A *bipartite* labeling is one in which every label on one side of the
  bipartition is smaller than every label on the other side. A graceful one is
  an *$`\alpha`$-labeling*. Not every tree has one. Theorem 8 says how close a
  large tree can come in general.
- A tree is *0-rotatable* if every vertex has label $`0`$ in some graceful
  labeling. Not every tree is.

Here $`a,b`$ are the bipartition sizes and $`d`$ is the diameter. The range
bound in [40] also separates the sides. Its preprint reports a complete Lean
verification, which we did not rebuild.

The following table records the status on January 1, 2027.

| Result | Status |
| :--- | :--- |
| True for at most 35 vertices, by computer (Fang [3]) | Preprint, 2010 |
| True for at most 39 vertices (Fang, cited in [4]) | Unpublished |
| Range $`(1+\varepsilon)m`$ for large trees of maximum degree at most $`\eta m / \log m`$ (Adamaszek, Allen, Grosu, Hladký [10]) | Published |
| At least $`(1-\varepsilon)m`$ lengths for all large trees (Letzter, Pokrovskiy, Williams [2]) | Published |
| All but an exponentially small proportion of trees are 0-rotatable (Dumas [11]) | Preprint, with a Lean proof |
| At most $`10^{-1500}m`$ vertices that are not leaves is enough (Liu [12]) | Preprint, with a Lean proof |
| Range $`m + O(m^{5/6} \sqrt{\log m})`$ for all trees (Toosi [7]) | Preprint |
| Range $`m + o(m)`$ for all trees, with $`0`$ at any chosen vertex (Peng, Wu [31]) | Preprint |
| All sufficiently large trees (Younso [13]) | Preprint, "no human verification" |
| All sufficiently large trees (Folz [30]) | Preprint, with a Lean proof |
| All sufficiently large trees (Gnang [28], v4) | Preprint, reports a Lean proof |
| At most $`c \sqrt{m}`$ leaves is enough for an $`\alpha`$-labeling (Folz [30]) | Preprint, with a Lean proof |
| All trees on at least $`10^{550000}`$ vertices (Long [41]) | Preprint, conditional on the cited constructions |

The last nine rows describe December 2026 preprints or revisions, many
with substantial AI assistance. We have not checked their proofs or
rebuilt the Lean proofs. For [30], we only read the Lean statement and searched
the source for `sorry` and for added axioms, and found none. Nothing below
depends on these preprints, except where we say so.

We also searched two large collections of AI-assisted proofs. The catalogue of
the `openai/math` repository [34] has nothing on labelings of trees, as of its
update of December 19, 2026. Cinna Davis's repository [35] has an open issue on
the graceful tree conjecture, whose last entry, from December 14, reports no new
theorem.

## Rosa's hierarchy

Rosa [17] introduced four labelings of a graph with $`m`$ edges, as tools to
decompose complete graphs. In each of them, the vertices have distinct labels.
"Graceful" is a later name for the second one.

| Labeling | Labels | Edges | Does every tree have one? |
| :--- | :--- | :--- | :--- |
| $`\alpha`$ | $`0, \ldots, m`$ | Lengths $`1, \ldots, m`$, and the labeling is bipartite | No |
| $`\beta`$ (graceful) | $`0, \ldots, m`$ | Lengths $`1, \ldots, m`$ | Open |
| $`\sigma`$ | $`0, \ldots, 2m`$ | Lengths $`1, \ldots, m`$ | Open |
| $`\rho`$ | $`0, \ldots, 2m`$ | For each $`i \le m`$, one edge of length $`i`$ or $`2m + 1 - i`$ | Yes, for large $`m`$ [21] |

Each labeling in the table is also one of the kind below it.

- **$`\alpha`$ is too strong.** The smallest tree without an
  $`\alpha`$-labeling is the star with three edges, each subdivided once. The
  column "Excess 0" in the [table below](#a-barrier-for-bipartite-labelings)
  counts the trees that have one.
- **$`\rho`$ is what decompositions need.** A graph with $`m`$ edges has a
  $`\rho`$-labeling if and only if the rotations of one copy decompose
  $`K_{2m+1}`$ [17]. Ringel conjectured in 1963 that every tree with $`m`$ edges
  decomposes $`K_{2m+1}`$, and Kotzig that rotations are enough. Montgomery,
  Pokrovskiy and Sudakov [21, Theorem 2.1] proved both for large $`m`$. So this
  motivation for the graceful tree conjecture is mostly settled, but the
  conjecture itself is not.
- **$`\sigma`$ is another relaxation of the range.** It keeps the lengths
  $`1, \ldots, m`$ and allows larger labels. A range-relaxed labeling may skip
  lengths as well. If it has range $`N`$, then its rotations are $`2N + 1`$
  copies of $`T`$ in $`K_{2N+1}`$ without common edges.

## A range of three halves

Van Bussel [1, Theorem 1] labeled a tree level by level and got a range of
$`2m - \mathrm{diam}(T)`$. He asked if $`(2 - \varepsilon)m`$ is possible for a
fixed $`\varepsilon > 0`$. Toosi [5] gives $`\varepsilon = 1/2`$ with a greedy
procedure. For lobsters, Barrientos and Krop [32] already had
$`(3m - \mathrm{diam}(T))/2`$. We checked the proof in [5], and record it in a
form that also controls where the two extreme labels go.

**Theorem 1** (Toosi). *Let $`uv`$ be an edge of a tree $`T`$ with $`m`$ edges,
and let $`a`$ be the number of vertices on the same side of the bipartition as
$`u`$. Then $`T`$ has a bipartite range-relaxed labeling $`f`$ with
$`f(u) = 0`$ and $`f(v) = M`$, where $`M \le m + a - 1`$ is the largest label.*

If $`u`$ is on the smaller side, then $`2a \le m + 1`$, which gives
$`M \le \lfloor (3m-1)/2 \rfloor`$.

*Proof.* Let $`A`$ be the side of $`u`$, and $`B`$ the other side, with
$`b = m + 1 - a`$ vertices. Root $`T`$ at $`u`$, and visit the vertices of
$`B`$ in breadth-first order $`v_1 = v, v_2, \ldots, v_b`$. Number the vertices
of $`A`$ by $`0, 1, \ldots, a - 1`$ in the order in which they appear, so that
$`u`$ gets $`0`$, and the children of $`v_i`$ get the next free numbers when
$`v_i`$ is visited. Write $`x(c)`$ for the number of $`c \in A`$, and $`p_i`$
for the number of the parent of $`v_i`$. Then
$`p_1 \le p_2 \le \cdots \le p_b`$.

Now choose integers $`0 = y_1 < y_2 < \cdots < y_b`$. An edge from $`c \in A`$
to $`v_i`$ has the *sum* $`x(c) + y_i`$. When $`v_i`$ is visited, try the values
$`y_{i-1} + 1, y_{i-1} + 2, \ldots`$ in turn, and let $`y_i`$ be the first value
$`y`$ for which $`p_i + y`$ is not yet the sum of an edge.

*All sums are distinct.* The parent edge of $`v_i`$ gets a new sum by the choice
of $`y_i`$. A child $`c`$ of $`v_i`$ has a larger number than every vertex of
$`A`$ seen before, and $`y_i > y_j`$ for $`j < i`$. So $`x(c) + y_i`$ is larger
than all the earlier sums.

*Few values are rejected.* From one trial to the next, $`y`$ grows by one and
$`p_i`$ does not decrease, so the sums that are tried are strictly increasing.
The sum of a parent edge was itself tried, so no later trial can hit it. Hence
each rejection hits the sum of an edge from some $`v_j`$ to a child, and
different rejections hit different edges. There are $`a - 1`$ such edges, so
$`y_b \le (b - 1) + (a - 1)`$.

Let $`M = a + y_b \le m + a - 1`$. Label $`c \in A`$ by $`x(c)`$, and $`v_i`$ by
$`M - y_i \ge a`$. The labels are distinct, and the edge with sum $`s`$ has
length $`M - s`$. $`\square`$

**Example.** The *$`k`$-comet* is the star with $`k`$ edges, each subdivided
once. It has $`m = 2k`$ edges. With the center as $`u`$, the sums of the parent
edges and of the child edges are, after adding one, the lower and upper Wythoff
sequences. The excess $`M - m`$ is then exactly
$`\lfloor \varphi k \rfloor - k \approx 0.309\,m`$, where $`\varphi`$ is the
golden ratio. This is almost twice the smallest possible excess of a bipartite
labeling of the comet, which is $`\lfloor k/3 \rfloor`$ or
$`\lfloor k/3 \rfloor + 1`$ by the result [below](#the-exact-range-for-comets).

## Completing to a graceful tree

Okechukwu [6] proved that $`T`$ is a subtree of a graceful tree with at most
$`2m - \mathrm{diam}(T)`$ edges, and asked if $`(2 - \varepsilon)m + K`$ edges
suffice for some constants $`\varepsilon > 0`$ and $`K`$ [6, (16)]. For large
$`m`$, Younso [9] claims that $`m + o(m)`$ edges do. The following bound is
explicit and holds for every $`m`$.

**Theorem 2.** *In Theorem 1, there is a graceful tree with exactly $`M`$ edges
that contains $`T`$ and extends the labeling $`f`$. Consequently, every tree
with $`m \ge 1`$ edges is a subtree of a graceful tree with at most
$`\lfloor (3m-1)/2 \rfloor`$ edges.*

*Proof.* There are $`M - m`$ unused labels in $`\{0, \ldots, M\}`$, say
$`l_1 < l_2 < \cdots`$, and equally many unused lengths in
$`\{1, \ldots, M\}`$, say $`d_1 < d_2 < \cdots`$. Suppose that $`d_j \le l_j`$
for every $`j`$. Then add a new vertex with label $`l_j`$ for every $`j`$, and
join it to the vertex with label $`l_j - d_j \ge 0`$. Every label is now in use,
so this vertex exists, and the new edge has length $`d_j`$. Each new vertex is
joined to one with a smaller label. Following these edges down leads to a vertex
of $`T`$, since $`0`$ is a label of $`T`$. So the result is connected with
$`M + 1`$ vertices and $`M`$ edges, and it is a graceful tree.

It remains to prove that $`d_j \le l_j`$. Equivalently, for every $`t`$ there
are at least as many used lengths above $`t`$ as there are used labels above
$`t`$. (There are $`m`$ used lengths and $`m`$ used labels other than $`0`$.)

- Let $`t \le a - 1`$. All the labels $`1, \ldots, t`$ are used, and at most
  $`t`$ lengths are at most $`t`$. This suffices.
- Let $`t \ge a - 1`$, and let $`\tau = M - t - 1`$. The labels above $`t`$
  belong to the $`v_j`$ with $`y_j \le \tau`$, and the lengths above $`t`$ to
  the edges with sum at most $`\tau`$. So we need at least as many sums as
  numbers $`y_j`$ that are at most $`\tau`$. Let $`y_1, \ldots, y_i`$ be those
  numbers, and suppose that $`i \ge 1`$. Let $`q`$ be the number of children of
  $`v_1, \ldots, v_i`$. The $`i + q`$ edges at these vertices have distinct
  sums. All their ends in $`A`$ have numbers at most $`q`$, so the sums are at
  most $`q + y_i`$. At most $`q`$ of them are larger than $`y_i`$, and at least
  $`i`$ are at most $`y_i \le \tau`$. $`\square`$

Younso [14, Theorem 1] characterizes when a given labeling can be completed
inside its range. The condition $`d_j \le l_j`$ is a simple special case. It can
fail for other labelings. For example, the path labeled $`0, 1, 4`$ misses the
length $`4`$, and $`0`$ and $`4`$ are both taken by vertices of the tree, so an
edge of length $`4`$ would close a cycle.

## A barrier for bipartite labelings

The labelings of Van Bussel and of Theorem 1 are bipartite. This is convenient:
adding a constant to the labels of the upper side adds it to every length. But
it has a price.

**Theorem 3.** *Every bipartite range-relaxed labeling of the $`k`$-comet has
range at least $`(7k-2)/3 = (7m-4)/6`$.*

*Proof.* The center $`z`$ and the $`k`$ leaves form one side. We may reflect and
translate the labeling, so let this be the lower side, with smallest label
$`0`$. As in Theorem 1, write the labels of the lower side as
$`x \in \{0, \ldots, p\}`$, and those of the upper side as $`M - y`$ with
$`y \in \{0, \ldots, q\}`$, where $`M`$ is the largest label. The sides do not
overlap, so the range is at least $`p + q + 1`$. All $`2k`$ sums $`x + y`$ over
the edges are distinct. Let $`c = x(z)`$.

The sums at the center lie in $`\{c, \ldots, c + q\}`$. Suppose that $`r`$ leaf
edges have sums below $`c`$. They involve $`r`$ distinct values of $`x`$ and
$`r`$ distinct values of $`y`$, and the sums are distinct, so

```math
r(r-1) \le \sum (x + y) \le (c-1) + (c-2) + \cdots + (c-r)
       = rc - \frac{r(r+1)}{2},
```

which gives $`r \le (2c+1)/3`$. By symmetry, at most $`(2(p-c)+1)/3`$ sums are
larger than $`c + q`$. Counting all the sums,

```math
2k \le (q + 1) + \frac{2(p+1)}{3}.
```

Since $`p + 1 \ge k + 1`$, the range is at least
$`(p + 1) + q \ge 2k - 1 + (p+1)/3 \ge (7k-2)/3`$. $`\square`$

The counting of $`r`$ is the bound for non-attacking queens on a triangular
board, which Brinkmann et al. [15, Theorem 3.1] use for the related result about
repeated lengths below. Peng and Wu [31] use the same counting to show that the
range is at least $`(25/24 - o(1))\,m`$.

The bound $`\lceil (7k-2)/3 \rceil`$ is attained unless
$`k \equiv 11 \pmod{12}`$, as we show [below](#the-exact-range-for-comets). For
all trees with at most 16 vertices, define the *bipartite excess* as the
smallest range of a bipartite labeling, minus $`m`$.

| Vertices | Trees | Excess 0 | Excess 1 | Excess 2 |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 11 | 10 | 1 | |
| 8 | 23 | 21 | 2 | |
| 9 | 47 | 42 | 5 | |
| 10 | 106 | 95 | 11 | |
| 11 | 235 | 213 | 22 | |
| 12 | 551 | 507 | 44 | |
| 13 | 1,301 | 1,219 | 81 | 1 |
| 14 | 3,159 | 3,012 | 145 | 2 |
| 15 | 7,741 | 7,487 | 250 | 4 |
| 16 | 19,320 | 18,888 | 424 | 8 |

The first trees with excess $`1`$ and $`2`$ are the comets with $`k = 3`$ and
$`k = 6`$.

**A coincidence with repeated lengths.** The *$`\alpha`$-deficit* of $`T`$ is
the smallest number of lengths missing from a bipartite labeling with labels
$`0, \ldots, m`$. The table agrees with the counts of trees by
$`\alpha`$-deficit in [15, Appendix A]. We also checked that all 15 trees with
excess $`2`$ have deficit at least $`2`$. So excess and deficit are equal for
every tree with at most 16 vertices. The $`k`$-comet has deficit
$`\lfloor k/3 \rfloor`$ by Rosa and Širáň (see [15, Theorem 3.1]), and this is
also $`\lceil (7k-2)/3 \rceil - 2k`$. So for comets, excess and deficit differ
only if $`k \equiv 11 \pmod{12}`$, and then by one. The first case is
$`k = 11`$, with excess $`4`$ and deficit $`3`$. We do not know if the deficit
of a tree can be larger than its excess.

### The exact range for comets

**Theorem 3, exact form.** *For every $`k \ge 1`$, the smallest range of a
bipartite range-relaxed labeling of the $`k`$-comet is
$`2k + \lfloor k/3 \rfloor`$, except that it is $`2k + \lfloor k/3 \rfloor + 1`$
if $`k \equiv 11 \pmod{12}`$.*

So the excess of a comet is equal to its $`\alpha`$-deficit
$`\lfloor k/3 \rfloor`$, or larger by one if $`k \equiv 11 \pmod{12}`$. Comets
cannot give a better barrier than $`7m/6`$.

The range in Theorem 3 is an integer, so it is at least
$`\lceil (7k-2)/3 \rceil = 2k + \lfloor k/3 \rfloor`$. It remains to show that
this is not attained if $`k \equiv 11 \pmod{12}`$, and to construct the
labelings. We use the notation in the proof of Theorem 3. A leg of the comet is
a pair $`(x, y)`$, which stands for a leaf $`x`$ and a middle vertex $`y`$. It
has the sums $`c + y`$ and $`x + y`$.

*Proof of the obstruction.* Let $`k = 3e + 2`$, and suppose that the range is
$`2k + e = (7k-2)/3`$. Let $`r_1`$ and $`r_2`$ be the numbers of leaf edges with
sums below $`c`$ and above $`c + q`$. By the proof of Theorem 3,

```math
2k + e \ge p + q + 1 \ge p + 2k - r_1 - r_2 \ge p + 2k - \frac{2(p+1)}{3}
       \ge \frac{7k-2}{3}.
```

All of these are equalities. So $`p = k`$, $`3r_1 = 2c + 1`$ and
$`3r_2 = 2(k - c) + 1`$. Then $`r_1`$ and $`r_2`$ are odd,
$`r_1 + r_2 = 2e + 2`$, and $`q = 4e + 1`$. Moreover, every
$`x \in \{0, \ldots, k\}`$ is a label, and every sum in $`\{c, \ldots, c + q\}`$
occurs. Equality in the counting of $`r_1`$ means that the $`r_1`$ edges use
precisely the numbers $`0, \ldots, r_1 - 1`$ on both sides. By symmetry, the
$`r_2`$ edges use the largest $`r_2`$ numbers on both sides.

Let $`n_i = (r_i - 1)/2`$, so that $`n_1 + n_2 = e`$. The other $`e`$ leaves
have $`x = c + u`$ with $`-n_1 \le u \le n_2`$ and $`u \ne 0`$. Their neighbors
have $`y`$ in the interval $`J = \{r_1, \ldots, q - r_2\}`$ of $`2e`$ integers.
The sum of such an edge is $`c + y'`$ with $`y' = y + u`$. It is not the sum of
an edge at the center, so no middle vertex has the number $`y'`$, and hence
$`y' \in J`$. Different edges have different $`y'`$. So the $`e`$ pairs
$`\{y, y'\}`$ partition $`J`$, and their differences are $`1, \ldots, n_1`$ and
$`1, \ldots, n_2`$.

Exactly $`e`$ elements of $`J`$ are odd. A pair with an odd difference contains
one of them, and a pair with an even difference contains none or two. So the
number of even differences, $`\lfloor n_1/2 \rfloor + \lfloor n_2/2 \rfloor`$,
is even. But if $`e \equiv 3 \pmod 4`$, then one of $`n_1`$ and $`n_2`$ is even
and the other is odd, and this number is $`(e-1)/2`$, which is odd. This is the
case $`k \equiv 11 \pmod{12}`$. $`\square`$

*Proof of the construction.* The proof above shows what to look for: two corners
that are filled as well as possible, and a partition of an interval into pairs.
A *corner* of size $`w`$ consists of the pairs

```math
(2j,\; \lceil w/2 \rceil - 1 - j) \text{ for } 0 \le 2j < w, \qquad
(2j + 1,\; w - 1 - j) \text{ for } 0 < 2j + 1 < w.
```

Both coordinates run through $`0, \ldots, w - 1`$. The sums in the first group
are consecutive and less than $`w`$. Those in the second group are
$`w, \ldots, w + \lfloor w/2 \rfloor - 1`$. So all the sums are distinct, and
they are less than $`w + s`$ if $`w \le 2s + 1`$.

Now let $`e = s + t`$, and choose sizes $`w_1 \le 2s + 1`$ and
$`w_2 \le 2t + 1`$. Let

```math
k = e + w_1 + w_2, \qquad c = s + w_1, \qquad q = k + e - 1.
```

Take the following legs:

- The pairs $`(x, y)`$ of a corner of size $`w_1`$. Their sums are less than
  $`c`$.
- The pairs $`(k - x, q - y)`$ for a corner of size $`w_2`$. Their sums are
  larger than $`c + q`$, since $`x + y < t + w_2 = k - c`$.
- For $`-s \le u \le t`$ and $`u \ne 0`$, the pair $`(c + u, y)`$, where
  $`\{y, y + u\}`$ runs through a partition of the interval
  $`J = \{w_1, \ldots, q - w_2\}`$ of $`2e`$ integers into pairs.

The leaves and the center use each of $`0, \ldots, k`$ once. The third group has
the sums $`c + (y + u)`$, and $`y + u`$ is not the number of a middle vertex. So
all $`2k`$ sums are distinct, and the range is at most $`k + q + 1 = 2k + e`$.

For this, we need to partition $`2e`$ consecutive integers into pairs with the
differences $`1, \ldots, s`$ and $`1, \ldots, t`$. Pair up intervals from the
outside in. An interval of $`2i`$ integers gives the differences
$`1, 3, \ldots, 2i - 1`$. An interval of $`2i + 1`$ integers gives
$`2, 4, \ldots, 2i`$, and its middle element is left over. Put two intervals of
the second kind next to each other, of sizes $`2i + 1`$ and $`2i' + 1`$. The two
middle elements form one more pair, with difference $`i + i' + 1`$. So two
intervals of each kind are enough:

| $`e`$ | $`s, t`$ | Even differences, up to | Middle pair | Odd differences, up to |
| :--- | :--- | :--- | :--- | :--- |
| $`4b`$ | $`2b, 2b`$ | $`2b`$ and $`2b - 2`$ | $`2b`$ | $`2b - 1`$ and $`2b - 1`$ |
| $`4b + 1`$ | $`2b, 2b + 1`$ | $`2b`$ and $`2b`$ | $`2b + 1`$ | $`2b - 1`$ and $`2b - 1`$ |
| $`4b + 2`$ | $`2b + 1, 2b + 1`$ | $`2b`$ and $`2b`$ | $`2b + 1`$ | $`2b + 1`$ and $`2b - 1`$ |

(If $`e = 0`$, then $`J`$ is empty.) Thus, if $`e \not\equiv 3 \pmod 4`$, a
range of at most $`2k + e`$ is possible whenever $`e \le k \le 3e + 2`$.

- If $`e = \lfloor k/3 \rfloor \not\equiv 3 \pmod 4`$, this is the claim.
- If $`k \equiv 11 \pmod{12}`$, use $`e = \lfloor k/3 \rfloor + 1`$, which is
  divisible by $`4`$.
- The remaining cases are $`k = 3e`$ and $`k = 3e + 1`$ with $`e = 4b + 3`$.

In the remaining cases, let $`s = 2b + 2`$ and $`t = 2b + 1`$. Let $`w_1`$ be
$`2s`$ or $`2s + 1`$, and $`w_2 = 2t`$. Replace the corner of size $`w_2`$ by
the *hooked* corner

```math
(2j,\; 2t - 1 - j) \text{ for } 0 \le j \le t, \qquad
(2j + 1,\; t - 2 - j) \text{ for } 0 \le j \le t - 2.
```

Here $`y`$ still runs through $`0, \ldots, 2t - 1`$, but $`x`$ takes the value
$`2t`$ instead of $`2t - 1`$. The sums are $`2t - 1, \ldots, 3t - 1`$ and
$`t - 1, \ldots, 2t - 3`$. They are distinct and less than $`t + w_2`$. In the
third group, $`u = t + 1`$ now takes the place of $`u = t`$. So $`J`$ has to be
partitioned with the differences $`1, \ldots, 2b + 2`$ and
$`1, \ldots, 2b, 2b + 2`$. The even ones are $`2, \ldots, 2b + 2`$ and
$`2, \ldots, 2b`$, with $`2b + 2`$ for the middle pair. The odd ones are
$`1, \ldots, 2b + 1`$ and $`1, \ldots, 2b - 1`$. $`\square`$

**Example.** For $`k = 3`$, we have $`e = 1`$, $`s = 0`$, $`t = 1`$, $`w_1 = 0`$
and $`w_2 = 2`$. The center gets $`0`$, and the legs, from the middle vertex to
the leaf, get $`4, 3`$ and $`5, 2`$ and $`7, 1`$. The lengths are $`4, 5, 7`$ at
the center and $`1, 3, 6`$ at the leaves.

## Every tree comes close to the barrier

**Theorem 8.** *For every $`\varepsilon > 0`$, every tree with a sufficiently
large number $`m`$ of edges has*

1. *a bipartite range-relaxed labeling with range at most
   $`(7/6 + \varepsilon)\,m`$, and*
2. *a bipartite labeling with labels $`0, \ldots, m`$ and at least
   $`(5/6 - \varepsilon)\,m`$ distinct lengths.*

Comets show that neither constant can be improved. For part 1 this is Theorem 3,
and for part 2 it is the $`\alpha`$-deficit $`\lfloor k/3 \rfloor`$ of the
$`k`$-comet. Part 1 answers [Question A](#open-questions) up to the lower-order
term. In part 2, Rosa and Širáň [8] proved that $`5m/7`$ distinct lengths are
always possible, and that about $`5m/6`$ is the most one can guarantee. The
second number is believed to be the right one [37]. Bonnington and Širáň [37]
proved this for trees of maximum degree three, but we found no proof for all
trees.

**Status.** The proof below is ours. It has not been reviewed or formalized. It
gives no explicit bound on $`m`$.

As in Theorem 3, we use numbers $`x`$ for the vertices on the lower side $`A`$,
and labels $`M - y`$ for those on the upper side $`B`$. The lengths are distinct
if and only if the sums $`x + y`$ of the edges are. The proof has three steps:

1. Cut the tree at a few vertices into pieces of bounded size.
2. Give every vertex of a piece a random real position, so that the expected
   number of labels and the expected number of sums per unit of length are at
   most one.
3. Turn the positions into labels with a theorem on matchings in hypergraphs.

The constants $`7/6`$ and $`5/6`$ come from the second step.

### Cutting the tree

Let $`K`$ be a large constant, and root the tree $`T`$ at a vertex $`r`$.

**Lemma 9.** *If $`m`$ is large enough, then there is a set $`H`$ of at most
$`3m/K`$ vertices with $`r \in H`$, such that every component of $`T - H`$ has
at most $`K`$ vertices and contains the parent of at most one vertex in $`H`$.*

*Proof.* Go through the vertices from the leaves up. If the part that hangs at
$`v`$, including $`v`$, has more than $`K`$ vertices, then put $`v`$ into $`H`$
and cut this part off. This happens at most $`(m+1)/K`$ times. Then add $`r`$,
and the lowest common ancestor of every two vertices in $`H`$. This at most
doubles the number. If a component contains the parents of two vertices in
$`H`$, then it also contains their lowest common ancestor, a contradiction.
$`\square`$

We call the vertices in $`H`$ *hubs*, and the components *pieces*. Every piece
hangs by its top vertex from a hub. So $`T`$ has the inner edges of the pieces,
one *hub edge* for each piece, and fewer than $`|H|`$ *extra edges*, which join
a hub to its parent.

First take all the pieces that hang from hubs in $`A`$, and let $`a`$ be the
number of their vertices in $`A`$. If there are more than $`a`$ of these pieces,
then set aside pieces with a single vertex until $`a`$ are left. This is
possible, because every other piece has a vertex in $`A`$. Let $`\lambda`$ be
the number of pieces that are set aside, $`n`$ the number of the others, and
$`b`$ the number of vertices of the others in $`B`$. Then

```math
0 \le n \le \min(a, b), \qquad \text{and } \lambda = 0 \text{ unless } n = a.
```

The pieces have $`a + b - n`$ inner edges. Their structure does not matter in
the next step, only these numbers.

### Densities

**Lemma 10.** *Let $`I`$, $`J`$ and $`L`$ be intervals. Suppose that the
midpoint of $`L`$ is the sum of the midpoints of $`I`$ and $`J`$, and that none
of the three lengths is larger than the sum of the other two. Then there are
random numbers $`x`$ and $`y`$ such that $`x`$ is uniform on $`I`$, $`y`$ is
uniform on $`J`$, and $`x + y`$ is uniform on $`L`$.*

*Proof.* Let $`S`$ be a uniform random point on the unit sphere in
$`\mathbb{R}^3`$. By a theorem of Archimedes, $`\langle S, v \rangle`$ is
uniform on $`[-|v|, |v|]`$ for every vector $`v`$. By the condition on the
lengths, there are vectors $`u`$ and $`v`$ such that $`|u|`$, $`|v|`$ and
$`|u + v|`$ are half the lengths of $`I`$, $`J`$ and $`L`$. Take
$`\langle S, u \rangle`$ and $`\langle S, v \rangle`$, and add the midpoints.
$`\square`$

We write $`I \times J \to L`$ for this pair $`(x, y)`$. Now scale the positions
so that $`a = 2`$.

**Proposition 11.** *Let $`b > 0`$, $`\lambda \ge 0`$ and
$`0 \le n \le \min(2, b)`$, with $`\lambda = 0`$ unless $`n = 2`$. Let
$`w = 2 + b + \lambda`$ and $`q = 7w/6 - 2`$. There are a probability measure
$`\mu`$ on $`[0, q]`$, a measure $`\ell`$ on $`[0, q]`$ with total mass
$`\lambda`$, and a random pair $`(x, y)`$, such that $`x`$ is uniform on
$`[0, 2]`$, $`y`$ has the distribution $`\mu`$, and the following holds.*

- *Labels: the measure $`b\mu + \ell`$ has density at most one.*
- *Sums: let $`\sigma`$ be the distribution of $`x + y`$, and translate
  $`n\mu + \ell`$ by one. Then the sum of $`(2 + b - n)\,\sigma`$ and this
  translate has density at most one.*

*If $`q = w - 2`$ instead, then there are $`\mu`$, $`\ell`$ and $`(x, y)`$ with
the first property, and the part of the density in the second one that is above
one has an integral of at most $`w/6`$.*

This is what we need for the pieces above. Put their hubs at $`x = 1`$. The
positions of the vertices in $`B`$ are distributed as $`\mu`$, or as
$`\ell/\lambda`$ if they are set aside, and those of the vertices in $`A`$ are
uniform on $`[0, 2]`$. In each piece, choose the position of the top vertex
first. Then go down, and choose the position of each vertex by the distribution
of $`(x, y)`$, given the position of its parent. So every inner edge is
distributed as $`(x, y)`$. The second property counts the sums of the inner
edges and of the hub edges. All sums are at most $`2 + q`$, which is $`7w/6`$ or
$`w`$, and the pieces have $`w`$ vertices in this scale.

*Proof.* Let $`\beta = b/2`$. For $`\lambda = 0`$, we choose the same $`\mu`$
for every $`n`$. The density in the second property is then linear in $`n`$ if
we mix the pairs $`(x, y)`$ accordingly, and its part above one is convex. So it
is enough to look at $`n = 0`$ and $`n = \min(2, b)`$.

*Case $`b \ge 4`$.* Let $`\mu`$ and $`\ell`$ be uniform, and take
$`[0, 2] \times [0, q] \to [0, 2 + q]`$. The density of the sums is largest for
$`n = 2`$, where it is at most

```math
\frac{b}{2 + q} + \frac{2 + \lambda}{q}.
```

If $`q = 7w/6 - 2`$, this is at most one if and only if
$`7w^2 - 84w + 72b \ge 0`$. The left side is at least $`72b - 252 > 0`$. If
$`q = w - 2`$, the part above one has the integral $`2 - 2b/w`$. This is at most
$`w/6`$, since $`w^2 - 12w + 12b \ge 12b - 36 > 0`$.

*Case $`b < 4`$.* Let

```math
g = \frac{\beta}{2 + \beta} < \frac12, \qquad S = [2g,\, q - 2g], \qquad
\Lambda = |S| = q - 4g.
```

Let $`b\mu`$ have density one on the two *ends* $`[0, 2g]`$ and $`[q - 2g, q]`$,
and spread the remaining mass $`b - 4g = 2\beta g`$ evenly over $`S`$. Spread
$`\ell`$ evenly over $`S`$ as well. The pair $`(x, y)`$ combines $`[0, 1 - g]`$
with the lower end, $`[1 + g, 2]`$ with the upper end, and $`[1 - g, 1 + g]`$
with $`S`$. This is consistent, because $`2g/b = (1 - g)/2`$. There are
$`e = (2 + b - n)/2`$ inner edges for each unit of $`x`$. We only describe the
lower end, since the upper end is its image under
$`(x, y) \mapsto (2 - x, q - y)`$. Note that $`1 + g = (1 + \beta)(1 - g)`$.

*The case $`n = 0`$.* Take $`[0, 1 - g] \times [0, 2g] \to [0, 1 + g]`$ and
$`[1 - g, 1 + g] \times S \to [1 + g, 1 + q - g]`$. Here $`e = 1 + \beta`$, so
the sums at the lower end have density $`e(1 - g)/(1 + g) = 1`$. The intervals
for the two ends and the middle partition $`[0, 2 + q]`$. The total mass is
$`2 + b = w \le 2 + q`$, so the density in the middle is at most one as well.

*The case $`n = \min(2, b)`$.* Let $`t = \max(0,\, 1 - 1/\beta) \le 1/2`$. Then
$`n/b = 1 - t`$ and $`e = 1 + t\beta = 1/(1 - t)`$. At the lower end, use

- $`[0, 1 - g] \times [0, 2g] \to [0, 1 + g]`$ with density $`t`$ for the sums,
  and
- $`[0, 1 - g] \times [0, 2g] \to [g, 1]`$ with density $`1 - t`$ for the sums.

Lemma 10 applies to the second kind because $`g \le 1/2`$. This is the correct
number of edges, since $`t(1 + g) + (1 - t)(1 - g) = (1 + t\beta)(1 - g)`$. The
hub edges add the density $`1 - t`$ on $`[1, 1 + 2g]`$. So the density is at
most one up to $`1 + 2g`$, and at most $`1 - t`$ between $`1 + g`$ and
$`1 + 2g`$. In the middle, there are $`2ge`$ inner edges. Use

- $`[1 - g, 1 + g] \times S \to [1 + g, 1 + q - g]`$ with some density
  $`t' \le t`$ for the sums, and
- $`[1 - g, 1 + g] \times S \to 1 + S`$ for the remaining edges.

The hub edges, including those of the pieces that are set aside, add the mass
$`2g\beta(1 - t) + \lambda`$ on $`1 + S`$. It remains to choose $`t'`$, and to
bound the total mass on $`1 + S`$.

*The range $`q = 7w/6 - 2`$, with $`\lambda = 0`$.* Let $`t' = t`$. Note that
$`3(2 + \beta)\Lambda = 7\beta^2 + 3\beta + 2`$ and
$`3(2 + \beta) \cdot 2g = 6\beta`$.

- If $`\beta \le 1`$, then $`t = 0`$. The mass on $`1 + S`$ is $`2g + 2g\beta`$.
  This is at most $`\Lambda`$ if and only if $`(1 - \beta)(2 - \beta) \ge 0`$,
  which is true.
- If $`\beta \ge 1`$, then $`2g\beta - t(\Lambda + 2g)`$ edges remain for the
  second kind. This is not negative if and only if
  $`\beta^3 + 2\beta^2 - 7\beta - 2 \le 0`$. The left side is convex, and it is
  $`-6`$ at $`\beta = 1`$ and $`0`$ at $`\beta = 2`$. The mass on $`1 + S`$ is
  $`t\Lambda + 2g\beta - t(\Lambda + 2g) + 2g = 2g(1 + \beta - t)`$. This is at
  most $`\Lambda`$ if and only if $`(\beta - 1)(\beta + 4) \ge 0`$.

In both cases $`\Lambda \ge 2g`$, so Lemma 10 applies to the second kind.

*The range $`q = 7w/6 - 2`$, with $`\lambda > 0`$.* Then $`n = 2`$ and
$`\beta \ge 1`$. Let $`\Lambda_0`$ be the length of $`S`$ for $`\lambda = 0`$,
so that $`\Lambda = \Lambda_0 + 7\lambda/6`$. Choose $`t'`$ by
$`t'(\Lambda + 2g) = t(\Lambda_0 + 2g)`$. Then the numbers of edges of the two
kinds do not depend on $`\lambda`$, and the mass on $`1 + S`$ grows by
$`\lambda + t'\Lambda - t\Lambda_0`$, where

```math
t'\Lambda - t\Lambda_0
  = \frac{2gt\,(\Lambda - \Lambda_0)}{\Lambda + 2g}
  = \frac{7\lambda}{6} \cdot \frac{2gt}{\Lambda + 2g} \le \frac{\lambda}{6}.
```

The last step uses $`14gt \le \Lambda_0 + 2g`$. This is equivalent to
$`7\beta^2 - 33\beta + 44 \ge 0`$, which holds for every $`\beta`$. So the mass
grows by at most $`7\lambda/6`$, and it is still at most $`\Lambda`$.

*The range $`q = w - 2`$.* Now $`\Lambda = 2g\beta + \lambda`$. The hub edges
leave room for the mass $`2g\beta t`$ on $`1 + S`$. Take
$`t' = 2g\beta t/\Lambda \le t`$, and any pair with the correct distributions of
$`x`$ and $`y`$ for the remaining edges. In the worst case, all the remaining
edges count towards the part above one. Their number is

```math
2ge - t'(\Lambda + 2g) = 2g(e - t\beta) - \frac{4g^2 t\beta}{\Lambda}
  = 2g - \frac{4g^2 t\beta}{\Lambda} \ge 0.
```

We have to show that this is at most $`w/6 = (1 + \beta)/3 + \lambda/6`$. If
$`\beta \le 1`$, then $`\lambda = 0`$, and $`2g \le (1 + \beta)/3`$ is again the
inequality $`(1 - \beta)(2 - \beta) \ge 0`$. If $`\beta \ge 1`$, then
$`t\beta = \beta - 1 \le 1`$, and

```math
2g - \frac{1 + \beta}{3} = \frac{(\beta - 1)(2 - \beta)}{3(2 + \beta)}
  \le \frac{\beta - 1}{9}.
```

On the other hand, $`g \ge 1/3`$ and $`\lambda = \Lambda - 2g\beta`$ give

```math
\frac{4g^2(\beta - 1)}{\Lambda} + \frac{\lambda}{6}
  \ge (\beta - 1)\left(\frac{4g^2}{\Lambda} + \frac{\Lambda}{6}
      - \frac{g\beta}{3}\right)
  \ge (\beta - 1)\left(\frac{4g}{\sqrt 6} - \frac{2g}{3}\right)
  \ge \frac{\beta - 1}{9}. \qquad \square
```

For comets, $`\beta = 1`$, $`g = 1/3`$ and $`n = 2`$. Then the mass on $`1 + S`$
is exactly $`\Lambda`$, and the positions have the shape of the
[exact solution](#the-exact-range-for-comets): two corners, and an interval in
the middle where half of the numbers are used.

**Both kinds of hubs.** For the pieces that hang from hubs in $`B`$, use the
same construction with $`x`$ and $`y`$ exchanged. Place it after the first one:
if the first one uses $`[0, a] \times [0, q_1]`$ for the positions, then the
second one starts at $`(a, q_1)`$. All sums of the first one are at most
$`a + q_1`$, and all sums of the second one are larger. So the ranges add up,
and the total range is $`7/6`$ times the number of vertices in the pieces, or
equal to this number. (If all the pieces are set aside, let $`\ell`$ be uniform
and put the hubs at $`0`$.)

### Rounding

Pippenger and Spencer [38] proved the following, here in the form for bounded
edge sizes and repeated edges from [39, Section 2]. *For every $`k`$ and
$`\varepsilon > 0`$ there is a $`\delta > 0`$ such that the edges of a
hypergraph can be colored with $`(1 + \varepsilon)D`$ colors, with disjoint
edges in each color, if every edge has at most $`k`$ vertices, every vertex is
in at most $`D`$ edges, and every two vertices are together in at most
$`\delta D`$ edges.* We use a weighted form. Suppose that the edges have
nonnegative weights with sum $`W`$, that the total weight is at most $`1`$ at
every vertex, and at most $`\delta/2`$ at every pair of vertices. *Then there
are at least $`(1 - 2\varepsilon)W`$ disjoint edges.* To see this, repeat an
edge of weight $`\omega`$ exactly $`\lfloor \omega D \rfloor`$ times for a very
large $`D`$, and take the largest color class.

*Proof of Theorem 8.* If one side has fewer than $`\varepsilon m/4`$ vertices,
take it as $`A`$ in Theorem 1. This gives part 1. For part 2, use the same
labeling with $`y_b \le (b - 1) + (a - 1)`$. At most $`a - 1`$ of the numbers
$`y_i`$ are larger than $`b - 1`$. Move these vertices to unused numbers below
$`b`$. The degrees in $`B`$ minus one add up to $`a - 1`$, so this affects at
most $`2a`$ edges.

Otherwise, choose constants
$`\varepsilon \gg \rho \gg \tau \gg \tau' \gg \eta \gg 1/K`$, each sufficiently
small in terms of the ones before it, and let $`m`$ be sufficiently large. Let
$`\kappa = 100/(\rho K)`$. All claims about random choices below hold with
probability close to one.

1. **Slack.** Scale the positions of Proposition 11 back to the actual numbers
   of vertices. For part 1, stretch them by the factor $`1 + \rho`$. For part 2,
   leave out each piece with probability $`2\rho`$, and shrink the positions of
   the others by the factor $`1 - \rho`$. Also for part 2, *drop* each inner
   edge with a probability that depends on its sum, so that the sums that are
   kept have density at most $`1 - \rho/2`$. By Proposition 11, at most $`m/6`$
   edges are dropped on average. Now all densities are at most $`1 - \rho/2`$.
2. **Hubs.** Reserve each number up to $`2m`$ with probability $`\rho/8`$, for
   use as a sum. Insert an interval of length $`\kappa m`$ at the position of
   the hubs in $`A`$, and move the larger positions up. Do the same for $`B`$.
   Label the hubs from the root down by distinct numbers in these intervals, so
   that the edges between two hubs have distinct reserved sums. This is
   possible, since every interval of length $`\kappa m`$ contains at least
   $`\rho \kappa m/10 = 10m/K`$ reserved numbers. At most $`2|H| \le 6m/K`$
   choices are excluded.
3. **Noise.** For the pieces at hubs in $`A`$, add a random number in
   $`[0, \tau m]`$ to each $`y`$, and one in $`[0, \tau' m]`$ to each $`x`$, all
   independent. Then round down. For the pieces at hubs in $`B`$, exchange the
   roles of $`x`$ and $`y`$. Leave a gap of $`3\tau m`$ between the two
   constructions. The sum of a hub edge and that of an inner edge get the same
   noise, up to a much smaller term. So the noise replaces the densities in
   Proposition 11 by their averages over intervals of length $`\tau m`$, up to
   an error of $`O(\tau'/\tau)`$. All densities are at most $`1 - \rho/3`$.
4. **Big hubs.** A hub $`h`$ is *big* if it has at least $`m^{9/10}`$ pieces.
   There are at most $`2m^{1/10}`$ of them. Suppose that $`h \in A`$, and let
   $`x(h)`$ be its label. The top vertices of its pieces use the numbers $`y`$
   and $`y + x(h)`$ together, so we decide in advance which ones they are.
   Divide the range of $`y`$ into blocks of length $`\eta m`$. In each block,
   leave the last $`\kappa m`$ numbers free, and divide the others into
   intervals, one for each big hub, in the order of the labels $`x(h)`$. Their
   lengths are proportional to the expected numbers of top vertices in the
   block. Move each top vertex to a random number in the interval of its hub in
   the same block. This moves it by at most $`\eta m`$, which changes the
   densities by a factor $`1 + O(\eta/\tau' + \kappa/\eta)`$. If $`y`$ is in the
   interval of $`h`$, *mark* it with probability $`1 + \rho/8`$ times the
   density of the top vertices at $`y`$. The map $`y \mapsto y + x(h)`$ is
   increasing, so different marked numbers have different sums. We say that
   these sums are *taken*.
5. **Matching.** Consider the hypergraph whose vertices are the pieces that were
   not left out, all numbers $`x`$ and $`y`$, all sums and, for part 2, a set of
   $`(1/6 + \rho)\,m`$ *tokens*. An edge consists of a piece and distinct
   numbers for its vertices, with these conditions:

   - The top vertex has a marked number in the interval of its hub, if the hub
     is big. No other vertex has a marked number.
   - The sums of the inner edges that are kept, and of the hub edge if the hub
     is not big, are distinct, neither taken nor reserved.
   - If a hub hangs from the piece, then the sum of this extra edge is reserved,
     and not yet used in step 2.
   - Each edge of $`T`$ that is dropped comes with a token of its own.

   The weight of an edge is the probability that steps 1 to 4 give these numbers
   to the piece, with random tokens, divided by the probability that random
   marks and reservations allow it. We leave out the few choices for which these
   events are not independent of each other. Then the expected total weight is
   $`1`$ at a piece, up to a small error, and at most $`1 - \rho/20`$ at the
   other vertices. The total weight at a pair of vertices is $`O(m^{-1/10})`$:
   the numbers in a piece have independent noise, and a hub that is not big has
   fewer than $`m^{9/10}`$ pieces. So each mark and each reservation has a small
   influence, and by the bounded differences inequality, all the total weights
   are close to their expectations. By the theorem above, all but an arbitrarily
   small proportion of the pieces can be labeled so that all the conditions hold
   together.
6. **The remaining vertices.** For part 1, fewer than $`\rho^4 m`$ vertices have
   no label yet. Add $`\rho m`$ new numbers at the end of the range of $`x`$,
   and of $`y`$. Go through the remaining vertices from the root down, and
   choose new numbers such that the sums with the neighbors that already have a
   label are unused and reserved. There are at most two such neighbors, the
   parent and one hub. So there are at least $`\rho^3 m/100`$ possible numbers,
   and only $`O(\rho^4 m)`$ of them are excluded. All sums are now distinct, and
   the range is at most $`(7/6 + \varepsilon)\,m`$.

   For part 2, the numbers used so far are less than $`|A|`$ for $`x`$, and less
   than $`|B|`$ for $`y`$, since the positions were shrunk. Give the remaining
   numbers to the remaining vertices in any order. The edges that were dropped
   number at most $`(1/6 + \rho)\,m`$, and fewer than $`7\rho m`$ others have an
   end that was labeled last. All other edges have distinct sums. $`\square`$

By the reflection in Proposition 6, part 1 also gives every large tree distinct
labels in $`0, \ldots, (7/6 + \varepsilon)\,m`$ for which all sums are distinct.

**By computer,** we checked Proposition 11 in exact arithmetic for
$`\beta = 1/100, 2/100, \ldots, 4`$, with both choices of $`q`$ and several
values of $`\lambda`$. This covers the lengths and midpoints in Lemma 10, the
distributions of $`x`$ and $`y`$, and the two properties.

## Zero at a chosen vertex

Labels at chosen vertices matter for induction. If $`v`$ has label $`0`$ in a
graceful labeling, then a new leaf at $`v`$ can have label $`m + 1`$. So if
every tree were 0-rotatable, the conjecture would follow at once. This fails,
but only barely.

**Theorem 1, rooted form.** *Every vertex of every tree has label $`0`$ in some
range-relaxed labeling with range at most $`\lfloor (3m-1)/2 \rfloor`$.* Indeed,
if the vertex is on the smaller side, take it as $`u`$. Otherwise, take it as
$`v`$, with $`u`$ any neighbor, and replace $`f`$ by $`M - f`$. For large $`m`$,
Peng and Wu [31, Theorem 1.1] claim a range of
$`m + O(m \log\log m / \log m)`$ with $`0`$ at any chosen vertex.

The known exceptions to 0-rotatability start from a vertex with two neighbors,
which have $`a \ge b \ge 1`$ leaves. Van Bussel (see [16, Theorem 2.54]) showed
that this vertex can have label $`0`$ in a graceful labeling if and only if
there are integers $`2 \le r \le m/2`$ and $`0 \le x \le \min(r-1, b)`$, not
both odd, with

```math
a = (b + 2 - x)(r - 1) - x.
```

Let $`\mathcal{D}`$ be the set of trees of this kind for which there are no such
integers. The smallest one has $`a = 2`$ and $`b = 1`$. Let $`\mathcal{D}'`$ be
the set of trees that consist of a tree in $`\mathcal{D}`$ and a path, possibly
of length zero, attached at the center. In such a tree, the free end of the path
cannot have label $`0`$ in a graceful labeling. Van Bussel showed that a tree of
diameter at most four is 0-rotatable if and only if it is not in
$`\mathcal{D}'`$, and conjectured the same for all trees [16, p. 23]. A recent
special case is due to Rofa [33]: a tree that consists of paths of length four
with a common end is 0-rotatable.

For a different way to extend the tree, we can give up the requirement
of label 0 and ask to insert the leaf somewhere in a graceful order.
[Every vertex of every member](graceful-gaps.md#two-stars-and-a-path)
of $`\mathcal D'`$ admits such an insertion. Consequently we have it for
all trees through diameter five, and Van Bussel's conjecture would give it
for all trees. For the Graceful Tree Conjecture it would suffice to prove
it for leaves of eccentricity at least the diameter minus one in other
trees.

For **every** member of $`\mathcal D'`$ the [only vertices that fail
to receive 0](graceful-rotations.md) are the free end and its images
under automorphisms. One ingredient is a construction putting the
largest edge at a chosen place along a path. Another is the
[penultimate vertex theorem](graceful-caterpillars.md), which lets
us continue past the first side leaf. For arbitrary cores
[the path construction](graceful-gap-paths.md) gives bounds on how
close to 0 an attachment label needs to be. In an alternating
extension each extra leaf at the end can [nearly triple the
allowable length](graceful-terminal-zero.md) for a fixed rank
measured from the outside.

The same lists of ranks let us [fill a cut with a broom][db].
In particular if two stars are joined by a path of at least three
edges between their centers, every vertex can receive 0. The
two-edge case is exactly the center problem above.

The [diameter-five extension](graceful-pure-centers.md) puts
0 at either end of the central edge. Deleting an arm then gives
Van Bussel's conjecture through diameter five. The only failure
at diameter five is at the end of a path of length three attached
at the center of a tree in $`\mathcal D`$. We first handle
[a mixed center](graceful-mixed-centers.md) and then the case
when the arms at each center all have the same parity.

For a [complete tree of diameter six](graceful-diameter-six.md)
with odd central degree, group the vertices at distance two by
their parents. If the number of even groups is divisible by four,
the center can receive 0. The proof uses two grid walks and a
polynomial identity to extend a finite set of certificates.
By [another argument][balanced] the center can receive 0 when
its degree is at least three and the number of grandchildren is
odd. For [even degree](graceful-even-centers.md) a calculation
over $`\mathbb F_2`$ controls the required parity. For
[three or four groups](graceful-small-centers.md) we can place
a few leaves before finishing the preceding level.

The [four-residue test](graceful-slot-residues.md) characterizes
simultaneous repeatable placements at a fixed ordered list of
parents with positive counts. It gives a [construction at arbitrary
height](graceful-levels.md) for trees with all leaves at the same
depth, odd sizes of the nonleaf levels and conditions on the sibling
groups. For the [last level](graceful-slot-terminal.md) a single
parity condition is necessary and sufficient. A last count of one
can always [move past up to two zeros](graceful-penultimate.md)
to achieve the required parity. With [odd branching
above the last two levels](graceful-odd-levels.md) the number of
leaves at each final parent can be any positive integer.

[balanced]: graceful-balanced-six.md
[db]: graceful-double-brooms.md

The next proposition keeps label 0 and gives up one unit of range.

**Proposition 4.** *For a tree in $`\mathcal{D}'`$ with $`m`$ edges, the free
end of the path has label $`0`$ in a range-relaxed labeling with range
$`m + 1`$.*

*Proof.* First let the path have length zero. Give the center the label $`0`$,
the neighbor with $`a`$ leaves the label $`m + 1`$, and the other neighbor the
label $`1`$. A leaf labeled $`x`$ has length $`m + 1 - x`$ at the first
neighbor, and $`x - 1`$ at the second. For $`2 \le x \le m`$, a repeated length
can only come from

- two leaves labeled $`x`$ and $`m + 2 - x`$ at different neighbors,
- a leaf labeled $`m`$ at the first neighbor, or $`2`$ at the second.

So keep each pair $`\{x, m + 2 - x\}`$ with $`3 \le x < (m+2)/2`$ together at
one neighbor. There are two kinds of single labels: the midpoint $`(m+2)/2`$, if
$`m`$ is even, can go to either neighbor. So can one more leaf, labeled $`2`$ at
the first neighbor or $`m`$ at the second. This gives $`m - 2 = a + b`$ leaves
in total. If $`m`$ is odd, the neighbor with an odd number of leaves gets the
single label. If $`m`$ is even, then $`a`$ and $`b`$ have the same parity. The
two single labels go to different neighbors if $`a`$ and $`b`$ are odd, and to
the same one if they are even.

Now lengthen the path by one edge $`vw`$, where $`w`$ is the old free end. Take
the labeling $`f`$ with range $`N`$ and $`f(w) = 0`$. Label $`v`$ by $`0`$, and
every other vertex by $`N + 1 - f`$. The new edge has length $`N + 1`$, and the
other lengths do not change. $`\square`$

**Corollary.** *In every tree of diameter at most five and every
member of $`\mathcal D'`$, we can give any chosen vertex label 0 in
a range-relaxed labeling of range at most $`m+1`$.*

By [16, Theorem 2.57] and the [diameter-five result][pure5],
it suffices to consider $`\mathcal D'`$. Use the [classification
of the failures](graceful-rotations.md) and apply Proposition 4
to the free end, up to symmetry. $`\square`$

[pure5]: graceful-pure-centers.md

**By computer,** Van Bussel's conjecture holds for all trees with at most 16
vertices, and the free end of the path is the only vertex that fails. With
Proposition 4, this means that one extra label suffices for every vertex of
every such tree. The search only has to look at vertices that are not leaves: a
leaf can have label $`0`$ in $`T`$ if and only if its neighbor can in $`T`$
minus the leaf, by the same reflection. Among those vertices, the exceptions are
precisely the centers of the trees in $`\mathcal{D}`$.

## Repeated vertex labels

In a *vertex-relaxed graceful* labeling, the lengths are exactly
$`1, \ldots, m`$, but vertices may share a label. Van Bussel proved that every
tree has one [1, Theorem 2]. He asked if a connected graph with such a labeling
always has a graceful labeling [1, §5.3]. A positive answer would prove the
conjecture.

**Proposition 5.** *The answer is no. Let $`G`$ be two disjoint copies of
$`K_4`$ joined by an edge. It is connected with $`m = 13`$ edges, and has a
vertex-relaxed graceful labeling but no graceful one.*

*Proof.* Label one copy by $`0, 1, 10, 13`$, and the other by $`1, 6, 8, 12`$.
Join the vertices labeled $`0`$ and $`8`$. The lengths are

```math
\{1, 3, 9, 10, 12, 13\} \cup \{2, 4, 5, 6, 7, 11\} \cup \{8\}.
```

For the second claim, each copy has four labels with six distinct differences.
Listing all pairs of such sets in $`\{0, \ldots, 13\}`$ with disjoint
differences, and with the one missing length available for the last edge, gives
16 pairs. In each of them the two copies share a label. We did this listing by
computer, and confirmed it with an exhaustive search over all labelings.
$`\square`$

This is the only example with at most 8 vertices. So a proof of the conjecture
that starts from vertex-relaxed labelings has to use that the graph is a tree,
or at least that it has few cycles.

## Gracious labelings

An $`\alpha`$-labeling puts all the labels of one side below all those of the
other. A *gracious* labeling is a graceful labeling that only asks for this
along the edges: every vertex on one side has a smaller label than all its
neighbors. El-Zanati, Kenig and Vanden Eynden [19] call this a *near
$`\alpha`$-labeling*, and showed that it is as useful as an
$`\alpha`$-labeling. If a tree $`T`$ with $`m`$ edges has one, then $`T`$
decomposes $`K_{m,m}`$, and $`K_{2mx+1}`$ for every $`x \ge 1`$.

**Conjecture** (El-Zanati, Kenig, Vanden Eynden [19]; Grannell, Griggs, Holroyd
[20]). *Every tree has a gracious labeling.*

This is known for trees with at most 20 edges [20]. A claimed proof for all
trees [27] was withdrawn in September 2026, because of an error in its main
lemma.

**No barrier.** Theorem 3 says that bipartite labelings of comets waste about
$`m/6`$ labels. But every comet has a gracious labeling [19], which wastes none.
The greedy procedure of Theorem 1 always produces a bipartite labeling. A
procedure that only keeps every vertex of the lower side below its neighbors
would not be subject to Theorem 3.

**Zero at a chosen vertex.** If $`v`$ has label $`0`$ in a gracious labeling,
then a new leaf at $`v`$ can again have label $`m + 1`$, and the result is
gracious. We searched for the vertices that cannot have label $`0`$. As before,
it is enough to look at vertices that are not leaves. The table counts them up
to symmetry, over all trees with $`n`$ vertices.

| Cannot have label $`0`$ in | $`n = 5`$ | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| a graceful labeling | 0 | 1 | 0 | 2 | 0 | 1 | 1 | 4 | 0 | 5 |
| a gracious labeling | 1 | 2 | 1 | 5 | 4 | 10 | 11 | 19 | 5 | 35 |

The first exception is the middle vertex of the path with five vertices. The
exceptions in the second row are not limited to one simple family, and we have
no description of them. But one extra label is again enough: every vertex of
every tree with at most 14 vertices has label $`0`$ in a range-relaxed labeling
with range $`m + 1`$ in which every vertex on one side is smaller than its
neighbors. (For a leaf, this follows from its neighbor by the reflection in the
proof of Proposition 4.) The labelings of the trees with a path of length zero
in that proof do not have this property.

### An asymptotic theorem

A gracious labeling makes sense for every bipartite graph, not only for trees.
[Note 0014][n14] proves the following.

**Theorem 12.** *For every $`t \ge 3`$ and $`\varepsilon > 0`$ there are
$`\eta > 0`$ and $`m_0`$ such that the following holds. Let $`G`$ be a connected
bipartite graph with $`m \ge m_0`$ edges and no $`K_t`$ minor, in which any two
vertices have at most $`\eta m`$ common neighbors. Then $`G`$ has a labeling
with distinct lengths and range at most $`(1 + \varepsilon) m`$, and one with
labels $`0, \ldots, m`$ and at least $`(1 - \varepsilon) m`$ distinct lengths.
In both, every vertex on the lower side is smaller than its neighbors, and the
smallest and the largest label are at any two given vertices on the correct
sides.*

For trees, the condition on common neighbors holds by itself, so there is no
restriction on the degrees. Gluing graphs at a vertex shows that any list of
nontrivial trees with $`m`$ edges in total has simultaneous cyclic packings into
$`K_{2xN+1}`$ and $`K_{xN,xN}`$, for all $`N \ge (1 + \varepsilon) m`$ and
$`x \ge 1`$.

**Status.** The proof is ours. It has a complete Lean formalization,
[`lean/Gracious.lean`](../lean/Gracious.lean), which also proves the theorems
that the note cites. No expert has checked it. An earlier version of the note
was only about trees, and its rounding step had a gap. The neighbors of the big
hubs were moved to short intervals, where their density is close to one. But the
other vertices had a positive density in the same intervals, so the total was
larger than one. (For a comet, it is about $`3/2`$ in the middle of the range.)
In the proof of [Theorem 8](#every-tree-comes-close-to-the-barrier), the big
hubs share each block in proportion to their densities, so this problem does not
occur there.

**What is new in the proof.** Three ideas make the general case possible.

- *One position for each side of a piece.* All vertices of a piece on the lower
  side get nearly the same position $`X`$, and the others nearly the same
  position $`Y`$. So the structure of the piece does not matter, and it can have
  cycles. The proof of Theorem 8 walks down the piece instead, which only works
  for trees.
- *Three cevians.* Suppose that a piece has $`a`$ and $`b`$ vertices on the two
  sides and $`e`$ inner edges, and that it is attached by $`s`$ edges to hubs at
  $`0`$, and by $`s'`$ edges to hubs at $`1`$. Let $`M = e + s + s'`$. If
  $`a + b \le M`$, and $`e^2 > ss'`$ or $`a + b \le s + s'`$, then there is a
  mixture of uniform distributions on three cevians of the triangle
  $`0 \le x \le y \le 1`$ with

  $`\displaystyle a f_X + b f_Y \le M, \qquad e f_{Y - X} + s f_Y + s' f_{1 - X} \le M.`$
- *Exceptions at the ends.* All vertices that cause trouble get labels close to
  $`0`$ or to $`N`$. Their edges have lengths close to $`N`$, which the pieces
  avoid.

**Proposition 13.** *The second condition in the statement about cevians cannot
be omitted. For $`a = b = 5`$, $`e = 2`$ and $`s = s' = 4`$, for every random
pair $`0 \le X \le Y \le 1`$ one of the two sums exceeds $`cM`$ on a set of
positive measure, for each $`c < 28/27`$.*

*Proof.* Let $`u(x) = 6 \min(x, 1 - x)`$. Let $`v(z) = 5(\frac12 - z)`$ for
$`z \le \frac12`$, and $`v(z) = 10(z - \frac12)`$ for $`z \ge \frac12`$. For
all $`0 \le x \le y \le 1`$,

```math
5u(x) + 5u(y) + 2v(y - x) + 4v(y) + 4v(1 - x) \ge 35.
```

Indeed, the left side is linear in each of the regions that are given by the
signs of $`x - \frac12`$, $`y - \frac12`$ and $`y - x - \frac12`$. It is
$`20 - 30x + 30y`$ if $`y - x \ge \frac12`$, and constantly $`35`$ otherwise.
Now suppose that both sums are at most $`cM = 10c`$ almost everywhere. Then the
expected value of the left side for $`(X, Y)`$ is at most
$`10c \int (u + v) = 10c\,(\frac32 + \frac{15}{8})`$. So
$`c \ge 35 / 33.75 = 28/27`$. $`\square`$

Every connected piece satisfies the condition, so this does no harm in the proof
of Theorem 12.

**Small graphs with cycles.** The excess is the smallest range of a labeling
with distinct lengths in which every vertex on the lower side is smaller than
its neighbors, minus $`m`$.

| Graph | Excess |
| :--- | :--- |
| Cycles with $`4`$, $`8`$, $`12`$ edges | $`0`$ |
| Cycles with $`6`$, $`10`$, $`14`$ edges | $`1`$ |
| Grids $`2 \times 3`$, $`3 \times 3`$, $`3 \times 4`$, $`3 \times 5`$, $`4 \times 4`$, and the cube | $`0`$ |
| $`k`$ paths of length $`3`$ with common ends, $`k = 2, \ldots, 8`$ | $`2, 2, 1, 1, 2, 2, 1`$ |
| $`k`$ paths of length $`5`$ with common ends, $`k = 2, 3, 4`$ | $`2, 1, 1`$ |

In the last two rows, the common ends must have the labels $`0`$ and $`N`$. An
excess of $`0`$ is impossible there, since the length $`N = m`$ only occurs if
the vertices labeled $`0`$ and $`m`$ are adjacent. For the cycles, the parity
argument of Rosa [17] excludes $`0`$ if $`m \equiv 2 \pmod 4`$.

## Adjacent conjectures

Many other labelings are conjectured to exist for every tree. Gallian's survey
[18] is the standard source. The following ones are close relatives of graceful
labelings. An arrow means that every tree with the first labeling has the
second.

```mermaid
flowchart TD
    A["α"] --> G["Gracious (near α)"]
    G --> B["Graceful (β)"]
    B --> S["σ"]
    S --> R["ρ"]
    G --> O["Odd-graceful"]
    G --> D["Bigraceful"]
    A --> E["Super edge-magic"]
    E --> H["Harmonious"]
```

In the table, the *sum* of an edge is the sum of its two labels. "Balanced"
means that the numbers of times that any two values occur differ by at most one.

| Labeling | Vertex labels | Edges | Known for |
| :--- | :--- | :--- | :--- |
| Odd-graceful (Gnanajothi) | Distinct, in $`0, \ldots, 2m-1`$ | Lengths $`1, 3, \ldots, 2m-1`$ | At most 12 vertices [18] |
| Bigraceful (Ringel, Lladó, Serra) | In $`1, \ldots, m`$, distinct on each side | Differences $`0, \ldots, m-1`$, from one side to the other | Diameter at most 5, lobsters [18] |
| Super edge-magic (Enomoto, Lladó, Nakamigawa, Ringel) | $`0, \ldots, m`$ | The sums are $`m`$ consecutive integers | At most 17 vertices [18] |
| Harmonious (Graham, Sloane) | All residues modulo $`m`$, one of them twice | Distinct sums modulo $`m`$ | At most 31 vertices [25], large bounded-degree trees [23], all large trees [24] |
| $`k`$-cordial, for all $`k`$ (Hovey) | Balanced modulo $`k`$ | Balanced sums modulo $`k`$ | $`k \le 7`$ [18], [26] |
| $`k`$-equitable, for all $`k`$ (Cahit) | $`0, \ldots, k-1`$, balanced | Balanced lengths in $`0, \ldots, k-1`$ | $`k \le 3`$ [18] |

**Proposition 6.** *Let $`T`$ be a tree with $`m \ge 1`$ edges.*

1. *If $`T`$ has a gracious labeling, then it has an odd-graceful one and a
   bigraceful one.*
2. *If $`T`$ has an $`\alpha`$-labeling, then it has a super edge-magic one. If
   it has a super edge-magic labeling, then it has a harmonious one.*
3. *$`T`$ is graceful if and only if it is $`(m+1)`$-equitable, and harmonious
   if and only if it is $`m`$-cordial.*

*Proof.* These facts are known or immediate, but the proofs show how close the
notions are.

1. Let $`f`$ be gracious, with lower side $`L`$ and upper side $`U`$. Labels in
   $`L`$ are at most $`m - 1`$, and labels in $`U`$ are at least $`1`$. Take
   $`2f`$ on $`L`$ and $`2f - 1`$ on $`U`$. The labels are distinct by parity,
   and an edge of length $`d`$ now has length $`2d - 1`$. For a bigraceful
   labeling, take $`f + 1`$ on $`L`$ and $`f`$ on $`U`$. The differences are now
   $`d - 1`$.
2. Let $`L`$ have the labels $`0, \ldots, a - 1`$, and $`U`$ the labels
   $`a, \ldots, m`$. Replace each label $`f`$ in $`U`$ by $`a + m - f`$. An edge
   of length $`d`$ now has the sum $`a + m - d`$, so the sums are consecutive.
   Labels $`0, \ldots, m`$ with $`m`$ consecutive sums give a harmonious
   labeling when they are reduced modulo $`m`$. Only $`0`$ and $`m`$ become
   equal.
3. With $`k = m + 1`$ values for $`m + 1`$ vertices, balanced means that each is
   used once. Then no length is $`0`$, so each of $`1, \ldots, m`$ occurs once.
   With $`k = m`$, balanced means that one residue is used twice, and that each
   sum occurs once. $`\square`$

Three consequences are worth noting.

- The computation in [20] also proves the odd-graceful and the bigraceful
  conjectures for trees with at most 20 edges.
- The reflection in part 2 applies to every bipartite range-relaxed labeling. So
  by Theorem 1, every tree has distinct labels in
  $`0, \ldots, \lfloor (3m-1)/2 \rfloor`$ for which all the sums are distinct.
  Theorem 3 is a barrier for sums as well, as long as the sides are kept apart.
- The diagram has two branches below $`\alpha`$. We know of no arrow from
  graceful to harmonious, or back, so a proof of one conjecture may not help
  with the other.

**Recent claims.** The Lean project of Bucić [24] from December 2026 states that
every sufficiently large tree is harmonious, without a value for the threshold.
Its mathematics and its Lean code were developed with AI systems, and we did not
rebuild it. Gnang and Williams [29] claim a complete proof for harmonious
labelings. The withdrawn paper [27] traces its error in the composition
lemma to version 2 of [28]. Version 4 of [28] now makes an
[asymptotic claim](#the-asymptotic-claims) for graceful labelings.

## An equivalent form

Some conjectures that look stronger than the graceful tree conjecture are
equivalent to it. Let $`T`$ be a tree with a perfect matching $`P`$, and with
$`m`$ edges. A graceful labeling of $`T`$ is *strongly graceful* if the two ends
of every edge in $`P`$ have the sum $`m`$. Let $`T/P`$ be the tree that we get
by contracting the edges in $`P`$.

**Proposition 7** (Broersma, Hoede [22]). *$`T`$ has a strongly graceful
labeling if and only if $`T/P`$ is graceful. Consequently, the graceful tree
conjecture holds if and only if every tree with a perfect matching has a
strongly graceful labeling.*

*Proof.* Let $`T/P`$ have $`p`$ vertices. Then $`m = 2p - 1`$ is odd.

Let $`g`$ be a graceful labeling of $`T/P`$. Color the vertices of $`T`$ black
and white, so that the ends of the edges in $`P`$ get different colors, and
those of the other edges get the same color. This is possible because $`T`$ is a
tree. If an edge in $`P`$ is contracted to $`t`$, label its black end by
$`2g(t)`$ and its white end by $`m - 2g(t)`$. This uses each label
$`0, \ldots, m`$ once. The edges outside $`P`$ have the lengths
$`2, 4, \ldots, 2p - 2`$, since they are twice those of $`g`$. The edges in
$`P`$ have the lengths $`|m - 4g(t)|`$. The numbers $`m - 4g(t)`$ are distinct,
odd, and congruent modulo $`4`$. So no two of them are negatives of each other,
and their absolute values are the $`p`$ odd numbers up to $`m`$.

Conversely, take a strongly graceful labeling. Since $`m`$ is odd, each edge in
$`P`$ has one even label, $`2g(t)`$, and one odd label, $`m - 2g(t)`$. This
defines distinct labels $`g(t)`$ in $`0, \ldots, p - 1`$. The $`p`$ edges in
$`P`$ have odd lengths, and there are only $`p`$ odd lengths. So the other edges
have the lengths $`2, 4, \ldots, 2p - 2`$. Their ends have the same parity, so
these lengths are twice the lengths in $`T/P`$, and $`g`$ is graceful.

For the last claim, every tree is $`T/P`$ for some $`T`$: attach a new leaf to
each vertex, and let $`P`$ consist of the new edges. $`\square`$

## The asymptotic claims

Younso's preprint [13] claims that every sufficiently large tree is graceful. It
says that it gives no effective cutoff, and that no human verification or
complete formal proof is claimed. Folz [30] gives a second proof, which builds
on ideas from [13] and comes with a Lean formalization of the full statement.
Gnang [28, v4] also follows [13], gives an endpoint correction in §9 and
reports a Lean proof. At a given order, the composition inequality of
[28, §10] is equivalent to gracefulness of all trees of that order. The
paper obtains it for sufficiently large orders. This leaves the original
all-orders question open.

Long [41, Part A, Theorem 1] gives a sufficient order of $`10^{550000}`$ using
the constructions of [12], [13] and [30], with further quantitative arguments.
The combined proof has yet to be formally verified or externally refereed.
The claimed cutoff leaves a gap above the computation through 35 vertices,
or 39 with the unpublished result.

The relaxed variants keep some independent interest too. The range $`m + o(m)`$
in [7] is below $`2m`$ only for very large trees, and Theorem 3 shows that it
needs labelings that are not bipartite.

**What follows for the relaxations.** Suppose that every tree with at least
$`n_0`$ vertices is graceful.

- **Vertex-relaxed labelings.** Van Bussel asked for a constant
  $`\varepsilon > 0`$ such that every tree with $`n`$ vertices has a
  vertex-relaxed graceful labeling with at least $`(1/2 + \varepsilon)n`$
  distinct labels [1, §5.1]. Then $`\varepsilon = 1/(2n_0)`$ works. If
  $`n \ge n_0`$, a graceful labeling has $`n`$ distinct labels. If $`n < n_0`$,
  there is a vertex-relaxed graceful labeling with more than $`n/2`$ distinct
  labels [1, Theorem 2]. This is at least
  $`(n+1)/2 = (1/2 + 1/(2n))\,n \ge (1/2 + \varepsilon)\,n`$.
  The cutoff in [41] would give $`\varepsilon=1/(2\cdot 10^{550000})`$.
- **Bipartite labelings.** Graceful labelings are not bipartite in general, so
  nothing follows for Questions A and D below. The two questions also only
  depend on large trees, since any finite set of trees can be absorbed in the
  constants. For trees with at most $`c \sqrt{m}`$ leaves, the
  $`\alpha`$-labelings that Folz claims [30, Corollary 1.2] would settle
  Question A.

**How far from bipartite?** Folz [30, Theorem 1.1] claims more than
gracefulness. If a large tree has $`f`$ leaves, then it has a graceful labeling
and a cut between two consecutive labels such that all but $`O(f^2/m)`$ edges
cross the cut. The labeling is bipartite if every edge does. For $`f`$ paths of
nearly equal lengths with a common end, at least $`\min(f^2/m, m - f)/7 - 1`$
edges do not cross [30, Proposition 17.1]. Theorem 3 is the corresponding
obstruction if every edge has to cross, and the range is relaxed instead.

## Open questions

**Question A.** *Does every tree have a bipartite range-relaxed labeling with
range at most $`7m/6 + O(1)`$?* By Theorem 8, the range $`7m/6 + o(m)`$ is
possible, and by Theorem 3 the constant $`7/6`$ cannot be improved. Comets
[satisfy the stronger bound](#the-exact-range-for-comets), with an excess of at
most $`m/6 + 1`$. The proof of Theorem 8 gives no useful error term. For a bound
that holds for every $`m\ge3`$, the preprint [40] gives a range below $`7m/5`$.
The same questions are open for the number of distinct lengths in a
bipartite labeling with labels $`0, \ldots, m`$. There, the best bound for every
$`m`$ is $`5m/7`$, by Rosa and Širáň [8].

**Question B.** *How are the bipartite excess and the $`\alpha`$-deficit
related? Is the deficit never larger than the excess?* They agree for all trees
with at most 16 vertices. For comets, the excess is larger by one if
$`k \equiv 11 \pmod{12}`$, and otherwise they agree. By Theorem 8, both are at
most $`m/6 + o(m)`$.

**Question C.** *Does every vertex of every tree have label $`0`$ in a
range-relaxed labeling with range $`m + 1`$?* This follows from Van Bussel's
conjecture by Proposition 4, but it could be easier. Peng and Wu [31] claim the
range $`m + o(m)`$.

**Question D.** *Is there an order of the children, and a choice of the first
edge, for which the greedy procedure of Theorem 1 has range at most
$`(3/2 - \varepsilon)m`$ for every tree?* Toosi [5, Proposition 4] shows that a
bad order can reach $`m + a - 1`$. The proof charges every rejection to a
different child edge, and leaves the order completely free. Theorem 8 is
stronger for large trees, but its labelings do not come from a simple procedure.

**Question E.** *Which connected graphs have a vertex-relaxed graceful labeling,
but no graceful one? Is there a bipartite example, or one with at most one
cycle?* The example in Proposition 5 has $`m = n + 5`$. An example with at most
one cycle would disprove the graceful tree conjecture or a conjecture of
Truszczyński [36]: a connected graph with exactly one cycle is graceful, unless
it is a cycle of length $`n \equiv 1, 2 \pmod 4`$. These cycles are not examples
either. All their degrees are two, so the sum of the lengths would be even, but
$`1 + \cdots + n`$ is odd.

**Question F.** *Does every tree have a vertex-relaxed graceful labeling with at
least $`(1/2 + \varepsilon)(m + 1)`$ distinct labels?* This is the remaining
half of Van Bussel's question in [1, §5.1]. The
[asymptotic gracefulness claims](#the-asymptotic-claims) imply a positive
answer, with a numerical constant conditional on [41]. The
[vertex-relaxed workbook][vr] gives a direct diameter bound and an explicit
constant for bounded-degree trees with linearly many copies of a fixed
pendant subtree. An elementary proof for arbitrary trees remains open here.
Van Bussel suggested about $`5/7`$ of the labels.

**Question G.** *What range is enough for a labeling with distinct lengths in
which every vertex on one side is smaller than its neighbors?* The gracious
conjecture says $`m`$ for trees. By Theorem 12, the range $`m + o(m)`$ is
possible. The explicit bound below $`7m/5`$ in [40] separates the sides. Can a
simple procedure improve the explicit bound by allowing the sides to overlap?

**Question H.** *Can the labelings in Question G always have label $`0`$ at a
chosen vertex, with range $`m + 1`$? Which vertices cannot have label $`0`$ in a
gracious labeling?* The first part is stronger than Question C. It holds for
trees with at most 14 vertices. By Theorem 12, the range $`m + o(m)`$ is enough
for large trees, even if the vertex with the largest label is given as well.

**Question I.** *Is the condition on common neighbors in Theorem 12 necessary?*
It is used once: a vertex next to two hubs of high degree has two lengths that
are tied to its label. The graphs $`K_{2,r}`$ violate the condition, but they
have $`\alpha`$-labelings. A natural test case is a bounded number of hubs on
one side, where every set of three hubs has many common neighbors. If all the
hubs are close to $`0`$, then the labels of these neighbors have to come from
near-tilings of the integers by the three hub labels, for all triples at once.

**Question J.** *Is the excess in Theorem 12 bounded for each $`t`$?* It can be
positive for infinitely many graphs, since cycles with
$`m \equiv 2 \pmod 4`$ edges need the range $`m + 1`$. The table
[above](#an-asymptotic-theorem) has no excess larger than $`2`$. The proof gives
no useful error term.

**Question K.** *Is there a version of Theorem 8 for graphs with cycles?* The
constant $`7/6`$ has to hold for comets. The first and the third idea in the
proof of Theorem 12 do not depend on the structure of the pieces. But
Proposition 11 is only about pieces that are attached to hubs on one side. In
graphs with cycles, a piece can be attached to both.

## Next milestones

1. **Check Theorem 8.** The step with the most details is the rounding. The
   version in [Note 0014][n14] only needs second moments, and it has a Lean
   proof. The proof of Theorem 8 might become shorter in the same way, and could
   reuse the matching theorem in
   [`lean/Gracious/Matching.lean`](../lean/Gracious/Matching.lean). If it holds
   up, it should become a note of its own. Good first targets for Lean are Lemma
   10 and Proposition 11.
2. **Improve the greedy order (Question D).** Start with comets, where the
   greedy excess with the center first is about $`0.309\,m`$ and the optimum is
   about $`0.167\,m`$. Then try trees of diameter four. The densities in
   Proposition 11 suggest which vertices should get small numbers.
3. **Compute further.** Compare excess and deficit on trees with 17 to 20
   vertices, and look for other trees where they differ.
4. **Formalize Theorem 2 in Lean.** Theorem 1 has a Lean proof in the source of
   [5]. Only the counting in the proof of Theorem 2 needs to be added.
5. **Use gracious labelings (Questions G to J).** Look for a greedy procedure
   that beats the bound of Theorem 3 on comets, starting from the labelings in
   [19]. Describe the exceptions to label $`0`$, starting with diameter four.
6. **Watch the claims.** Update the [status table](#variants-and-status) and the
   [adjacent conjectures](#adjacent-conjectures) as [7], [12], [13], [24],
   [28], [30] and [31] are reviewed. Building the Lean proof of [30] would be
   a useful check, since Question F depends on it.
7. **Try leaf insertion.** Start with the [reduction to a leaf near a
   diameter](graceful-gaps.md#a-reduction-to-leaves). Look for an order
   chosen for the attachment vertex. Testing only the orders in one
   [slide component](graceful-gaps.md#gaps-in-the-six-slide-components)
   can miss even the possibility of extending a diameter. When the
   new parent is next to a branch, try [inserting the whole
   star](graceful-stars.md) together with its siblings.

## Reproducing the checks

[`check_graceful.py`](../scripts/labeling-conjectures/check_graceful.py)
reproduces all the computations that this entry reports as ours. It needs
`gentreeg` and `geng` from nauty, compiles
[`search.cpp`](../scripts/labeling-conjectures/search.cpp), and takes about
45 seconds on a Mac with eleven cores.

```sh
brew install nauty
uv run scripts/labeling-conjectures/check_graceful.py
```

It runs the procedure of Theorem 1 and the completion of Theorem 2 from every
edge, in both directions, of every tree with at most 11 vertices, and on 200
larger random trees. It also builds the best labeling of the $`k`$-comet for
$`k \le 300`$, confirms the parity obstruction for $`k = 11`$ and $`k = 23`$ by
listing all partitions, and confirms by an exhaustive search that no smaller
range is possible for $`3 \le k \le 11`$. It checks the densities of Proposition
11 in exact arithmetic, but not the rounding in the proof of Theorem 8. The
table of excesses and the exceptions in Proposition 4 come from exhaustive
searches. That an exceptional vertex cannot have label $`0`$ is also confirmed
by a constraint solver, both for graceful and for gracious labelings. The script
also applies the constructions of Propositions 6 and 7 to the labelings that it
finds, for every tree with at most 14 vertices that has one of the required
kind. Theorems 1 to 3 and 8 and Propositions 4, 6, 7, 11 and 13 are proved by
hand, and none of this is formalized here.

The table of [small graphs with cycles](#an-asymptotic-theorem) has its own
script,
[`check_gracious_graphs.py`](../scripts/labeling-conjectures/check_gracious_graphs.py),
which uses a constraint solver and takes about half a minute. The finite
statements in [Note 0014][n14] are checked by
[`check_lemmas.py`](../scripts/0014/check_lemmas.py).

```sh
uv run scripts/labeling-conjectures/check_gracious_graphs.py
uv run scripts/0014/check_lemmas.py
```

## References

1. Frank Van Bussel, "Relaxed graceful labellings of trees," *Electronic Journal
   of Combinatorics* **9** (2002), R4,
   [doi:10.37236/1621](https://doi.org/10.37236/1621).
2. Shoham Letzter, Alexey Pokrovskiy and Ella Williams, "On the gracesize of
   trees," *Journal of the Association for Mathematical Research* **4** (2026),
   362–388, [arXiv:2511.11331](https://arxiv.org/abs/2511.11331).
3. Wenjie Fang, "A computational approach to the graceful tree conjecture,"
   preprint (2010), [arXiv:1003.3045](https://arxiv.org/abs/1003.3045).
4. Eric W. Weisstein, "Graceful Tree Conjecture," *MathWorld*, accessed December
   21, 2026,
   [link](https://mathworld.wolfram.com/GracefulTreeConjecture.html).
5. Mohammad Toosi, "Range-relaxed graceful labellings of trees with labels up to
   $`3m/2`$," preprint (2026),
   [aiXiv:2612.04417](https://aixiv.online/abs/2612.04417).
6. Obinna Okechukwu, "Graceful supertrees with at most
   $`2m - \mathrm{diam}(T)`$ edges," preprint (2026),
   [arXiv:2611.01340](https://arxiv.org/abs/2611.01340).
7. Mohammad Toosi, "Range-relaxed graceful labellings of all trees," preprint
   (2026), [aiXiv:2612.04412](https://aixiv.online/abs/2612.04412).
8. Alexander Rosa and Jozef Širáň, "Bipartite labelings of trees and the
   gracesize," *Journal of Graph Theory* **19** (1995), 201–215. Cited from [1],
   [2] and [15].
9. Akram Younso, "Graceful completion of trees by a sublinear number of leaves,"
   preprint (2026),
   [Hexagon:2612.01855](https://hexagonmath.org/2612.01855v1).
10. Anna Adamaszek, Peter Allen, Codruț Grosu and Jan Hladký, "Almost all trees
    are almost graceful," *Random Structures & Algorithms* **56** (2020),
    948–987, [arXiv:1608.01577](https://arxiv.org/abs/1608.01577).
11. Jonathan Dumas, "Almost all trees are graceful," preprint (2026),
    [aiXiv:2612.03218](https://aixiv.online/abs/2612.03218).
12. Bowen Liu, "A linear threshold for graceful leaf extensions of trees,"
    preprint (2026), [arXiv:2612.24069](https://arxiv.org/abs/2612.24069).
13. Akram Younso, "Every sufficiently large tree is graceful," preprint (2026),
    [Hexagon:2612.01789](https://hexagonmath.org/2612.01789v4).
14. Akram Younso, "Optimal completion of partially labeled trees," preprint
    (2026), [Hexagon:2612.01815](https://hexagonmath.org/2612.01815v1).
15. Gunnar Brinkmann, Simon Crevals, Hadrien Mélot, Leanne Rylands and Eckhard
    Steffen, "$`\alpha`$-labelings and the structure of trees with nonzero
    $`\alpha`$-deficit," *Discrete Mathematics & Theoretical Computer Science*
    **14**(1) (2012), 159–174,
    [link](https://dmtcs.episciences.org/569).
16. Matthew C. Superdock, "The graceful tree conjecture: a class of graceful
    diameter-6 trees," senior thesis, Princeton University (2013),
    [arXiv:1403.1564](https://arxiv.org/abs/1403.1564).
17. Alexander Rosa, "On certain valuations of the vertices of a graph," *Theory
    of Graphs (International Symposium, Rome, 1966)*, Gordon and Breach (1967),
    349–355. Cited from [18] and [19].
18. Joseph A. Gallian, "A dynamic survey of graph labeling," *Electronic Journal
    of Combinatorics*, DS6, 29th edition (2026),
    [doi:10.37236/27](https://doi.org/10.37236/27).
19. S. I. El-Zanati, M. J. Kenig and C. Vanden Eynden, "Near
    $`\alpha`$-labelings of bipartite graphs," *Australasian Journal of
    Combinatorics* **21** (2000), 275–285,
    [pdf](https://ajc.maths.uq.edu.au/pdf/21/ocr-ajc-v21-p275.pdf).
20. M. Grannell, T. Griggs and F. Holroyd, "Modular gracious labelings of
    trees," *Discrete Mathematics* **231** (2001), 199–219. Cited from [18].
21. Richard Montgomery, Alexey Pokrovskiy and Benny Sudakov, "A proof of
    Ringel's conjecture," *Geometric and Functional Analysis* **31** (2021),
    663–720, [arXiv:2001.02665](https://arxiv.org/abs/2001.02665).
22. H. J. Broersma and C. Hoede, "Another equivalent of the graceful tree
    conjecture," *Ars Combinatoria* **51** (1999), 183–192,
    [pdf](https://combinatorialpress.com/article/ars/Volume%2051/volume-51-paper-17.pdf).
23. Alp Müyesser and Alexey Pokrovskiy, "On the Graham–Sloane harmonious
    labelling conjecture," preprint (2025),
    [arXiv:2509.05280](https://arxiv.org/abs/2509.05280).
24. Matija Bucić, "Harmonious labellings of sufficiently large trees," Lean
    project (2026), [GitHub](https://github.com/mbucic4/harmonious-trees).
25. Wenjie Fang, "New computational result on harmonious trees," preprint
    (2011), [arXiv:1106.3490](https://arxiv.org/abs/1106.3490).
26. Keith Driscoll, "All trees are seven-cordial," preprint (2019),
    [arXiv:1909.12351](https://arxiv.org/abs/1909.12351).
27. Parikshit Chalise, Antwan Clark and Edinah K. Gnang, "Every tree on $`n`$
    edges decomposes $`K_{nx,nx}`$ and $`K_{2nx+1}`$," withdrawn preprint
    (2024), [arXiv:2409.01981](https://arxiv.org/abs/2409.01981).
28. Edinah K. Gnang, "A formally verified asymptotic proof of the
    Kotzig–Ringel–Rosa conjecture," preprint (2022, revised December 27,
    2026), [arXiv:2202.03178v4](https://arxiv.org/abs/2202.03178v4).
29. Edinah K. Gnang and Michael Peretzian Williams, "A proof of the
    Graham–Sloane conjecture," preprint (2022),
    [arXiv:2201.02240](https://arxiv.org/abs/2201.02240).
30. Frederic Folz, "The graceful tree conjecture for large trees: a proof in
    Lean with cut and counting bounds," preprint and Lean project (December 21,
    2026), [GitHub](https://github.com/Altifina-Dev/graceful-tree-lean). We
    looked at commit `d964fbc5`.
31. Qian Peng and Peiwei Wu, "Quantitative range-relaxed graceful labelings and
    range-relaxed $`0`$-rotatability of arbitrary trees," preprint (December 10,
    2026),
    [doi:10.5281/zenodo.25052577](https://doi.org/10.5281/zenodo.25052577).
32. Christian Barrientos and Elliot Krop, "Improved bounds for relaxed graceful
    trees," *Graphs and Combinatorics* **33** (2017), 287–305,
    [arXiv:1402.0196](https://arxiv.org/abs/1402.0196).
33. Rafael Rofa, "On the $`0`$-rotatability of regular spider trees of leg
    length $`4`$," preprint (2026),
    [arXiv:2611.29448](https://arxiv.org/abs/2611.29448).
34. OpenAI, *Mathematics manuscript collection*, GitHub repository
    [openai/math](https://github.com/openai/math) (2026).
35. Cinna Davis, *Solved conjectures in combinatorics and number theory*, GitHub
    repository (2026),
    [issue 407](https://github.com/1337isnot1337/solved-conjectures/issues/407).
36. Mirosław Truszczyński, "Graceful unicyclic graphs," *Demonstratio
    Mathematica* **17**(2) (1984),
    [doi:10.1515/dema-1984-0211](https://doi.org/10.1515/dema-1984-0211). Cited
    from [18].
37. C. Paul Bonnington and Jozef Širáň, "Bipartite labeling of trees with
    maximum degree three," *Journal of Graph Theory* **31**(1) (1999), 7–15.
    Cited from its abstract and [15].
38. Nicholas Pippenger and Joel Spencer, "Asymptotic behavior of the chromatic
    index for hypergraphs," *Journal of Combinatorial Theory, Series A* **51**
    (1989), 24–42. Cited from [39].
39. Dong Yeap Kang, Tom Kelly, Daniela Kühn, Abhishek Methuku and Deryk Osthus,
    "Graph and hypergraph colouring via nibble methods: a survey" (2021),
    [arXiv:2106.13733](https://arxiv.org/abs/2106.13733).
40. Mohammad Toosi, "Range-relaxed graceful labellings of trees with labels
    below $`7m/5`$," preprint (2026).
    [aiXiv:2612.06508](https://aixiv.online/abs/2612.06508).
41. Christopher D. Long, "An explicit order bound for graceful trees,"
    preprint (2026).
    [Hexagon:2612.09063v4](https://hexagonmath.org/2612.09063v4).

[n14]: ../notes/0014/asymptotic-gracious-labelings.md
[vr]: vertex-relaxed-graceful.md
