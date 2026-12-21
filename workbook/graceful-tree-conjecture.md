# Attack Plan: The Graceful Tree Conjecture

- [Where to start](#where-to-start)
- [Variants and status](#variants-and-status)
- [Rosa's hierarchy](#rosas-hierarchy)
- [A range of three halves](#a-range-of-three-halves)
- [Completing to a graceful tree](#completing-to-a-graceful-tree)
- [A barrier for bipartite labelings](#a-barrier-for-bipartite-labelings)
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
   which answers a question of Van Bussel from 2002.
2. The same labeling always extends to a graceful tree without enlarging the
   range ([Theorem 2](#completing-to-a-graceful-tree)). So every tree with
   $`m`$ edges is a subtree of a graceful tree with at most
   $`\lfloor (3m-1)/2 \rfloor`$ edges. This answers a question of Okechukwu [6].
3. Labelings of this kind keep the two sides of the tree apart, and those
   cannot get below $`7m/6`$ in general
   ([Theorem 3](#a-barrier-for-bipartite-labelings)).
4. On trees with at most 16 vertices, one extra label is always enough to put
   $`0`$ at [any chosen vertex](#zero-at-a-chosen-vertex).
5. Two copies of $`K_4`$ joined by an edge answer another question of Van
   Bussel [in the negative](#repeated-vertex-labels).
6. Every tree is also conjectured to have a
   [*gracious* labeling](#gracious-labelings), which is stronger than a graceful
   one. The barrier in point 3 does not apply to these labelings, and point 4
   still holds for them on trees with at most 14 vertices.

We have not found points 2, 3 and 5 in the literature, but the search was not
exhaustive, and the area is moving fast. The question that we would try next is
[Question A](#open-questions): is $`7m/6`$ the truth for bipartite labelings?

## Variants and status

Each variant gives up one of the requirements. The bounds are for every tree
with $`m`$ edges. We checked the proof in [5], but [7] and [9] are recent
preprints that we did not check.

| Variant | What is relaxed | Best bound for all $`m`$ | Large $`m`$ |
| :--- | :--- | :--- | :--- |
| Range-relaxed | Labels up to $`N \ge m`$ | $`N \le \lfloor (3m-1)/2 \rfloor`$ [5] | $`N \le m + o(m)`$ [7] |
| Edge-relaxed | Lengths may repeat | At least $`5m/7`$ lengths [8] | $`(1 - o(1))\,m`$ lengths [2] |
| Vertex-relaxed | Labels may repeat | More than $`(m+1)/2`$ labels [1] | |
| Supertree | $`T`$ is part of a graceful tree | $`\lfloor (3m-1)/2 \rfloor`$ edges, Theorem 2 | $`m + o(m)`$ edges [9] |

Two variants ask for more than a graceful labeling:

- A *bipartite* labeling is one in which every label on one side of the
  bipartition is smaller than every label on the other side. A graceful one is
  an *$`\alpha`$-labeling*. Not every tree has one.
- A tree is *0-rotatable* if every vertex has label $`0`$ in some graceful
  labeling. Not every tree is.

What is known about the conjecture itself, as of December 2026:

| Result | Status |
| :--- | :--- |
| True for at most 35 vertices, by computer (Fang [3]) | Preprint, 2010 |
| True for at most 39 vertices (Fang, cited in [4]) | Unpublished |
| Range $`(1+\varepsilon)m`$ for large trees of maximum degree at most $`\eta m / \log m`$ (Adamaszek, Allen, Grosu, Hladký [10]) | Published |
| At least $`(1-\varepsilon)m`$ lengths for all large trees (Letzter, Pokrovskiy, Williams [2]) | Published |
| All but an exponentially small proportion of trees are 0-rotatable (Dumas [11]) | Preprint, with a Lean proof |
| At most $`10^{-1500}m`$ vertices that are not leaves is enough (Liu [12]) | Preprint, with a Lean proof |
| Range $`m + o(m)`$ for all trees (Toosi [7]) | Preprint |
| All sufficiently large trees (Younso [13]) | Preprint, "no human verification" |

The last four are preprints from December 2026 that were developed with
substantial help from AI systems. We have not checked them, and we did not
rebuild the Lean proofs. Nothing below depends on them.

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
procedure. We checked the proof, and record it in a form that also controls
where the two extreme labels go.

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
labeling of the comet, which is about $`m/6`$ in all the cases that we computed
[below](#a-barrier-for-bipartite-labelings).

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
repeated lengths below.

By computer, the bound $`\lceil (7k-2)/3 \rceil`$ is attained for
$`2 \le k \le 18`$, with one exception: for $`k = 11`$ the smallest range is
$`26`$, not $`25`$. For all trees with at most 16 vertices, define the
*bipartite excess* as the smallest range of a bipartite labeling, minus $`m`$.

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
also $`\lceil (7k-2)/3 \rceil - 2k`$. So the two agree for $`2 \le k \le 18`$,
except that for $`k = 11`$ the excess is $`4`$ and the deficit is $`3`$. We know
no reason for either inequality in general.

## Zero at a chosen vertex

Labels at chosen vertices matter for induction. If $`v`$ has label $`0`$ in a
graceful labeling, then a new leaf at $`v`$ can have label $`m + 1`$. So if
every tree were 0-rotatable, the conjecture would follow at once. This fails,
but only barely.

**Theorem 1, rooted form.** *Every vertex of every tree has label $`0`$ in some
range-relaxed labeling with range at most $`\lfloor (3m-1)/2 \rfloor`$.* Indeed,
if the vertex is on the smaller side, take it as $`u`$. Otherwise, take it as
$`v`$, with $`u`$ any neighbor, and replace $`f`$ by $`M - f`$.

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
$`\mathcal{D}'`$, and conjectured the same for all trees [16, p. 23].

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
rebuild it. Gnang [28] and Gnang and Williams [29] claim complete proofs of the
graceful tree conjecture and of the harmonious one. The withdrawn paper [27]
traces its error to an argument from an earlier version of [28]. We do not rely
on any of these.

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
complete formal proof is claimed. If it is correct, then finitely many trees
remain, but with no known bound on their size. The conjecture would then still
need one of the following.

- **An effective version.** Liu's theorem [12] is explicit: in a
  counterexample with $`m`$ edges, more than $`10^{-1500} m`$ vertices are not
  leaves. This does not bound $`m`$. Computation reaches 35 vertices, or 39 with
  the unpublished result, so any realistic cutoff leaves a large gap.
- **An argument that works for every size.** Theorems 1 and 2 and Proposition 4
  have no hidden constants. This is the reason for looking at exact bounds for
  small excess, even if the leading terms are known asymptotically.

The relaxed variants keep some independent interest too. The range $`m + o(m)`$
in [7] is below $`2m`$ only for very large trees, and Theorem 3 shows that it
needs labelings that are not bipartite.

## Open questions

**Question A.** *Does every tree have a bipartite range-relaxed labeling with
range at most $`7m/6 + O(1)`$?* The best constant is between $`7/6`$ and
$`3/2`$, by Theorems 1 and 3. There is a similar gap for the number of distinct
lengths in a bipartite labeling with labels $`0, \ldots, m`$. Rosa and Širáň [8]
showed that the guaranteed number is between $`5m/7`$ and about $`5m/6`$.

**Question B.** *How are the bipartite excess and the $`\alpha`$-deficit
related? Is the deficit never larger than the excess?* They agree in all cases
that we computed, except for the 11-comet.

**Question C.** *Does every vertex of every tree have label $`0`$ in a
range-relaxed labeling with range $`m + 1`$?* This follows from Van Bussel's
conjecture by Proposition 4, but it could be easier.

**Question D.** *Is there an order of the children, and a choice of the first
edge, for which the greedy procedure of Theorem 1 has range at most
$`(3/2 - \varepsilon)m`$ for every tree?* Toosi [5, Proposition 4] shows that a
bad order can reach $`m + a - 1`$. The proof charges every rejection to a
different child edge, and leaves the order completely free.

**Question E.** *Which connected graphs have a vertex-relaxed graceful labeling,
but no graceful one? Is there a bipartite example, or one with at most one
cycle?* The example in Proposition 5 has $`m = n + 5`$.

**Question F.** *Does every tree have a vertex-relaxed graceful labeling with at
least $`(1/2 + \varepsilon)(m + 1)`$ distinct labels?* This is the remaining
half of Van Bussel's question in [1, §5.1]. We have not found an elementary
argument.

**Question G.** *What range is enough for a labeling with distinct lengths in
which every vertex on one side is smaller than its neighbors?* The gracious
conjecture says $`m`$. Theorem 1 gives $`\lfloor (3m-1)/2 \rfloor`$. Can a
simple procedure do better, if it does not separate the two sides?

**Question H.** *Can the labelings in Question G always have label $`0`$ at a
chosen vertex, with range $`m + 1`$? Which vertices cannot have label $`0`$ in a
gracious labeling?* The first part is stronger than Question C. It holds for
trees with at most 14 vertices.

## Next milestones

1. **Improve the greedy order (Questions A and D).** Start with comets, where
   the greedy excess with the center first is about $`0.309\,m`$ and the optimum
   is about $`0.167\,m`$. Then try trees of diameter four.
2. **Explain the 11-comet (Question B).** Equality in Theorem 3 forces
   $`k \equiv 2 \pmod 3`$, and both triangles in the proof must be filled
   perfectly. This works for $`k = 5, 8, 14, 17`$, but not for $`k = 11`$.
3. **Compute further.** Compare excess and deficit on trees with 17 to 20
   vertices, and look for other trees where they differ.
4. **Formalize Theorem 2 in Lean.** Theorem 1 has a Lean proof in the source of
   [5]. Only the counting in the proof of Theorem 2 needs to be added.
5. **Use gracious labelings (Questions G and H).** Look for a greedy procedure
   that beats the bound of Theorem 3 on comets, starting from the labelings in
   [19]. Describe the exceptions to label $`0`$, starting with diameter four.
6. **Watch the claims.** Update the [status table](#variants-and-status) and the
   [adjacent conjectures](#adjacent-conjectures) as [7], [12], [13] and [24] are
   reviewed.

## Reproducing the checks

[`check_graceful.py`](../scripts/graceful-tree-conjecture/check_graceful.py)
reproduces all the computations that this entry reports as ours. It needs
`gentreeg` and `geng` from nauty, compiles
[`search.cpp`](../scripts/graceful-tree-conjecture/search.cpp), and takes about
45 seconds on a Mac with eleven cores.

```sh
brew install nauty
uv run scripts/graceful-tree-conjecture/check_graceful.py
```

It runs the procedure of Theorem 1 and the completion of Theorem 2 from every
edge, in both directions, of every tree with at most 11 vertices, and on 200
larger random trees. The bounds for comets, the table of excesses, and the
exceptions in Proposition 4 come from exhaustive searches. That an exceptional
vertex cannot have label $`0`$ is also confirmed by a constraint solver, both
for graceful and for gracious labelings. The script also applies the
constructions of Propositions 6 and 7 to the labelings that it finds, for every
tree with at most 14 vertices that has one of the required kind. Theorems 1 to 3
and Propositions 4, 6 and 7 are proved by hand, and none of this is formalized
here.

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
28. Edinah K. Gnang, "A proof of the Kotzig–Ringel–Rosa conjecture," preprint
    (2022), [arXiv:2202.03178](https://arxiv.org/abs/2202.03178).
29. Edinah K. Gnang and Michael Peretzian Williams, "A proof of the
    Graham–Sloane conjecture," preprint (2022),
    [arXiv:2201.02240](https://arxiv.org/abs/2201.02240).
