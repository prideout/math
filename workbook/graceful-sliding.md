# Graceful sliding

- [Introduction](#introduction)
- [Research priorities](#research-priorities)
- [Working on one topic](#working-on-one-topic)
- [Topics](#topics)
- [Shared terms](#shared-terms)
- [Results used across topics](#results-used-across-topics)

## Introduction

Write $`[a,b]`$ for the integer interval from $`a`$ to $`b`$. An edge
$`\{i,j\}`$ on $`[0,N]`$ has length $`\lvert i-j\rvert`$. A *gracefully
labeled tree* on these labels uses each length $`1,\ldots,N`$ exactly once.
A *slide* replaces one edge by another of the same length and leaves a tree.
Write $`\mathcal S_N`$ for the graph of these trees and slides.

**Kotzig's sliding conjecture.** *For every $`N\ge1`$, the graph
$`\mathcal S_N`$ is connected.* The question is attributed to Kotzig in
[[1, §1.2.3]][ref]. It concerns all graceful labelings on a fixed label set,
including labelings of different tree shapes. The source project reports
exhaustive verification through **20 vertices** [[2]][ref]. The [spoke
computation](graceful-sliding/computation.md#checking-reflections-and-spokes)
here verifies the conjecture through **25 vertices**. An independent [prefix
computation](graceful-sliding/staircases.md#computing-exact-fibre-components)
gives connectivity through **22 vertices** even with the second-longest edge
held at either of its two positions. The general conjecture remains open.

The edge $`e_c=\{p_c,p_c+c\}`$ of length $`c`$ is represented by its lower
endpoint $`p_c`$. For four vertices the whole slide graph is the path

```math
(0,0,0)\ \longleftrightarrow\ (1,0,0)\
\longleftrightarrow\ (1,1,0)\ \longleftrightarrow\ (2,1,0).
```

The first and last vectors give the stars at 0 and 3. In general, to slide
$`e_c`$, choose a pair of length $`c`$ crossing the cut of $`T-e_c`$. The
unique longest edge $`\{0,N\}`$ stays fixed. For $`N\ge2`$, write $`B`$
for the component of $`T-e_1`$ that avoids the two extremes. The unit pairs
just below $`\min B`$ and just above $`\max B`$ both cross the cut, so a unit
slide is always available.

## Research priorities

For a **proof**, start with [two shapes of lock][singleton] that suffice
by induction, or with swaps of two leaves. For a **counterexample**, look for
a nonconstant binary marking preserved by every slide. Strategies 2 and 3 can
use the same computation. The order favors reductions that cover every least
failure, have few remaining steps and offer a specific case to test.

1. [Leaf swaps](#leaf-swaps). Show that slides and swaps always reach the
   [next spoke at 0][next-spoke], by shrinking two branches.
2. [Singleton locks](#singleton-locks). Try to open [shape 2][shape-two]
   for $`d=N-3`$ by transfers keeping $`d`$ fixed.
3. [Separating invariants](#separating-invariants). After transfers, isolate
   a target coordinate or find a nonzero solution of the exact system.
4. [Paired reflections](#paired-reflections). Simulate a locked pair at
   maximum total depth by ordinary slides.
5. [First split](#first-split). Rule out a marking in which every lock
   separating the marks has two singleton ends.
6. [Extreme leaves](#extreme-leaves). Test whether one extra spoke always
   permits a decrease or an extreme leaf.
7. [Interval growth](#interval-growth). Reach five consecutive labels
   carrying the four shortest edges in every component.
8. [Local minima and stars](#local-minima-and-stars). Find one initial
   interval with few local minima.
9. [Token permutations](#token-permutations). Reach either nested position
   of the longest free edge with a short outer interval.
10. [Homology](#homology). Test links of rank three for a step that
    extends to higher rank.
11. [Doubling](#doubling). Find a way to reach a doubled tree allowing
    temporary increases in the number of even lengths on odd labels.

Revisit this order when a proposed step fails or a reduction removes a
case. A counterexample to a restriction on the slides only rules out
that restriction.

## Working on one topic

The results are split by topic, so that you only need to read this file
and the file of the topic you are working on.

- Each topic file starts with an overview of its results and names the main
  results from other topics that it builds on.
- Follow a link into another topic only for a statement you need, and read
  just that section. `grep -n '^##' FILE` lists the sections of a file with
  their line numbers.
- Put new work in the file of its topic. Before changing a statement, look
  for its uses with `grep -rnF 'FILE.md#SECTION' workbook`, and
  `grep -nF '(#SECTION)'` in its own file.
- When the results change, update the overview of the topic file, and also
  the line in the table below if it no longer fits. Proofs and lists of
  results do not belong in this file.
- The programs are in `scripts/graceful-sliding`. Record what they found
  under `Computational checks` in the file of the topic.
- All files share one numbered [bibliography](graceful-sliding/references.md).
  Add new entries at its end and do not renumber the old ones.

## Topics

### Leaf swaps

A [leaf swap][swaps] exchanges the unit edge at one leaf with the edge at
another. It amounts to opening a lock with **two** singleton ends. If slides
and swaps connect all trees at every order, only these locks remain. The
evidence is strong. With swaps allowed, no class through 13 vertices having a
unit leaf is stuck at its number of spokes at 0, compared with 1,646 classes
for slides alone at that order.

For a proof, add the spokes at 0 from the longest down. If all spokes longer
than $`M`$ are present, [shrink two branches][next-spoke] until $`\{0,M\}`$ can
be added. This works once $`M`$ is a leaf on the unit edge and the branch $`S`$
below the edge of length $`M`$ has at most two labels. It remains to bring
$`M`$ onto the unit edge without enlarging $`S`$, and to shrink a larger
$`S`$. Start with the case of a leaf $`M`$ on a length $`k`$ that does not fit
at the unit leaf.

An alternative is to count the spokes at both ends. The [unit leaf
lemma][unit-lemma] reaches a unit leaf without increasing this count. We would
then have to decrease it by swaps or reach an extreme leaf, starting from the
[restriction on the leaves][swaps] of a class where this fails. In either case
the locks with two singleton ends themselves remain to be opened.

| Topic | Read it for |
| :--- | :--- |
| [Unit edge][unit] | leaf swaps, the next spoke at 0, the evidence, the restriction on leaves |
| [Spokes at the two ends][ends] | the trees $`B_d`$, the unit leaf lemma |

### Singleton locks

At a least failure, some lock missing $`1,d`$ in one of
[two shapes][singleton] has its assignments in different components.
Shape 1 isolates label $`d`$. Shape 2 isolates label 1 and has $`p_j=0`$
for every $`j>d`$. The [staircase argument][shape-two] handles shape 2
when $`N-d\ge d-1`$. The cases $`N-d\in\{1,2\}`$ do not occur. So the first
open case is $`N-d=3`$, where the only length-$`d`$ contact at the other end is
$`\{3,N\}`$.

Use [one auxiliary length][transfer] to open a lock or reduce it to
another. Try keeping $`d`$ fixed for shape 2. For shape 1 allow $`d`$ to
change from the start. The [comparison by shape][shape-counts] explains
the difference. Both shapes must be covered for this proof.

| Topic | Read it for |
| :--- | :--- |
| [Unit edge][unit] | singleton locks, leaf swaps, leaves on lengths 1 and 2, sweeps |
| [Locks][locks] | transfers, active lengths and counts by singleton shape |
| [Movable lengths](graceful-sliding/movable-lengths.md) | which lengths can always slide in a tree |

### Separating invariants

This is the first choice for disproof because a single nonzero solution
of the [exact binary system][exact] certifies disconnection. Sum the lock
columns within each transfer class. For a proof by induction the
[row test][rows] targets just the classes meeting the two shapes above.
Try producing a row combination for one target in shape 1 that survives
fixed-$`d`$ transfers. Keep the other columns and the parallel-position
equations in the calculation.

For a proof using the Combinatorial Nullstellensatz, try pairing terms
within each component to prove that [layers 0 and 1][layers] have equal
parity at each stage. A first split would violate this equality. Summing
over all components loses the distinction we need.

| Topic | Read it for |
| :--- | :--- |
| [Invariants][inv] | flow and row tests, degree bounds and odd counts |
| [Polynomial tests](graceful-sliding/polynomials.md) | signed counts, layers, tests at roots of unity, the coefficient formula, pairing trees in a component |

### Paired reflections

[Allowing two simultaneous reflections][paired] already suffices to reach
an extreme leaf. An edge's depth is its distance from the nearer end,
$`\min(p_d,N-d-p_d)`$. At a least failure, start at maximum total depth
in a component missing the star. Until the first move out, no depth
increase is possible. The exit must be a locked pair, with neither
individual reflection legal. Try to simulate such pairs or reach any
tree with an extreme leaf or greater total depth by ordinary slides.

| Topic | Read it for |
| :--- | :--- |
| [Reflections](graceful-sliding/reflections.md) | reflecting edges about $`N/2`$, terminal classes, extreme leaves by paired reflections, the determinant |
| [Midpoint bands](graceful-sliding/midpoint-bands.md) | trees whose edge midpoints stay close to $`N/2`$ |

### First split

A [first split][split] yields a bad lock missing $`1,m`$ with
$`m=O(\sqrt N)`$. This $`m`$ may differ from the $`d`$ in the singleton
reduction. If **every** lock separating two marks has two singleton ends,
then $`m=2`$. Among separating locks missing 1 and 2, minimize the gap
between the isolated labels $`x<y`$. After reflection if necessary, try
to move the [forced edge][forced] $`\{y-1,N\}`$ off $`N`$ while keeping
$`x,y`$ isolated. A contradiction would force a separating lock with a
larger end, leaving that case to handle.

| Topic | Read it for |
| :--- | :--- |
| [Ends of a bad lock](graceful-sliding/lock-ends.md) | the first obstruction theorem, the shape and size of the two ends, singleton ends |
| [Projection](graceful-sliding/projection.md) | the block test for the longest free edge, extending prescribed edges, skipping a length, the shortest separating run |
| [First obstruction](graceful-sliding/first-obstruction.md) | the $`O(\sqrt N)`$ bound on the first obstruction, separating and packing symbols, intervals meeting every tree |
| [Prescribed positions](graceful-sliding/extensions.md) | intervals of allowed positions, completing a given forest, patterns realized near the star or excluded in a component |

### Extreme leaves

[Monotone reduction][increase] first fails at 26 vertices. Count the
lengths $`d<N`$ whose edges meet either extreme, writing $`S`$ for this
set. Consider each class under slides preserving $`S`$ in which no tree
has an immediate decrease or an extreme leaf. Can we reach either
a smaller count or an extreme leaf without ever exceeding $`|S|+1`$?
Reapplying this at each decrease would suffice by induction. Check all
surviving classes before extending the [search][search] to a larger order.

| Topic | Read it for |
| :--- | :--- |
| [Spokes at the two ends][ends] | a leaf at 0, one extra spoke at 26 vertices, a unit leaf without extra spokes |
| [Extremal trees](graceful-sliding/extremal-trees.md) | lexicographic minima, maxima of the positions, translation traces, many short leaves |
| [Exhaustive verification](graceful-sliding/computation.md) | the checks of the conjecture through 25 vertices, the programs for prefixes, reflections and spokes |

### Interval growth

This route needs two steps. First make the interval
[available][growth-start] for $`m=4`$. Then grow it, or reach the
[known range][growth] $`m\ge C\sqrt N`$. A short path of long-edge
exchanges exists with the unit edge omitted. Find a way to
[lift it][lift] when too few different prefix trees meet the needed
neighborhoods. Shifting a window toward the middle alone does not
increase its size.

| Topic | Read it for |
| :--- | :--- |
| [Interval growth](graceful-sliding/growing-intervals.md) | induction on the short edges, the interval lemma, the $`C\sqrt N`$ growth bound, short paths of long edges, the cubic range |
| [Omitted lengths](graceful-sliding/omissions.md) | the value of a forest, the omission theorem, widening the middle interval |
| [Shifts toward the middle](graceful-sliding/blocked-shifts.md) | the shift theorem, what blocks a shift, at most two classes, simultaneous periods |
| [Longer shifts](graceful-sliding/longer-shifts.md) | shifts with extra labels in the ranges $`m^3`$ to $`m^5`$, periods of a blocking tree, a short edge outside |
| [Edge intervals](graceful-sliding/edge-intervals.md) | nearly nested intervals, overlaps, covering the components of a prefix, arms |

### Local minima and stars

There are several ways to finish from a favorable tree. The missing
step is to reach one in an arbitrary component. Count positive labels
without a smaller neighbor in $`[0,m]`$. The [missing slots theorem][slots]
requires at most $`m^\alpha`$ for fixed $`0<\alpha<1/14`$ and sufficiently
large $`m`$. Try minimizing the count in a component and using the cuts at
those minima to force a better bound at a smaller scale. Success at just
one sufficiently large scale suffices.

| Topic | Read it for |
| :--- | :--- |
| [Local minima](graceful-sliding/local-minima.md) | trees with few labels that have no smaller neighbor |
| [Spokes](graceful-sliding/spokes.md) | sets of spokes that suffice, the consecutive spokes theorem, growing from near an end |
| [Near stars](graceful-sliding/near-stars.md) | double stars, few misplaced edges, up to $`\lambda N/\log N`$ edges missing 0, the branch lemma |

### Token permutations

The [staircase induction][stairs] makes the right target precise. With
the longer edges fixed, reach **either** nested position of length $`m`$.
Test first the case with one outer interval of two labels and the other
of one. The [permutation theorem][thick] needs a much larger outer
interval. Requiring a specified position or keeping every shorter length
internal in order can already fail.

| Topic | Read it for |
| :--- | :--- |
| [Staircases](graceful-sliding/staircases.md) | token maps, the gate induction and its counterexample, the recursion for a prefix, upward trees and descending cycles |
| [Token permutations](graceful-sliding/token-permutations.md) | permuting tokens on an interval with lengths or slots missing, staircases with a linear deficit, few excedances |

### Homology

[Vanishing][homology-test] would prove connectivity. A nonvanishing
group alone would leave the slide question open. The rank-two argument
uses cuts on three contracted vertices. On four, test whether the
[bridge lemma][bridge] and the length constraints force enough small
trees to reduce the problem to finitely many cuts. A proof for one more
rank would still need a way to reach arbitrary rank.

| Topic | Read it for |
| :--- | :--- |
| [Homology](graceful-sliding/homology.md) | the sufficient condition $`\widetilde H_{N-2}(\Delta_N)=0`$, merging parallel edges, repeated lengths, links of rank one |
| [Rank-two links](graceful-sliding/rank-two-links.md) | the computer-assisted theorem for contractions to three vertices |

### Doubling

Halving gives an induction once the odd labels are leaves and every edge
of even length joins even labels. The [obstruction][double] on ten vertices
rules out the monotone approach. First try escaping that obstruction by
a move that extends to larger orders. This ranks last because reaching
this special family imposes many simultaneous restrictions.

| Topic | Read it for |
| :--- | :--- |
| [Doubling](graceful-sliding/doubling.md) | graceful labelings with all internal vertices even, and a halving reduction |

## Shared terms

These terms are used in several topics. The links go to their definitions.
Any other special term is defined in the file that uses it. Some words, such
as *usable*, *layer*, *anchor* and *marked*, have a different meaning in
different sections.

- A *tree* of a forest is a component, possibly a single label. A
  *completion* of a forest is a gracefully labeled tree containing it.
- The *extremes* are the labels 0 and $`N`$, which the edge of length $`N`$
  always joins. The *unit cut* is the partition of the labels obtained by
  deleting $`e_1`$.
- A *spoke* is an edge at the center of a star, usually at 0.
- A [*prefix*](graceful-sliding/staircases.md#staircases-and-token-classes)
  fixes the edges of all lengths above some $`m`$. The other lengths are
  *free*, and the completions of the prefix form its *fibre*. Naming the
  component of each label gives a *word* on $`m+1`$ *symbols*.
- A [*staircase*](graceful-sliding/staircases.md#staircases-and-token-classes)
  is a prefix with $`p_c-p_{c+1}\in\{0,1\}`$ for consecutive fixed lengths.
- The [*token*](graceful-sliding/staircases.md#token-maps) of a component is
  the length of the edge to its parent, with the tree rooted at the component
  of 0 and $`N`$.
- A *unit leaf* is a leaf on the edge of length 1. A [*leaf
  swap*](graceful-sliding/unit-edge.md#swapping-two-leaves) exchanges the unit
  edge at one leaf with the edge at another.
- A [*lock*](graceful-sliding/locks.md#locks-involving-the-unit-edge) is a
  forest missing two lengths whose completions form two classes under slides
  of these lengths alone. Its *ends* are the two components that neither
  length can join to each other. It is
  [*bad*](graceful-sliding/locks.md#which-missing-lengths-could-fail) if the
  two classes lie in different components of $`\mathcal S_N`$. A length $`d`$
  is *active* if some lock missing $`1,d`$ is bad.
- The [*first
  obstruction*](graceful-sliding/lock-ends.md#moving-a-longer-edge) is the
  least $`m`$ such that some prefix with $`m`$ free lengths has completions in
  different components of $`\mathcal S_N`$. For a fixed component $`C`$ it is
  the least $`m`$ with completions [in and
  out](graceful-sliding/first-obstruction.md#a-sublinear-bound-on-the-first-obstruction)
  of $`C`$.
- The *least failure* is the smallest $`N`$ for which $`\mathcal S_N`$ is
  disconnected.
- An interval
  [*covers*](graceful-sliding/edge-intervals.md#covering-the-components-of-a-prefix)
  a forest if it meets every tree of it.
- An interval of $`m+1`$ labels is
  [*available*](graceful-sliding/growing-intervals.md#growing-an-interval) in
  a slide component if some tree in it has its $`m`$ shortest edges on these
  labels. To *grow* is to reach an available interval of $`m+2`$ labels. To
  [*discard*](graceful-sliding/growing-intervals.md#the-remaining-reachability-question)
  an end label is to move on to an interval without it.
- The
  [*value*](graceful-sliding/omissions.md#how-many-short-edges-can-be-prescribed)
  of a forest covered by a suitable interval is the slide component assigned
  to it by its completions.
- A *contact* between two trees is a pair of labels, one in each. Usually
  its length is specified. A *period* is a length without contacts between
  a tree and its complement.

## Results used across topics

These are often cited by name.

| Result | Where |
| :--- | :--- |
| Bridge test for a bad lock | Locks and active lengths, [Which missing lengths could fail?](graceful-sliding/locks.md#which-missing-lengths-could-fail) |
| Projection theorem | The projection test, [The longest free edge](graceful-sliding/projection.md#the-longest-free-edge) |
| Extension theorem | The projection test, [Prescribing many edges](graceful-sliding/projection.md#prescribing-many-edges) |
| Rank surplus | Prescribed positions, [Connectivity from the rank surplus](graceful-sliding/extensions.md#connectivity-from-the-rank-surplus) |
| First obstruction theorem | The ends of a bad lock, [Moving a longer edge](graceful-sliding/lock-ends.md#moving-a-longer-edge) |
| Recursion for a prefix | Staircases and upward trees, [Computing exact fibre components](graceful-sliding/staircases.md#computing-exact-fibre-components) |
| Branch lemma | Near stars, [Growing a branch](graceful-sliding/near-stars.md#growing-a-branch) |
| Adaptive spoke lemma | Sufficient sets of spokes, [Choosing a sparse set around exclusions](graceful-sliding/spokes.md#choosing-a-sparse-set-around-exclusions) |
| Arm lemma | Conditions on the edge intervals, [Choosing arms from representatives](graceful-sliding/edge-intervals.md#choosing-arms-from-representatives) |
| Rank observation | Conditions on the edge intervals, [Comparing consecutive prefixes](graceful-sliding/edge-intervals.md#comparing-consecutive-prefixes) |
| Interval lemma | Interval growth, [One prescribed chord](graceful-sliding/growing-intervals.md#one-prescribed-chord) |
| Exchange of the repeated pair | Interval growth, [Moving the repeated pair](graceful-sliding/growing-intervals.md#moving-the-repeated-pair) |
| Shift theorem | Shifts toward the middle, [Shifting towards the middle](graceful-sliding/blocked-shifts.md#shifting-towards-the-middle) |
| Completion lemma | Omitted lengths, [Forests meeting the interval](graceful-sliding/omissions.md#forests-meeting-the-interval) |
| Exchange lemma | Omitted lengths, [Changing one prescription](graceful-sliding/omissions.md#changing-one-prescription) |
| Omission theorem | Omitted lengths, [Leaving out long lengths](graceful-sliding/omissions.md#leaving-out-long-lengths) |
| Value lemma | Omitted lengths, [How many short edges can be prescribed?](graceful-sliding/omissions.md#how-many-short-edges-can-be-prescribed) |
| Widening theorem | Omitted lengths, [Widening the middle interval](graceful-sliding/omissions.md#widening-the-middle-interval) |
| Bridge lemma for links | Homology, [A test in every rank](graceful-sliding/homology.md#a-test-in-every-rank) |
| Unit leaf lemma | Spokes at the two ends, [A unit leaf without extra spokes](graceful-sliding/extreme-spokes.md#a-unit-leaf-without-extra-spokes) |
| Repeated length theorem | Homology, [Repeating a length](graceful-sliding/homology.md#repeating-a-length) |

[unit]: graceful-sliding/unit-edge.md
[locks]: graceful-sliding/locks.md
[inv]: graceful-sliding/invariants.md
[singleton]: graceful-sliding/unit-edge.md#reduction-to-a-single-leaf
[shape-two]: graceful-sliding/unit-edge.md#the-second-kind-of-lock
[swaps]: graceful-sliding/unit-edge.md#swapping-two-leaves
[next-spoke]: graceful-sliding/unit-edge.md#the-next-spoke-at-0
[unit-lemma]:
  graceful-sliding/extreme-spokes.md#a-unit-leaf-without-extra-spokes
[transfer]: graceful-sliding/locks.md#transferring-a-lock
[shape-counts]:
  graceful-sliding/locks.md#transfers-from-the-two-singleton-shapes
[exact]: graceful-sliding/invariants.md#the-extra-tests-for-parallel-positions
[rows]: graceful-sliding/invariants.md#using-transfers-before-elimination
[layers]: graceful-sliding/polynomials.md#detecting-the-first-obstruction
[paired]:
  graceful-sliding/reflections.md#reaching-an-extreme-leaf-by-paired-reflections
[split]:
graceful-sliding/first-obstruction.md#a-sublinear-bound-on-the-first-obstruction
[forced]: graceful-sliding/lock-ends.md#a-forced-spoke-at-the-shortest-gap
[increase]:
  graceful-sliding/extreme-spokes.md#a-necessary-increase-at-26-vertices
[search]: graceful-sliding/computation.md#stopping-at-an-extreme-leaf
[growth-start]:
  graceful-sliding/growing-intervals.md#the-remaining-reachability-question
[growth]: graceful-sliding/growing-intervals.md#reaching-across-a-gap
[lift]: graceful-sliding/growing-intervals.md#short-paths-of-long-edges
[slots]:
  graceful-sliding/token-permutations.md#permuting-tokens-with-slots-missing
[stairs]: graceful-sliding/staircases.md#staircases-and-token-classes
[thick]:
  graceful-sliding/token-permutations.md#a-larger-range-of-connected-staircases
[homology-test]: graceful-sliding/homology.md#the-homology-reduction
[bridge]: graceful-sliding/homology.md#a-test-in-every-rank
[double]: graceful-sliding/doubling.md#graceful-labelings-by-doubling
[ends]: graceful-sliding/extreme-spokes.md
[ref]: graceful-sliding/references.md
