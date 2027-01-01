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
including labelings of different tree shapes.

**The conjecture is false.** The [counterexample][counter] on **53
vertices** gives a whole component of $`1\,024`$ trees missing the
star at 0. The [Lean proof](../lean/GracefulSliding/Counterexample.lean)
checks disconnection for the graph defined above.

The [Graceful Tree Conjecture](graceful-tree-conjecture.md) asks whether
each tree shape occurs at least once. The [labeling
workbook](labeling-conjectures.md) uses the edge intervals and parent
choices here to study how to extend a prescribed tree.

The source project reports exhaustive verification through **20
vertices** [[2]][ref]. The [spoke
computation](graceful-sliding/computation.md#checking-reflections-and-spokes)
here verifies the conjecture through **25 vertices**. An independent [prefix
computation](graceful-sliding/staircases.md#computing-exact-fibre-components)
gives connectivity through **22 vertices** even with the second-longest edge
held at either of its two positions. Thus the least failure satisfies
$`25\le N\le52`$, or **26 to 53 vertices**.

The edge $`e_c=\{p_c,p_c+c\}`$ of length $`c`$ is represented by its lower
endpoint $`p_c`$. For four vertices the whole slide graph is the path

```math
(0,0,0)\ \longleftrightarrow\ (1,0,0)
\ \longleftrightarrow\ (1,1,0)\ \longleftrightarrow\ (2,1,0).
```

The first and last vectors give the stars at 0 and 3. In general, to slide
$`e_c`$, choose a pair of length $`c`$ crossing the cut of $`T-e_c`$. The
unique longest edge $`\{0,N\}`$ stays fixed. For $`N\ge2`$, write $`B`$
for the component of $`T-e_1`$ that avoids the two extremes. The unit pairs
just below $`\min B`$ and just above $`\max B`$ both cross the cut, so a unit
slide is always available.

## Research priorities

Start with [the counterexample](#counterexample). The earlier
approaches below still give positive results and restrictions on
disconnected graphs. Three questions remain particularly relevant.

1. What is the least failure? Can one shorten the [branches][construct]
   or show that a small counterexample would have to use a different
   kind of [lock](#first-split)?
2. Which other orders admit disconnected graphs? The construction
   uses only two labels for the unit leaf. Can one pack the remaining
   labels and lengths into branches in a uniform way?
3. Do slides together with [unit swaps](#leaf-swaps) connect every
   graph? A positive answer to [claim A][unit-swaps] would describe
   how to pass between components. Claim B, which asks to realize
   those swaps by slides alone, fails.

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

### Counterexample

The construction assigns a parent length to each nonzero label.
Edge lengths increase on paths to the root. At a cut, the possible
replacement edges that use a proper descendant stay inside the
branch, with one exception near the middle.
[Varying four leaves][vary] gives at least **seven components** at
$`N=52`$.

| Topic | Read it for |
| :--- | :--- |
| [Counterexample][counter] | the two permutations, the cut proof, the component, the construction, failed reductions, the checker and the Lean theorem |

### Staircase induction

With the longer edges fixed as a [staircase][stairs], the induction
asks to reach **either** nested position of the longest free length
$`m`$. This [fails][failed-stair] even with just the two longest edges
fixed. The example has $`L=1`$, $`R=2`$, $`m=50`$. Neither the
[pulling and fixed edge claims][pulling-left] nor the [clearing
claim][outer] hold in general.

The [pulling theorem][pulling] does this by slides along a chain of disjoint
branches. Every tree has a sequence of branches that leads to a target tree. It
is a chain for more than 90 percent of the trees in the [tests][pulling-check],
and a few slides lead to such a tree from nearly all others. The
difficulty is a sequence where one branch contains an earlier one.
Sometimes we can [turn][turning] such a branch. In all tests it was enough to
slide edges shorter than $`m`$ until an end label is below the longest free
edge, and nearly always to move only [branches with an end label][end-slides].

A good measure of progress is the size of the [branch below the longest free
edge][enlarge]. Short moves enlarge this branch or bring in an end label. They
are [not always enough][no-growth], even for $`N=26`$. But the trees that
cannot grow by one slide at a time are rare, and most of them have the same
*main shape*. For this shape we know [no exception][growth-check] in the
critical cases.

All [wide staircases][wide], with $`L+R\ge m-2`$ outer labels, have
**connected fibres**. We can [prune][prune] a branch to a star and
[move][move-branch] a short edge by its own length. The [two shortest
edges][two-short] then let the longest free edge move toward an end.
A [star at that end][end-star] and a [unit edge argument][one-side]
cover the case where one outer interval has at least $`m-4`$ labels.
This leaves $`m\ge15`$ and $`N\le2m-4`$ in the induction at a least
failure. For [deficit][larger-deficits] $`m-2-(L+R)`$ equal to
[one][one-exception] or [two][two-exceptions], fibres are connected
if $`L,R\ge10`$.
The [permutation theorem][thick] allows a linear deficit for sufficiently
large $`m`$.

The induction on [smaller outer intervals][outer] encounters exactly
the case of one label on the left and two on the right above.
For wide staircases the branch can always grow in our [tests][clear-check].
A solver [proves][few] this for all $`m`$ if at most six labels are
outside the branch. We can often shorten a [chain][end-chains] from
an end label.

For **any** outer intervals the branch reaches the end label $`m`$ unless some
free length greater than $`R`$ is [*bad*][bad-lengths]. In the tests we can
always remove the longest bad length if $`m`$ is a child of the root.

| Topic | Read it for |
| :--- | :--- |
| [Staircases](graceful-sliding/staircases.md) | token maps, pulling an end label home, the gate induction and its counterexample, the recursion for a prefix, upward trees and descending cycles |
| [Token permutations](graceful-sliding/token-permutations.md) | permuting tokens on an interval with lengths or slots missing, staircases with a linear deficit, few excedances |

### Leaf swaps

A [unit swap][swaps] exchanges the unit edge at one leaf with the edge
at another. It amounts to opening a lock missing 1 with **two**
singleton ends. The conjecture [splits into two claims][unit-swaps].

- *Claim A (open).* Slides and unit swaps connect all trees. Remove a
  unit leaf and treat its label as a [movable hole][hole]. The [descent
  claim][descent] asks to lower an edge without raising a longer one. At
  most two moves were needed for all trees with $`N\le12`$ and in all [random
  tests][hole-check]. If no single move does this, a [chain of
  branches][chains] gives the longest missing spoke at 0, or one of [three other
  ways][descent-ways] works. With at most one more slide these settle every tree
  in the tests. [What is left][descent-left] is to show that they always do. We
  only need the spokes longer than $`N/2`$. Another route [keeps all spokes at
  0][good].
- *Claim B (false).* Slides can make every unit swap. The
  [two lemmas][unit-locks] increase the other missing length $`e`$ or
  bring the singletons closer together in many cases. A [lock with
  singletons 25 and 27][failed-lock] refutes the [order claim][order]
  for $`d=1`$. Even allowing swaps across all earlier locks cannot
  open this one.

Two related approaches also use swaps.

- Add the spokes at 0 from the longest down, with swaps of any two leaves. If
  all spokes longer than $`M`$ are present, [shrink two branches][next-spoke]
  until $`\{0,M\}`$ can be added. The [exchange theorem][exchange] exchanges a
  leaf with a whole branch if every label of the branch takes every length in
  it. This approach allows more swaps than claim A.
- Open every lock by swaps with the unit edge and slides of [at most six
  lengths][unit-swaps]. For two singleton ends this works if the third tree has
  a unit leaf that is not one of [four kinds of labels][unit-leaves]. A cut that
  [exchanges a leaf and a branch][cut-exchange] is the main tool, and [some
  cases][swaps-left] are left. The [tests][swap-check] found no exception.

Test such claims also on trees close to a star and on trees with few leaves.
Random trees can miss failures there.

An alternative is to count the spokes at both ends. The [unit leaf
lemma][unit-lemma] reaches a unit leaf without increasing this count. We would
then have to decrease it by swaps or reach an extreme leaf, starting from the
[restriction on the leaves][swaps] of a class where this fails.

| Topic | Read it for |
| :--- | :--- |
| [Unit edge][unit] | leaf swaps, locks with two singleton ends, swaps with the unit edge, trees with a hole, the next spoke at 0, the exchange theorem, the evidence, the restriction on leaves |
| [Spokes at the two ends][ends] | the trees $`B_d`$, the unit leaf lemma |

### Singleton locks

At a least failure, some lock missing $`1,d`$ in one of
[two shapes][singleton] has its assignments in different components.
Shape 1 isolates label $`d`$. Shape 2 isolates label 1 and has $`p_j=0`$
for every $`j>d`$. The [staircase argument][shape-two] handles shape 2
when $`N-d\ge d-1`$. The cases $`N-d\in\{1,2\}`$ do not occur. So the first
open case is $`N-d=3`$, where the only length-$`d`$ contact at the other end is
$`\{3,N\}`$.

A [transfer][transfer] uses one auxiliary length to open a lock or
reduce it to another. The [comparison by shape][shape-counts]
explains the difference between keeping $`d`$ fixed and allowing it to
change. There is a [bad lock of shape 1][failed-lock] for $`N=52`$.

| Topic | Read it for |
| :--- | :--- |
| [Unit edge][unit] | singleton locks, leaf swaps, leaves on lengths 1 and 2, sweeps |
| [Locks][locks] | transfers, active lengths and counts by singleton shape |
| [Movable lengths](graceful-sliding/movable-lengths.md) | which lengths can always slide in a tree |

### Separating invariants

The indicator of each [constructed component][vary] gives a
nonconstant binary marking preserved by every slide, hence a solution
of the [exact binary system][exact]. The [row test][rows] targets
particular classes after transfers. The [parities of layers 0 and
1][layers] detect a first split only if we keep track of components.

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
individual reflection legal. An [explicit pair][other] at lengths 10
and 43 cannot be simulated by ordinary slides.

| Topic | Read it for |
| :--- | :--- |
| [Reflections](graceful-sliding/reflections.md) | reflecting edges about $`N/2`$, terminal classes, extreme leaves by paired reflections, the determinant |
| [Midpoint bands](graceful-sliding/midpoint-bands.md) | trees whose edge midpoints stay close to $`N/2`$ |

### First split

A [first split][split] yields a bad lock missing $`1,m`$ with
$`m=O(\sqrt N)`$. This $`m`$ may differ from the $`d`$ in the singleton
reduction. If **every** lock missing 1 that separates two marks has
two singleton ends, then $`m=2`$. The [counterexample][failed-lock]
realizes this case and disproves the [forest claim][forest-claim].
A shortest gap forces a [specified spoke][forced] and excludes
[many cuts][cuts] of the remaining tree. The [projection][project-single]
keeps prefixes with at most one isolated label. [Maximizing the
spokes][max-spokes] leaves a single tree of long edges with short
branches. With a [longest staircase][singleton-cuts] in one mark,
every unit cut in that family must isolate a label among the
[middle ten][mid-ten] labels. [Removing this prefix][remove-stairs]
gives the same restriction on the whole mark opposite the star. A
[walk through the middle][walk-middle] then forces the positions of
lengths 2, 3 and 4 up to reflection.

| Topic | Read it for |
| :--- | :--- |
| [Ends of a bad lock](graceful-sliding/lock-ends.md) | the first obstruction theorem, the shape and size of the two ends, singleton ends |
| [Projection](graceful-sliding/projection.md) | the block test for the longest free edge, extending prescribed edges, skipping a length, the shortest separating run |
| [First obstruction](graceful-sliding/first-obstruction.md) | the $`O(\sqrt N)`$ bound on the first obstruction, separating and packing symbols, intervals meeting every tree |
| [Prescribed positions](graceful-sliding/extensions.md) | intervals of allowed positions, completing a given forest, patterns realized near the star or excluded in a component |

### Extreme leaves

[Monotone reduction][increase] first fails at 26 vertices. Count the
lengths $`d<N`$ whose edges meet either extreme, writing $`S`$ for this
set. One extra spoke suffices for the class of 32 trees found by
the [search][search] at 26 vertices. In the [new component][other]
both extremes have several fixed spokes, and $`S`$ cannot change at all.

| Topic | Read it for |
| :--- | :--- |
| [Spokes at the two ends][ends] | a leaf at 0, one extra spoke at 26 vertices, a unit leaf without extra spokes |
| [Extremal trees](graceful-sliding/extremal-trees.md) | lexicographic minima, maxima of the positions, translation traces, many short leaves |
| [Exhaustive verification](graceful-sliding/computation.md) | the checks of the conjecture through 25 vertices, the programs for prefixes, reflections and spokes |

### Interval growth

At a least failure the [growth theorem][growth] applies to an
[available interval][growth-start] for $`m\ge C\sqrt N`$. A short
path of long-edge exchanges exists with the unit edge omitted, under
conditions for [lifting it][lift] back to trees. In the [example on
53 vertices][other] there is no available interval for any
$`2\le m\le51`$.

| Topic | Read it for |
| :--- | :--- |
| [Interval growth](graceful-sliding/growing-intervals.md) | induction on the short edges, the interval lemma, the $`C\sqrt N`$ growth bound, short paths of long edges, the cubic range |
| [Omitted lengths](graceful-sliding/omissions.md) | the value of a forest, the omission theorem, widening the middle interval |
| [Shifts toward the middle](graceful-sliding/blocked-shifts.md) | the shift theorem, what blocks a shift, at most two classes, simultaneous periods |
| [Longer shifts](graceful-sliding/longer-shifts.md) | shifts with extra labels in the ranges $`m^3`$ to $`m^5`$, periods of a blocking tree, a short edge outside |
| [Edge intervals](graceful-sliding/edge-intervals.md) | nearly nested intervals, overlaps, covering the components of a prefix, arms |

### Local minima and stars

There are several ways to reach the star from a favorable tree.
Count positive labels without a smaller neighbor in $`[0,m]`$. The
[missing slots theorem][slots] requires at most $`m^\alpha`$ for fixed
$`0<\alpha<1/14`$ and sufficiently large $`m`$. Such criteria restrict
which trees can occur in components away from the star.

| Topic | Read it for |
| :--- | :--- |
| [Local minima](graceful-sliding/local-minima.md) | trees with few labels that have no smaller neighbor |
| [Spokes](graceful-sliding/spokes.md) | sets of spokes that suffice, the consecutive spokes theorem, growing from near an end |
| [Near stars](graceful-sliding/near-stars.md) | double stars, few misplaced edges, up to $`\lambda N/\log N`$ edges missing 0, the branch lemma |

### Homology

The [homology reduction][homology-test] bounds the number of
components by one plus the dimension of a homology group. The
[counterexample][vary] forces dimension at least six for
$`N=52`$. The [bridge lemma][bridge] and the rank-two argument give
vanishing in some links.

| Topic | Read it for |
| :--- | :--- |
| [Homology](graceful-sliding/homology.md) | the sufficient condition $`\widetilde H_{N-2}(\Delta_N)=0`$, merging parallel edges, repeated lengths, links of rank one |
| [Rank-two links](graceful-sliding/rank-two-links.md) | the computer-assisted theorem for contractions to three vertices |

### Doubling

Halving gives an induction once the odd labels are leaves and every edge
of even length joins even labels. The [obstruction][double] on ten vertices
rules out the monotone approach. In the [new component][other] the
edge of length 2 stays on odd labels under arbitrary slides.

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

[counter]: graceful-sliding/counterexample.md
[construct]: graceful-sliding/counterexample.md#how-to-build-the-branches
[vary]: graceful-sliding/counterexample.md#a-component-on-53-vertices
[failed-lock]: graceful-sliding/counterexample.md#consequences-for-locks
[failed-stair]: graceful-sliding/counterexample.md#the-staircase-that-fails
[other]: graceful-sliding/counterexample.md#other-obstructions
[unit]: graceful-sliding/unit-edge.md
[locks]: graceful-sliding/locks.md
[inv]: graceful-sliding/invariants.md
[singleton]: graceful-sliding/unit-edge.md#reduction-to-a-single-leaf
[shape-two]: graceful-sliding/unit-edge.md#the-second-kind-of-lock
[swaps]: graceful-sliding/unit-edge.md#swapping-two-leaves
[unit-locks]: graceful-sliding/unit-edge.md#locks-missing-length-1
[order]: graceful-sliding/unit-edge.md#which-order-works
[unit-swaps]: graceful-sliding/unit-edge.md#only-swaps-with-the-unit-edge
[hole]: graceful-sliding/unit-edge.md#a-tree-with-a-hole
[descent]: graceful-sliding/unit-edge.md#descending-one-edge-at-a-time
[chains]: graceful-sliding/unit-edge.md#chains-of-branches
[descent-ways]: graceful-sliding/unit-edge.md#other-ways-to-descend
[descent-left]: graceful-sliding/unit-edge.md#what-is-left-of-claim-a
[good]: graceful-sliding/unit-edge.md#good-leaves
[hole-check]: graceful-sliding/unit-edge.md#checking-trees-with-a-hole
[cut-exchange]: graceful-sliding/unit-edge.md#exchanging-through-a-cut
[unit-leaves]:
  graceful-sliding/unit-edge.md#which-unit-leaves-open-the-lock
[swaps-left]:
  graceful-sliding/unit-edge.md#what-is-left-of-the-unit-swap-claim
[swap-check]:
  graceful-sliding/unit-edge.md#checking-swaps-with-the-unit-edge
[next-spoke]: graceful-sliding/unit-edge.md#the-next-spoke-at-0
[exchange]: graceful-sliding/unit-edge.md#exchanging-a-leaf-with-a-branch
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
[cuts]:
  graceful-sliding/lock-ends.md#cuts-of-the-third-tree-that-cannot-occur
[forest-claim]: graceful-sliding/lock-ends.md#forests-missing-length-1
[project-single]: graceful-sliding/lock-ends.md#at-most-one-isolated-label
[max-spokes]: graceful-sliding/lock-ends.md#the-longest-missing-spoke
[singleton-cuts]: graceful-sliding/lock-ends.md#every-unit-cut-isolates-a-label
[mid-ten]: graceful-sliding/lock-ends.md#the-first-five-leaf-positions
[remove-stairs]: graceful-sliding/lock-ends.md#removing-the-fixed-prefix
[walk-middle]: graceful-sliding/lock-ends.md#walking-the-isolated-label-through-the-middle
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
[pulling]: graceful-sliding/staircases.md#pulling-an-end-label-home
[pulling-left]:
  graceful-sliding/staircases.md#what-is-left-of-the-staircase-induction
[pulling-check]: graceful-sliding/staircases.md#checking-chains
[turning]: graceful-sliding/staircases.md#turning-a-nested-branch
[end-slides]:
  graceful-sliding/staircases.md#slides-along-the-paths-of-the-end-labels
[enlarge]:
  graceful-sliding/staircases.md#enlarging-the-branch-of-the-longest-free-edge
[growth-check]: graceful-sliding/staircases.md#checking-growth
[no-growth]: graceful-sliding/staircases.md#trees-without-growth
[outer]: graceful-sliding/staircases.md#smaller-outer-intervals
[wide]: graceful-sliding/staircases.md#wide-staircases
[few]: graceful-sliding/staircases.md#few-labels-outside-the-branch
[end-chains]: graceful-sliding/staircases.md#chains-of-an-end-label
[bad-lengths]: graceful-sliding/staircases.md#bad-lengths
[prune]: graceful-sliding/staircases.md#pruning-a-branch
[move-branch]: graceful-sliding/staircases.md#moving-a-branch-by-its-own-length
[two-short]: graceful-sliding/staircases.md#using-the-two-shortest-edges
[one-exception]: graceful-sliding/staircases.md#one-exceptional-label
[two-exceptions]: graceful-sliding/staircases.md#two-exceptional-labels
[larger-deficits]: graceful-sliding/staircases.md#larger-deficits
[end-star]: graceful-sliding/staircases.md#a-star-at-the-end-label
[one-side]: graceful-sliding/staircases.md#one-label-on-the-other-side
[clear-check]: graceful-sliding/staircases.md#checking-clearing-and-hooks
[thick]:
  graceful-sliding/token-permutations.md#a-larger-range-of-connected-staircases
[homology-test]: graceful-sliding/homology.md#the-homology-reduction
[bridge]: graceful-sliding/homology.md#a-test-in-every-rank
[double]: graceful-sliding/doubling.md#graceful-labelings-by-doubling
[ends]: graceful-sliding/extreme-spokes.md
[ref]: graceful-sliding/references.md
