# From graceful sliding to the Graceful Tree Conjecture

- [What a proof must do](#what-a-proof-must-do)
- [The two most useful transfers](#the-two-most-useful-transfers)
- [Other sliding arguments](#other-sliding-arguments)
- [Recent results on inserting vertices](#recent-results-on-inserting-vertices)
- [Two proposed inductions](#two-proposed-inductions)
- [Counting and rounding](#counting-and-rounding)
- [Polynomial results for a fixed core](#polynomial-results-for-a-fixed-core)
- [Status of the full conjecture](#status-of-the-full-conjecture)
- [Next questions](#next-questions)

## What a proof must do

For a given tree $`T`$ with $`m`$ edges, a graceful order assigns its
vertices the labels $`0,\ldots,m`$ so that the absolute differences on the
edges are $`1,\ldots,m`$, each once. The **Graceful Tree Conjecture**
asks for such an order for every $`T`$. See the [labeling workbook][labels]
for variants, theorems and computations. This entry covers the exact
question and research available on January 2, 2027.

Forget the labels on each vertex of the [slide graph][sliding] to get
a map to tree shapes. The conjecture asks whether that map is onto.
A slide can change the degrees and even the diameter. A proof that two
known labelings are connected already assumes that both shapes occur.
Conversely, the [53-vertex counterexample][example] separates two sets of
**gracefully labeled** trees and gives no missing shape.

Our best use of the sliding work is to **choose the old order for the
part of the target we still have to attach**. The companion files give
proofs. The argument with leaves and the degree-two test put concrete
restrictions on a smallest counterexample. Neither gives a proof for
arbitrary trees.

## The two most useful transfers

1. **Edge intervals.** Let $`I_d`$ be the gaps crossed by the edge of
   length $`d`$. The [edge positions][intervals] give a [linear test][gap]
   for adding any number of siblings at one vertex while retaining the
   old relative order. The crossing lengths must form a final interval,
   with its first term determined by the parent. The gaps to discard are
   precisely the union of $`I_d\setminus I_{d+1}`$. The fully nested
   [staircases][stairs] have no such gaps. For [subdividing an edge][split]
   there can be one break in the interval, and the gap determines the
   edge. Both tests run in linear time for **all** gaps of an order.
2. **Parent choices.** The [doubling construction][double] assigns
   vacant labels and unused lengths to specified parents. For [general
   vacancies][leaves] we can fix the length at each new leaf label and
   use Hall's theorem. Or we can let the lengths vary and allow two
   parents. The attainable counts and their multiplicities then come
   from [independent reflected pairs][pairs]. With many prescribed
   parents and fixed core labels, deciding completion is NP-complete,
   even for a star with [one interval of vacancies][hard], or with
   [one new leaf per parent][distinct]. These are separate reductions.

The [leaf reduction][reduction] only needs a leaf of the smaller tree
whose eccentricity is at least the diameter minus one, specified by
the deletion. The deleted leaves may be arbitrarily numerous. Putting
0 at that vertex suffices. Some vertices can never receive 0.

For example, take two stars with $`a,b\ge1`$ leaves, join their centers
to a new vertex $`c`$ and attach a path of length $`h\ge0`$ at $`c`$.
Call this tree $`H(a,b,h)`$. We prove that a new leaf can be inserted
at [any chosen vertex][arms]. The old order can depend on the vertex.
A repeating six-entry prefix handles long paths when inserting at the
tip. For the first vertex after $`c`$ we use [a construction][halving]
inspired by [Wu, §2][seed].

This family contains Van Bussel's whole proposed list of exceptions
to [0-rotatability][zero]. Using his classification through diameter four
and [the center argument][pure5], we get insertion at **every
vertex through diameter five**. His conjecture would give insertion
at every vertex of every tree. We can also [attach an arbitrary
path][stripped] at any vertex of a tree of diameter at most five and
still insert at any vertex on that path.

For the full family $`H(a,b,h)`$ we [determine exactly][rot] which
vertices can receive 0. Only the tip and vertices equivalent to it
can fail. For the tip itself use the known test at $`h=0`$. This
extends the path result to every $`H(a,b,h)`$.

We can also [allow arbitrary numbers of leaves][cat] along the path
and still insert at its tip. Even when the tip of $`H(a,b,h)`$
cannot have 0, [the preceding vertex][before] can. Thus in a smallest
counterexample we can strip a diameter all the way to the first
vertex with a nonleaf neighbor off that diameter. The core that
remains must have diameter at least six and lie outside the whole
two-star family.

Another family excluded as a core is the [double broom][doubleb].
When the two star centers are at distance at least three, we can
put 0 at **any** vertex. We start with an order where every edge
crosses a particular cut, then put the rest of the tree inside
that cut. The [root lemma][rootb] uses the same rank lists as the
next construction with the roles of inside and outside exchanged.

At [diameter five][d5] each side of the central edge can have many
arms, each a star with a positive number of leaves. Either center can
receive 0. We give proofs for [mixed centers][mix5] and for
[two pure centers][pure5]. Deleting an arm then gives the full
classification of which vertices can receive 0 at diameter five.
Only the tip of a three-edge path on an exceptional two-star
tree can fail. A [grid walk][walk] records how to use one end
each of two intervals,
the available labels and the available lengths. The parity of the
counts matters because retracing a step adds two leaves at one
parent.

Using [two walks][d6] puts 0 at the center of a complete tree
of diameter six when the center has odd degree and the number
of its neighbors with evenly many children is divisible by four.
Here complete means that every leaf is at distance three from
the center. This extends [the case of four pairs][li6] to
arbitrary even sizes and any multiple of four such groups.
A [polynomial identity][pump] lets us enlarge the groups without
losing track of which grandchildren belong to which parent.
The [original conjecture][sd6] for four groups allows earlier
leaves as well.

With odd branching at the root and all its children we can
[put earlier leaves last](graceful-early-leaves.md). This gives
an exact parity test for two passes through the groups. When
the last active grandchild has a single child, we can always
finish if it may [move one or two places](graceful-penultimate.md)
over earlier leaves in its group. A [six-edge construction][example61]
settles the example of an obstruction in [Conjecture 6.1][sd6].
More generally we can put 0 at the center if **each group has
an odd number of active members**. We [stop the return
early](graceful-one-group.md), [reorder whole
groups](graceful-odd-active.md) and, in the [last
case](graceful-two-groups.md), use either end of the interval for
the remaining leaves. We also have the
[even case](graceful-even-active.md), including groups with no active members.
Here Skolem and Langford sequences specify triples of labels for
a transfer. With [groups of size zero](graceful-inactive-groups.md)
we can also allow any odd active sizes in the other groups.

When positive active sizes have both parities, we can
[leave a gap](graceful-middle-gap.md) or
[assign three initial edges](graceful-single-active.md).
Together the [uniform](graceful-unmarked.md) and
[mixed-pair](graceful-mixed-pairs.md) arguments prove Conjecture
6.1 if **in each group of odd active size all active members
have even numbers of children**. The remaining case requires both
a positive even active size and a group of odd active size
containing an active member with an odd number of children.
Here a mark means an odd child count. If some group of even
active size has both marks, all groups of positive even active
size must be mixed pairs and some group of odd active size
must contain both an earlier leaf and a marked member.

For an odd number of grandchildren we can now put 0 at the center
of **every complete diameter-six tree with center degree at least
three**. For [odd degree at least five][balanced] we reverse an entire placement
or move one child so that the last level can start from the other
end. For [even degree][even6] we use a rank calculation over
$`\mathbb F_2`$. At most eight groups suffice to control the
[one parity][last] needed at the final step. With [three or
four groups][small6], we can also use the endpoints of both
intervals for some grandchildren and their leaves before placing
the others.

[Simultaneous placements][res4] also allow [arbitrary height][levels].
For trees whose leaves all have the same depth and whose nonleaf
levels have odd sizes, we give conditions on sibling groups that
put 0 at the root. If at each depth from the second to the last level
of parents the child counts either all have the same parity or
include a mixed family of size at least seven, the construction
works. Allowing [both starting ends][either] lets us use the
same single parity test at every level.

There is also a [three-block argument](graceful-odd-levels.md)
for odd branching above the last two levels. It allows arbitrary
positive counts of leaf children, removing the restriction
modulo four in [Theorem 4(c)][oddref]. A quadratic polynomial
over $`\mathbb F_2`$ tests whether permutations within families
can change the required bit across a run of odd levels.

For a bare path of $`p`$ edges followed by $`t`$ leaves, we have
two **exact tests** if we keep the old labels consecutive and
alternate outside that interval. Alternation is forced if the core
has at least $`p+t-1`$ edges. Let $`d`$ be the attachment label
in either orientation of the core.

- To [finish the tree][broom] with odd $`p`$ it suffices that
  $`p\ge2d+1`$. For even $`p=2q\ge4`$ the test uses both ends of
  the interval $`[0,q+t-1]`$. In particular if $`2\le t\le3q-6`$
  every rank in the interval works.
- To [continue along a caterpillar][terminal] we ask for 0 at the new
  parent. Write $`p=2u+1+e`$, $`e=0,1`$. For $`u\ge1`$ the main
  inequality is $`2u-1\le3^t(2(u+et-d)-1)`$, subject to the
  additional conditions there. Comparing the smallest sums forces
  the factor of three. Replacing an edge by a longer alternating
  path attains it. The [even][even] and [odd][oddpath] one-leaf cases
  start the induction.

These give [necessary conditions][bounds-path] at every position
on the bare path and [farther along][runs]. If the leaves must
go into a gap of an intermediate order, we also have [bounds for
that problem][tail]. For a [single step][star] to the proposed
parent we can use siblings to help restore the group in one gap.

A small threshold also permits [attachment of a whole tree][graft]
in a gap. For $`h\ge3`$ we can add a branching subtree at the tip.
Depending on the threshold, [three or five stars][far] can go there,
with an arbitrary leaf count at one center and equal counts on pairs
of others. The [two-path criterion][sumset] at threshold 3 also gives
examples with [arbitrarily many distinct counts][diff].

There is also a [uniform bound for stars][groups]. At any working
gap of threshold $`k\ge2`$ we can join the parent to **any** number
of new star centers, with arbitrary positive numbers of children,
provided it also gets $`9(k-1)`$ direct leaves. A single star can
need $`k-1`$. If one star has at least $`k`$ children then
$`k+2`$ direct leaves suffice. This gives a second way to
[strip an end of a diameter][third]. The number of leaves
needed at its third vertex is independent of the number of
second vertices and of how many leaves they have.

The disproof gives two warnings. In [all six components][six], no
order admits an insertion extending a diameter, or a subdivision of
**any** edge. And the seven flexible leaves away from the central pair
in the first component give [128 distinct vectors of counts][forest]
at the named core vertices. Even extensive freedom to slide can vanish
when we prescribe these counts. A different order of the same shape
could still work.

There is a limit even if we can reorder all the old vertices. We prove
that [only paths][blocks] allow **every** prescription of leaf counts to
be realized with each group of new siblings consecutive. For a branching
core, a specific choice of counts forces some siblings apart. This is
one reason to work with pairs of labels and permit interleaving.

## Other sliding arguments

The [topic index][topics] and its [bibliography][bib] give the full
statements and sources. Here is how the remaining arguments bear on a
fixed tree.

- **Partial forests.** [Projection][projection] gives a rank test for
  extending prescriptions with one edge per length. [Extensions][extensions]
  even decides whether $`t`$ specified edges below the maximum extend,
  when $`m\ge12t`$, by checking the longest $`t`$ lengths. Failure rules
  out that partial labeling. Success can give a nearly star-shaped tree,
  a poor fit if the target has small maximum degree.
- **Choosing distinct labels and lengths.** A Vandermonde coefficient
  in [invariants][lists] handles requests with lists on one side of
  each parent. A [second coefficient][spare] gives a sufficient test
  with one spare choice. Using [a first moment][cn] of the polynomial
  in the Combinatorial Nullstellensatz, we get the exact exception
  with $`t`$ choices for $`t`$ requests. Both signs occur an odd number
  of times, one parent for each sign, and all lists must be the same
  reflection-invariant set of size $`t`$. With [lists on both
  sides][both] and $`t\ge3`$, $`2t-2`$ choices suffice unless all
  requests offer the same $`t-1`$ lengths.
  The [matching argument for gracious labelings][match] also exploits
  spare choices. Its asymptotic estimates allow losses that the last
  few prescribed leaves cannot afford.
- **Moving leaves.** [Near stars][near], [reflections][reflect] and
  [bands of midpoints][bands] suggest reflection of two leaf labels
  whose sum equals the sum of the two parent labels. This exchanges
  lengths when transferring the pair from one parent to the other.
  To keep a prescription, balance the transfers. The [unit edge][unit]
  can be made pendant, and there are many [movable lengths][movable]
  at bounded degree. Neither specifies the parent required by deletion.
- **Moving branches.** [Spokes][spokes], [token permutations][tokens],
  [growing intervals][grow] and [omissions][omit] let subtrees change
  attachment or leave lengths temporarily unused. For a fixed shape
  one can try this on disjoint copies of the same rooted subtree.
  It is essential to restore the attachment counts for each type.
  Even for leaves, [two completions][cycle] can require arbitrarily
  many simultaneous changes if all intermediate orders must respect
  the data.
- **Obstructions.** The analyses of [locks][locks], [their ends][ends],
  [blocked shifts][blocked], [longer shifts][longer] and the [first
  obstruction][first] exploit a cut with no suitable exchange. They
  suggest looking for periodic sets along a path with fixed ends.
  Minimality of a nongraceful tree gives graceful orders of smaller
  trees. It gives no connectivity or minimality hypothesis about their
  slide graphs.
- **Extremal arguments.** [Extreme spokes][extreme], [extremal
  trees][extremal] and [local minima][minima] optimize within a
  component. Requiring a fixed tree throughout changes the set of
  competitors. Likewise the [computations][compute] through 25 vertices
  concern connectivity among orders already present. The computation
  for [all shapes through 35 vertices][fang] is a different statement.
- **Topology.** [Homology][homology] and [rank-two links][links] study
  forests with distinct lengths. Passing to a particular shape loses
  the freedom to extend these forests. The [polynomial pairing][poly]
  gives a precise warning about cancellation, discussed below.

## Recent results on inserting vertices

**One leaf or a split.** The most directly useful recent paper is
[Exact ranks of interval polynomials with coincident roots, §§5–7][rank]
(December 31). It distinguishes a determinant with one free parameter
from the specialization that gives an ordinary graceful order. At a
leaf the first test forbids short edges crossing the gap. The second
also requires **every** sufficiently long edge to cross. For a split,
deleted lengths divide the new lengths into blocks. Each block must
contain one new length, and the crossing rule applies within that block.
The [gap calculation][gap] gives a direct proof for a block of siblings.
The [subdivision test][split] reconstructs the only possible edge at
each gap. This makes the conditions useful without computing a determinant.

[Signed modular insertion][modular] always adds one leaf with prescribed
parent in a cyclic labeling. At prime modulus, the paper's conversion
back to ordinary labels works for some old order exactly when the parent
can receive 0. The [ordinary construction][arms] succeeds even where this
fails, for example at the tip of $`H(2,1,h)`$ whenever $`2h+13`$ is prime.

**Successive steps.** [Zhang, §§2–3][zhang] shows how the order of
the edge lengths constrains the growth of paths without reordering.
We obtain an [exact linear test][history] for a caterpillar grown
one sibling at a time in successive families. At most two initial
gaps suffice. If any middle round adds just one child, existence
with the initial order free is equivalent to being able to put
0 at the starting parent. Thus we cannot simply iterate a working
gap, even on trees for which we can solve every single step.

[Younso, Theorem 2][cost] instead allows changes to old edges.
In a graceful order on $`N`$ vertices, protect $`p`$ edges and add
$`b`$ vertices, each with a prescribed earlier parent. Under
$`54(b+p)\le N`$, the theorem retains the protected edges and all
but at most $`9b`$ old edges. Exactly $`b`$ old ranks change.
The new vertices get their prescribed neighborhoods. To use this
for a particular tree we would need to recover the lost branches.

**Many leaves.** In [Liu, Theorems 1.1 and 1.7][liu], start with an
$`n`$-vertex core and specify the number of new leaves at **each** vertex.
Either $`N\ge10^{1500}n`$ or $`N\ge37\,000\,000n^2`$ suffices, where
$`N`$ is the final number of edges. [Wu, Proposition 3.2][wu] gives
another sufficient condition. For $`h`$ internal vertices it suffices
that two vertices each have at least $`1568h+2`$ leaf neighbors. Compare
the constructions with [two adjacent anchors][adjacent] or [four
connected anchors][four]. A useful common idea is to choose the internal
labels so that many unused labels occur in interchangeable pairs. The
authors can choose the core labeling, unlike in our hardness results.

A useful device in [Wu, §2][seed] is a set of positive labels whose
differences reproduce the same set with one entry removed. A terminal
vertex with even label $`E`$ can be followed by $`E/2`$ if unused, as
this creates the very same difference. In our [construction][halving]
we build two paths ending in opposite parities and leave a free interval
large enough to guarantee this last step for the even one.

There is also a local application of [Liu, Theorem 1.4][liu]. For a
fixed gap of threshold $`k`$ in a graceful order, it would allow us to
attach any rooted $`s`$-edge tree plus [extra leaves][fill] at the root.
The sufficient number of leaves depends linearly on $`s`$ for fixed
$`k`$, with no dependence on the number of old vertices.

[Dumas][dumas] reports that the fraction of unrooted isomorphism classes
on $`n`$ vertices that fail 0-rotatability is exponentially small. This
would give all the required gap insertions for almost all smaller
shapes. It gives no reason for the trees obtained from a **least**
counterexample to be typical. The [sublinear leaf completion][free]
and [supertree theorem][super] allow choosing where the added edges go.
Deleting them again generally leaves missing labels or lengths.

**Long paths.** [One long connector suffices for graceful tree
subdivisions][connector] (December 31, [Theorem 1 and Corollary 2][connpdf])
joins $`r+1`$ disjoint $`\alpha`$-labelable trees of at most $`b`$ vertices
by $`r`$ paths with disjoint new interiors. The incidence graph is a
tree. Singleton pieces and repeated attachment vertices are allowed.
The paper requires just the longest path to have length at least
$`(2r)^C b`$ for an absolute $`C`$. All other lengths can be arbitrary
positive integers. This extends the scope of the [six-path result][sixpath].

For instance, suppress the degree-two vertices of a tree with $`f\ge2`$
leaves. Its remaining order $`t`$ is at most $`2f-2`$ by the degree
sum. Use these vertices as singleton pieces. Each path in an exception
would have length below $`(2t-2)^C`$, bounding its order by
$`1+(t-1)(2t-2)^C`$. This provides a way to separate long chains
from branching. To **preserve** an already chosen labeling up to
translation, [Wu, Theorem 1.2][wupath] gives a different construction
for one or two sufficiently long pendant paths. The distinction is
important when trying to retain a gap at a particular vertex.

## Two proposed inductions

**Double a smaller tree.** For a tree with a perfect matching, the
[Broersma–Hoede construction][bh] contracts matched pairs, doubles
the smaller labels on one side and reflects them on the other. The
odd lengths come from the matched pairs. This already gives an exact
induction step whenever there is a perfect matching.

[Completing the odd differences of a doubled graceful tree, §5][odd]
allows the even lengths to lie in either parity class. It proposes
choosing a smaller shape $`J`$ of order $`\lceil n/2\rceil`$ for a target
of order $`n`$. Every graceful order of $`J`$, up to complement, should
lift to the target, using direct or reflected projection on odd labels.
This would suffice by induction. The paper reports certificates through
order 16. Its unrestricted greedy theorem only guarantees some shape.
We tried this on the [22-vertex binary tree][double] that defeats the
stricter construction requiring all odd labels to be leaves. **It
works.** Use two four-leaf stars joined through one vertex as the
smaller tree. It has only three orders up to symmetry. We give
[all three lifts][lift] using the reflected convention and [prove that
one fails][direct] under direct projection even if both layers are
available. This separates the two conventions for the same smaller
tree. Another smaller tree might work directly.

**Change one bridge.** [Reconfiguring gracefully labeled trees with
a unit-edge exchange][bridge] proves connectivity when one move may
change the unit edge and one other edge together. That freedom is
different from just swapping two pendant lengths. Section 4 asks for
transfer from one tree shape to another by changing a bridge. Keeping
the length of each named edge can fail even for donors of the spider
with three legs of length two. Keeping the bridge length and the **set**
of lengths on either side is more promising. The reported search
reaches all shapes through order ten from the path. It indexes known
labelings of the target. To turn this into a proof we would need to
construct the new orders from the old ones.

## Counting and rounding

The [determinant transform][det] gives a sum of squares counting the
graceful bijections of one named tree. One nonzero summand would suffice.
For a different signed count, our [pairing theorem][poly] gives zero
in **each** component missing the star, even after fixing all long
positions, short boundary positions and the residues of the other short
positions. Its pairs need not have the same shape. Thus we cannot
deduce positivity for one shape from that signed count, or from the
[total number of labelings][li] over all shapes.

[Fractional graceful labelings][frac] gives the desired multiplicity of
each length in expectation, even with a specified edge at the extremes.
An expectation of one permits zero and two in individual placements.
The linear obstruction to rounding in that paper concerns a different,
signed model. The [bipartite barrier][barrier] in the labeling workbook
also matters. Keeping the two color classes completely separated cannot
work on all trees. The more flexible [gracious labelings][gracious]
avoid that particular obstruction.

## Polynomial results for a fixed core

Our [cross-field review][polynomial] gives a precise obstacle for
the length enumerator of a whole tree. Its coefficients are
nonnegative, yet even for paths there are arbitrarily long edges
of the Newton polytope with **all interior lattice points missing**.
With 0 prescribed at a diameter leaf, even the desired squarefree
monomial can be missing at the midpoint of two supported terms.
An example is the tip of $`H(2,1,h)`$ for $`h\ge2`$. We already
have insertion there by allowing an interior gap.

For the remaining leaves of a fixed labeled core we can work with
a smaller polynomial. Each vacant label must match a different
available length. Give the choice a variable for its parent.
The permanent then has one coefficient per vector of parent counts.

- For the [alternating parent slots][slpol] in the diameter-six
  construction we have a [complete test][res4] for repeatable
  assignments with positive counts in any fixed order. In each
  residue class of positions modulo four count the even entries.
  The four totals must have the same parity, and that suffices.
  The proof uses two independent gap insertions and a third
  identity for increasing the counts. The signed coefficient
  can vanish for arbitrarily long lists with a positive
  permanent coefficient.
- When all remaining children are leaves, we have a [second
  exact test][last] for the same positive counts. The terminal
  matrix has entries on diagonals and antidiagonals. Summing
  its row and column indices modulo two gives a necessary
  condition. A change of width and seven short endings prove
  sufficiency. In particular the order can pass the terminal
  test even when it fails the four-residue test.
- For **three parents**, specify one side for each parent's leaves.
  With a common direction, fractional assignments with the correct
  counts [round exactly][round]. We can forbid individual choices.
  With the directions split, use an [exact test on ladders][ladder].
  It includes parity conditions even when both sides have room.
- The rounding argument also handles [four translations][round]
  under a period and gcd condition. With three or those four the
  count at an integral average is at least the [geometric mean][ent]
  of the counts, with arbitrary positive weights. Dimer models on
  a torus suggest the right coordinates. The elementary proof uses
  potentials in a cyclic polynomial ring and discrete transport.
- With **one leaf each** at arbitrarily many parents in a gap,
  and nonnegative offsets, [a four-column theorem][fourcol] gives
  an exact sum and parity test with one exception. For consecutive
  offset sets starting at zero on both sides, we also obtain
  [all possible next gaps][nextgap] within the new block.
- With **arbitrary numbers** of parents on one side of a gap, let
  $`h`$ be the span of the offsets. At most [a subquadratic number
  of leaves][padding] at offset zero suffices whenever the offsets
  sum to zero. With only one negative offset the bound is linear.
  With two sides, one large count on each side gives [exact
  tests][twoanch] for completion and for keeping a specified gap.
  The thresholds depend on the offsets, independently of the
  multiplicities elsewhere.
- When the centers themselves can still be moved, the
  [weighted Saxton–Yu theorem][sax] gives a [list test][blists].
  We group affine collision equations that have the same slope.
  An independent torus integral gives another test when the
  forbidden slopes come in reciprocal pairs.
- For [entire branches](graceful-branch-transfer.md) we can
  sometimes start with a labeling at threshold 1, change some
  parents and translate all positive labels to fit a prescribed
  gap. Reflection of a Laurent polynomial gives an exact test
  for this move. The quadratic test for odd levels reduces the number of
  choices of pairs to two for a family of unbounded height.

## Status of the full conjecture

The [aiXiv problem page][ai] says “claimed resolved”. Its entry marked
“proves” points to [Toosi's range-relaxed theorem][toosi]. For $`m`$
edges it allows labels up to $`\lfloor(3m-1)/2\rfloor`$. The [later
bound][toosi2] is below $`7m/5`$ for $`m\ge3`$. Both leave room for
unused labels. Neither establishes the Graceful Tree Conjecture.

The [status table][status] separates the finite checks from the large
order claims of [Younso][younso], [Folz][folz] and [Gnang, v4][gnang].
The latter two report Lean proofs. These approaches are related. Gnang
revises an endpoint calculation in the argument of Younso's project.
Folz also bounds the number of edges missed by a single cut by
$`O(f^2/m)`$ for $`f`$ leaves. A cut missing few edges would be useful
here if those edges were the shortest ones and the intended parent
were at the required distance. A bound on their number alone does
not supply either condition.

[Long, version 4][long] gives $`10^{550000}`$ vertices as a sufficient
order using earlier constructions, improving the bound displayed on
[aiXiv][early]. Even accepting the reported proofs and the [unpublished
check through 39 vertices][mw] leaves a large interval. We have compared
the statements and arguments needed here. We have not rebuilt the
outside Lean projects or audited the large-order proofs.

## Next questions

1. **Gap insertion.** For a graceful tree outside [the two-star
   family][arms], and a specified leaf at distance at least the diameter
   minus one from some vertex, can one choose a graceful order admitting
   insertion there? For a smallest counterexample we can assume the
   [stripped core][cat] has diameter at least six, lies outside that
   family, is no [double broom][doubleb] and cannot have 0 at the
   attachment vertex. Can the
   [bounds on attachment
   labels][bounds-path] be contradicted for some diameter end? Either
   general insertion there or a contradiction to those bounds would
   prove the conjecture. Even a counterexample to insertion could
   still admit a different deletion or a new ordering of the vertices.
2. **Prescribed counts.** Try to place the internal vertices so that
   all but two parents can be served while leaving reflected pairs
   with the right parity for those two. The [two-parent test][pairs]
   then gives an exact finish. One can reject a partial choice as soon
   as a forced label or length has no parent, or a required count is
   out of range. Alternatively try to arrange a [single block of
   vacancies][many] with a large count at one parent, or with
   [offsets at most one in absolute value][sixp]. We can test
   whether a further gap survives there and in some cases compute
   [how many terminal leaves][borrow] must be inserted early.
3. **Degree-two vertices.** If a leaf step fails, try suppressing a
   path vertex. The [linear test][split] detects usable edges in one
   order. The missing lemma is how to choose the order for an edge
   specified in advance. For long chains try replacing an entire path
   using the [connector construction][connector].
4. **At the third vertex.** After [removing all the branches of
   depth two on one side][third], can we always force a threshold
   small enough for the available direct leaves? When there are
   none, try varying the last group in the [backwards
   construction][back] to use the leading places for star centers.

[labels]: labeling-conjectures.md
[history]: graceful-histories.md
[zhang]: https://hexagonmath.org/pdf/2612.06295#page=2
[cost]: https://hexagonmath.org/pdf/2612.01856v1#page=3
[groups]: graceful-star-groups.md
[third]: graceful-star-groups.md#the-third-vertex-of-a-diameter
[back]: graceful-star-groups.md#working-backwards
[sax]: ../lean/Saxton/Squarefree.lean
[blists]: graceful-branch-lists.md
[round]: graceful-dimers.md#three-or-four-translations
[ladder]: graceful-ladders.md
[ent]: graceful-entropy.md
[fourcol]: graceful-distinct-parents.md
[nextgap]: graceful-consecutive-parents.md
[polynomial]: graceful-polynomial-methods.md
[padding]: graceful-padding.md
[twoanch]: graceful-two-anchors.md
[sliding]: graceful-sliding.md
[example]: graceful-sliding/counterexample.md#a-component-on-53-vertices
[intervals]: graceful-sliding/edge-intervals.md
[gap]: graceful-gaps.md#which-gaps-work
[graft]: graceful-gaps.md#attaching-a-rooted-tree
[far]: graceful-gaps.md#stars-on-the-far-side-of-the-gap
[fill]: graceful-gaps.md#how-many-extra-leaves-suffice
[blocks]: graceful-gaps.md#keeping-siblings-together
[stairs]: graceful-sliding/staircases.md
[split]: graceful-gaps.md#subdividing-a-prescribed-edge
[double]: graceful-sliding/doubling.md
[lift]: graceful-sliding/doubling.md#a-reflected-doubling-on-22-vertices
[direct]: graceful-sliding/doubling.md#why-direct-projection-fails
[leaves]: graceful-leaf-extensions.md
[pairs]: graceful-leaf-extensions.md#two-parents
[hard]: graceful-leaf-extensions.md#one-interval-of-missing-labels
[distinct]: graceful-leaf-extensions.md#one-new-leaf-per-parent
[reduction]: graceful-gaps.md#a-reduction-to-leaves
[arms]: graceful-gaps.md#two-stars-and-a-path
[stripped]: graceful-gaps.md#a-path-on-a-small-diameter-tree
[cat]: graceful-caterpillars.md#stripping-a-caterpillar
[doubleb]: graceful-double-brooms.md
[rootb]: graceful-double-brooms.md#the-root-of-a-broom
[d5]: graceful-diameter-five.md
[mix5]: graceful-mixed-centers.md
[pure5]: graceful-pure-centers.md
[d6]: graceful-diameter-six.md
[balanced]: graceful-balanced-six.md
[even6]: graceful-even-centers.md
[example61]: graceful-early-leaves.md#the-example-in-the-conjecture
[oddref]: https://arxiv.org/pdf/1402.6570#page=5
[small6]: graceful-small-centers.md
[last]: graceful-slot-terminal.md
[slpol]: graceful-slot-polynomials.md
[res4]: graceful-slot-residues.md
[levels]: graceful-levels.md
[either]: graceful-levels.md#a-choice-of-two-ends
[pump]: graceful-diameter-six.md#inserting-at-different-positions
[li6]: https://doi.org/10.61091/ars169-09
[sd6]: https://arxiv.org/pdf/1403.1564#page=86
[walk]: graceful-center-walks.md
[rot]: graceful-rotations.md#which-vertices-can-receive-zero
[before]: graceful-caterpillars.md#the-vertex-before-the-tip
[tail]: graceful-gap-paths.md#the-question-at-a-leaf
[bounds-path]: graceful-gap-paths.md#a-smallest-counterexample
[star]: graceful-stars.md#the-short-branch
[even]: graceful-even-paths.md#an-even-path-with-leaves
[oddpath]: graceful-odd-paths.md#the-attachment
[broom]: graceful-brooms.md#the-extension-theorem
[terminal]: graceful-terminal-zero.md#a-criterion-for-continuing-the-path
[runs]: graceful-caterpillars.md#any-intervening-run-without-side-branches
[sumset]: graceful-nullstellensatz.md#filling-an-interval
[diff]: graceful-nullstellensatz.md#distinct-counts-at-the-tip
[cn]: graceful-nullstellensatz.md#the-only-obstruction
[both]: graceful-nullstellensatz.md#lists-on-both-sides
[many]: graceful-mixed-gaps.md#two-sides-of-a-cut
[sixp]: graceful-six-parents.md#both-sides-of-a-gap
[borrow]: graceful-mixed-gaps.md#using-some-of-the-terminal-leaves-early
[halving]: graceful-gaps.md#finishing-the-case-of-large-stars
[seed]: https://aixiv.online/pdf/2612.04431v1#page=2
[zero]: labeling-conjectures.md#zero-at-a-chosen-vertex
[six]: graceful-gaps.md#gaps-in-the-six-slide-components
[forest]: graceful-leaf-extensions.md#keeping-the-length-at-each-leaf
[topics]: graceful-sliding.md#topics
[bib]: graceful-sliding/references.md
[projection]: graceful-sliding/projection.md#prescribing-many-edges
[extensions]: graceful-sliding/extensions.md#completing-a-prescribed-forest
[lists]: graceful-sliding/invariants.md#choosing-distinct-endpoints-and-lengths
[spare]: graceful-leaf-extensions.md#one-spare-choice
[match]: ../notes/0014/asymptotic-gracious-labelings.md#matching
[near]: graceful-sliding/near-stars.md
[reflect]: graceful-sliding/reflections.md
[bands]: graceful-sliding/midpoint-bands.md
[unit]: graceful-sliding/unit-edge.md
[movable]: graceful-sliding/movable-lengths.md
[spokes]: graceful-sliding/spokes.md
[tokens]: graceful-sliding/token-permutations.md
[grow]: graceful-sliding/growing-intervals.md
[omit]: graceful-sliding/omissions.md
[cycle]: graceful-leaf-extensions.md#how-many-leaves-must-change-together
[locks]: graceful-sliding/locks.md
[ends]: graceful-sliding/lock-ends.md
[blocked]: graceful-sliding/blocked-shifts.md
[longer]: graceful-sliding/longer-shifts.md
[first]: graceful-sliding/first-obstruction.md
[extreme]: graceful-sliding/extreme-spokes.md
[extremal]: graceful-sliding/extremal-trees.md
[minima]: graceful-sliding/local-minima.md
[compute]: graceful-sliding/computation.md
[fang]: https://arxiv.org/abs/1003.3045
[homology]: graceful-sliding/homology.md
[links]: graceful-sliding/rank-two-links.md
[poly]: graceful-sliding/polynomials.md#pairing-trees-within-a-component
[rank]: https://hexagonmath.org/pdf/2612.13300v1#page=5
[modular]: https://aixiv.online/abs/2612.04386
[liu]: https://arxiv.org/pdf/2612.24069#page=4
[wu]: https://aixiv.online/pdf/2612.04431v1#page=6
[adjacent]: https://aixiv.online/abs/2612.04355
[four]: https://aixiv.online/abs/2612.03513
[dumas]: https://aixiv.online/pdf/2612.03218v2
[free]: https://aixiv.online/abs/2612.04559
[super]: labeling-conjectures.md#completing-to-a-graceful-tree
[connector]: https://aixiv.online/abs/2612.13562
[connpdf]: https://hexagonmath.org/pdf/2612.12998v1#page=1
[sixpath]: https://aixiv.online/abs/2612.04312
[wupath]: https://aixiv.online/pdf/2612.04431v1#page=1
[bh]: labeling-conjectures.md#an-equivalent-form
[odd]: https://hexagonmath.org/pdf/2612.01814v1#page=5
[bridge]: https://hexagonmath.org/pdf/2612.01471v1#page=3
[det]: https://aixiv.online/abs/2612.04656
[li]: https://arxiv.org/abs/2610.34877
[frac]: https://aixiv.online/abs/2612.05927
[barrier]: labeling-conjectures.md#a-barrier-for-bipartite-labelings
[gracious]: labeling-conjectures.md#gracious-labelings
[ai]: https://aixiv.online/problems/graceful-tree-conjecture
[toosi]: https://aixiv.online/abs/2612.04417
[toosi2]: https://aixiv.online/abs/2612.06508
[status]: labeling-conjectures.md#variants-and-status
[younso]: https://hexagonmath.org/2612.01789v4
[folz]: https://github.com/Altifina-Dev/graceful-tree-lean
[gnang]: https://arxiv.org/abs/2202.03178v4
[long]: https://hexagonmath.org/2612.09063v4
[early]: https://aixiv.online/abs/2612.11330
[mw]: https://mathworld.wolfram.com/GracefulTreeConjecture.html
