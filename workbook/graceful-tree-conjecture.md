# From graceful sliding to the Graceful Tree Conjecture

- [What a proof must do](#what-a-proof-must-do)
- [The two most useful transfers](#the-two-most-useful-transfers)
- [Other sliding arguments](#other-sliding-arguments)
- [Recent results on inserting vertices](#recent-results-on-inserting-vertices)
- [Two proposed inductions](#two-proposed-inductions)
- [Counting and rounding](#counting-and-rounding)
- [Status of the full conjecture](#status-of-the-full-conjecture)
- [Next questions](#next-questions)

## What a proof must do

For a given tree $`T`$ with $`m`$ edges, a graceful order assigns its
vertices the labels $`0,\ldots,m`$ so that the absolute differences on the
edges are $`1,\ldots,m`$, each once. The **Graceful Tree Conjecture**
asks for such an order for every $`T`$. See the [labeling workbook][labels]
for variants, theorems and computations. This entry covers the exact
question and research available on January 1, 2027.

Forget the labels on each vertex of the [slide graph][sliding] to get
a map to tree shapes. The conjecture asks whether that map is onto.
A slide can change the degrees and even the diameter. A proof that two
known labelings are connected already assumes that both shapes occur.
Conversely, the [53-vertex counterexample][example] separates two sets of
**gracefully labeled** trees and gives no missing shape.

Our best use of the sliding work is to **choose the old order for the
part of the target we still have to attach**. Two companion files give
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
0 at that vertex suffices. We can also insert at [every leaf of the
two stars with a path][arms], including every tree in Van Bussel's
proposed exception list for [0-rotatability][zero]. A repeating six-step
path construction keeps the insertion gap available. In particular,
the known obstructions to assigning 0 do not obstruct this induction.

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
  each parent. Our [refinement][spare] for $`t`$ requests needs lists
  of size $`t`$ and in one parity case just one extra choice. Use it
  after excluding lengths already taken, while enough labels remain.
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
   insertion there? A positive answer proves the conjecture. A failure
   would rule out that induction without disproving gracefulness.
2. **Prescribed counts.** Try to place the internal vertices so that
   all but two parents can be served while leaving reflected pairs
   with the right parity for those two. The [two-parent test][pairs]
   then gives an exact finish. One can reject a partial choice as soon
   as a forced label or length has no parent, or a required count is
   out of range.
3. **Degree-two vertices.** If a leaf step fails, try suppressing a
   path vertex. The [linear test][split] detects usable edges in one
   order. The missing lemma is how to choose the order for an edge
   specified in advance. For long chains try replacing an entire path
   using the [connector construction][connector].

[labels]: labeling-conjectures.md
[sliding]: graceful-sliding.md
[example]: graceful-sliding/counterexample.md#a-component-on-53-vertices
[intervals]: graceful-sliding/edge-intervals.md
[gap]: graceful-gaps.md#which-gaps-work
[blocks]: graceful-gaps.md#when-can-siblings-always-stay-together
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
