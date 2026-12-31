# Omitted lengths

- [Overview](#overview)
- [Fixing a bounded number of short
  edges](#fixing-a-bounded-number-of-short-edges)
- [Leaving out long lengths](#leaving-out-long-lengths)
- [Omissions beyond the middle interval](#omissions-beyond-the-middle-interval)
- [Widening the middle interval](#widening-the-middle-interval)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

Take an interval of $`m+2`$ labels and a forest, mostly of lengths above
$`m`$, whose trees all meet it. The [omission
theorem](#leaving-out-long-lengths) assigns a slide component to the forest,
called its value, even when a small number of suitable lengths above $`m`$ are
missing. Changing one edge preserves the value.

A [lift using another
length](#when-the-omitted-length-has-no-available-position) works even for
projected forests without a completion.

A [stronger omission theorem](#omissions-beyond-the-middle-interval) at the
middle allows us to leave out even some lengths too long to touch the
interval. We can [repeat this enlargement](#widening-the-middle-interval) out
to a distance of order $`m^2`$. To handle many new lengths at once we locate a
deletion that raises several ranks simultaneously, using a recurrence for sums
of periodic words.

**Builds on** the [interval lemma](growing-intervals.md#one-prescribed-chord),
the [arm lemma](edge-intervals.md#choosing-arms-from-representatives), the
[rank observation](edge-intervals.md#comparing-consecutive-prefixes) and the
[extension theorem](projection.md#prescribing-many-edges).

## Fixing a bounded number of short edges

Here is a way to use the whole label set for the short positions,
even while working with a selected completion on an interval. It
also lets us change a long edge using just **one** suitable contact
to a distant tree. Throughout, $`c=m+1`$, $`N\ge2m`$ and
$`W=[a,a+c]`$. Use local coordinates $`0,\ldots,c`$ in $`W`$.

### Forests meeting the interval

Fix a constant $`B`$ and take $`m`$ sufficiently large in terms of
$`B`$. Let $`F`$ be a forest with one edge of every length
$`c,\ldots,N`$, and one of each of at most $`B`$ prescribed
lengths in $`[2,m]`$. Suppose **every tree of $`F`$ meets $`W`$**.
Call a completion close to the star if it contains all but
$`O(1)`$ spokes $`\{0,i\}`$ for $`1\le i\le m`$ in local coordinates.
As usual fix the bound implicit here before taking $`m`$ large.

**Completion lemma.** *Such a completion exists, with a bound on
the number of exceptions depending only on $`B`$. All completions
close to the star are connected under slides fixing $`F`$.*

Write $`b`$ for the number of prescribed short lengths. Contract
$`F`$. We have $`m+1-b`$ vertices, so the identifications on
$`W`$ cost $`b+1`$ in rank. We will prescribe all but a bounded
number of the remaining spokes, keeping length 1 free. We may
also omit any additional bounded list from this prescription.
For connectivity take that list to include all the spokes missing
from either given completion.

Put $`L=2B+10`$. For each free length $`i>c-L`$ retain a forest
of $`2L`$ positions of length $`i`$ on the contracted vertices.
To see that these exist, add a maximal forest of $`r`$ such
positions. The resulting $`m+1-b-r`$ trees group whole residues
modulo $`i`$. Each residue has multiple labels and a tree on
just one residue needs one of the added edges. This follows
from the [missing length count](projection.md#extending-a-few-prescribed-edges).
Consequently

```math
 2(m+1-b-r)-i\le r,
```

which suffices for large $`m`$.

In addition to the omissions already made, leave free the
spokes indexed by $`1,\ldots,L`$, the prescribed short lengths,
every member of a nonsingleton class on $`W`$, and the labels
representing vertices of the retained forests. This still costs
only a bounded number. The remaining fixed spokes are independent
over $`F`$ and contracting them preserves the retained forests.

For any nonempty set $`I`$ of still free lengths other than 1,
their positions have rank at least $`|I|+1`$ after contraction.

- If $`i\in I`$ satisfies $`i\le L`$, some $`L`$ consecutive spokes
  remain fixed. The length-$`i`$ positions connect every residue
  to this block, so we have full rank.
- Otherwise if $`i\in I`$ satisfies $`i\le c-L`$, first contract
  just the fixed spokes on the original interval. Take the
  spokes of $`I`$ and the edges $`\{j,j+i\}`$ for $`1\le j\le L`$.
  These last edges each use a new vertex $`j`$. This gives
  rank $`|I|+L`$ before the $`b+1`$ identifications.
- In the remaining case even one retained forest suffices.

Rado's theorem and the [homological
argument](homology.md#the-homology-reduction) for forests now give
nonemptiness and connectivity with the unit edge omitted. The unit path
crosses every cut, and each change lifts as in [the choice of
completions](growing-intervals.md#which-completions-are-selected). Indeed all
three trees obtained by deleting the changing position meet $`W`$, and the
common spokes can [carry their subtrees](spokes.md#carrying-subtrees). Thus
the targets for the lift are local even if the positions being changed are far
away. This proves the lemma.

### Changing one prescription

Call the global component from the lemma the value of $`F`$.
With no short prescriptions and $`N`$ a least failure, this
is the value of the selected interval component, by
[the star comparison](growing-intervals.md#which-completions-are-selected).
Adding or removing one prescribed short edge preserves the value
whenever the hypotheses hold on both sides. Indeed a completion
close to the star of the larger forest works for both.

**Exchange lemma.** *Suppose $`F,F'`$ as above prescribe the
same lengths, differing at just one of them. Then their values
agree.*

On contracting their intersection the two positions give nonloop
joins. If a tree of the intersection misses $`W`$, both joins
must meet it. Hence there is at most one such tree.
If the joins are parallel we are done. Otherwise match their
ends in pairs, matching any shared endpoint to itself. For each
nontrivial pair take representatives in $`W`$ and join them by
a path through one fresh local label. We may take all the
lengths on these paths distinct, in $`[2,m]`$ and unprescribed.
Indeed only a bounded number of labels are excluded by used
vertices, identifications, forbidden distances and midpoints.

Prescribe the paths on both sides. They give forests in which
the changing joins now become parallel over the common part.
Apply the completion lemma with $`B+4`$ in place of $`B`$ and
slide. This proves the exchange lemma. In this argument there is
no exception for the two chords that block both local positions
of length $`m`$. The retained forests use positions on $`[0,N]`$.

### One contact to another tree

Use the notation of the
[move off the path](blocked-shifts.md#exposing-an-edge-off-the-path).
Length $`d`$ is exposed with join $`h`$. Removing its edge gives
one tree at each root in $`W`$. Let a length-$`d`$ pair inside
the tree of $`w`$ have length $`f`$ on its path. Cutting the
latter edge detaches $`V`$. We want to put length $`f`$ at a
pair missing $`V`$ and giving a join $`k\ne h`$ between roots,
then length $`d`$ at its internal pair.

**Contact lemma.** *This change preserves the value if some
label of $`V`$ has a neighbor at any distance in $`[2,m]`$ in
the tree of a root $`s\ne w`$, with*

```math
 \{w,s\}\notin\{h,k\}.
```

Indeed prescribe this short edge. On contracting it and all
the unchanged long edges, the successive pairs of joins are

```math
 (h,\{w,s\})\ \longrightarrow\ (h,k)\
 \longrightarrow\ (\{w,s\},k).
```

Each pair is independent. Every tree meets $`W`$ even on removing
the changing edge, so the exchange lemma applies twice. Drop the
prescription to finish. In particular the three joins may all
share a vertex.

For example, suppose the left endpoint cannot be discarded. In every full copy
of the [word of
marks](growing-intervals.md#the-remaining-reachability-question) on $`W`$, the
first label has root 0 and none of the others does. Hence if $`V`$ contains
any position of the copy with local index $`2,\ldots,m`$ and $`w\ne0`$, we can
use $`s=0`$ whenever $`k\ne\{0,w\}`$. The old join $`h`$ avoids 0. This works
even if all the other labels of the copy have the same root.

## Leaving out long lengths

The [completion lemma](#forests-meeting-the-interval) still works
in a useful sense when some long lengths are missing. It may be
impossible to insert them with the other edges fixed. We will
allow changes within individual rooted trees as well as one new
join per missing length.

Retain $`c=m+1`$, $`W=[a,a+c]`$ and $`N\ge2m`$. Regard $`1,\ldots,m`$
as short and $`c,\ldots,N`$ as long. For an integer $`b\ge1`$ put

```math
 L=1000(b+1),\qquad C=100L .
```

Say a long length $`t`$ is *eligible* if a translate $`W+t`$ or
$`W-t`$ has at least $`C`$ labels in $`[0,N]`$. Equivalently,

```math
 t\le\max(a+c,N-a)-C+1.
```

**Omission theorem.** *There is an absolute $`\lambda>0`$ such
that the following holds for all sufficiently large $`m`$ and
$`b\le\lambda m`$. Consider forests with distinct lengths
using all the long lengths except at most $`b`$ eligible ones
and using at most $`b`$ short lengths. Require every tree to
meet $`W`$. We can assign each such forest a global slide
component, agreeing with the value of the completion lemma
in its range. Adding an edge, dropping an edge or replacing
an edge by one of the same length preserves this value whenever
both forests meet the requirements.*

We need the same statement for $`k\le b`$ missing lengths
and up to $`5b-4k`$ short prescriptions. We induct on $`k`$.
The extra room will allow temporary short edges when comparing
two ways to insert a length.

### When the omitted length has no available position

The unit length can itself be prescribed. We give the lifting
argument since a forest missing a length $`q\ge6`$ may have
**no** completion by that length.

Take a prefix above $m$ and any short prescriptions in
$`[1,m]`$, including some [arms](edge-intervals.md#moving-the-end-of-a-path).
Allow the two tips in each pair to have distance $q$ in place
of 1, where $`q\in[1,m]`$ is unprescribed. Require each tree of
the fixed forest to contain a target served by the arms. Use
the same budget as in the
[rank observation](edge-intervals.md#comparing-consecutive-prefixes), counting
the arms among the prescriptions.

**Lifting lemma.** *All completions are connected by slides
keeping the prefix and the prescriptions outside the arms.*

The [extension theorem](projection.md#prescribing-many-edges) gives at
least one completion. The rank observation still gives
connectivity of all forests omitting $q$, even those with
no completion. Its estimates use only that there is one
omitted length outside the sets whose rank we test.

For each such forest write $X$ for the tree containing the
arms and $Y$ for the other tree. Choose a target in $Y$.
Reattach the tip side of one arm to this target by the
indicated change on the arm. Now put length $q$ between the
two tips of its pair. This gives a tree, which we call a
*representative* of the forest.

All representatives agree up to slides. For choices on
different pairs, make both changes on the arms and slide
length $q$ between the pairs, then undo the first change.
Indeed the two detached parts were disjoint in $X$ and now
both hang from $Y$, so either choice of $q$ works. Compare
choices on the same pair through a third pair. Also any
ordinary completion agrees with the representatives. Use
a pair avoiding the branches carrying the endpoints of
its edge of length $q$, change one arm and slide $q$.

Now consider an exchange in the forest graph. The common
part has three trees. Choose two of them which are joined
by neither position of the changing length. Pick a pair
of arms avoiding the branches carrying any of the four
endpoints of these positions. For each of the two chosen
trees, send one tip to a target there, leaving that arm
alone if the tree already contains the center. The tips
are now in the two chosen trees. Join them by length $q$.
Either position of the changing length completes to a tree,
so one slide exchanges them.

On each side precisely one tip was sent to $Y$. If we also
moved the other tip within $X$, restore its arm in one
slide. Indeed the changing edge avoids the moved branches,
and length $q$ still connects the two parts after this
restoration. We have obtained a representative on each side.
This proves the lemma without having to discard any vertices
of the projected graph.

The [checker](../../scripts/graceful-sliding/check_arms.py)
tests two successive exchanges at $`N=278783`$. In the
intermediate forest one tree consists of residues 1 and 2
modulo 6. All positions of length 6 fail. The program checks
the targets of all 22 arms, uses different pairs for the two
exchanges and verifies the tree after each of 13 slides.
This tests the local lift, independently of the rank bounds.

```sh
uv run scripts/graceful-sliding/check_arms.py --six
```

### How many short edges can be prescribed?

Here is the base case $`k=0`$, in greater generality. As
in the [covering theorem](edge-intervals.md#covering-the-components-of-a-prefix)
write $`t_m=\sqrt{m\log m}`$. This argument also allows the
covering interval and the cutoff for short lengths to vary.

**Value lemma.** *For an absolute $`D`$ sufficiently large,
take $`m`$ sufficiently large with $`m\le3N/4`$. Let $`F`$
consist of a prefix of lengths above $`m`$ and $`s`$ short
prescriptions, forming a forest. Suppose an interval of length
at most*

```math
 2m-D(t_m+s)
```

*covers $`F`$. We can assign $`F`$ a global slide component.
The value does not depend on the interval. Each of the
following changes preserves the value.*

- *Add or drop a short prescription, or change one position
  to another of the same length, if a common interval works
  on both sides.*
- *Drop the edge of length $`m+1`$ and increase $`m`$ by
  one, if the hypotheses still hold. Here the covering
  intervals can be different.*

The interval must have at least $`m+1-s`$ labels, so
$`s\le m/(D-1)`$. Choose a free length $`q\le s+2`$. Use the
[arm lemma](edge-intervals.md#choosing-arms-from-representatives) with parameter
$`m+1-s`$ on one representative of each tree in the interval.
Exclude the prescribed lengths, $q$ and $m$. If $`s=0`$ the
arm parameter is $`m+1`$ so the last exclusion keeps the
lengths below $m$.

Take the tips in pairs at distance $q$. This changes only
the first choice in the arm lemma. After exclusions there
are $`m+1-s-O(t_m+s)`$ available representatives. Intersect
them with their translate by $q$. The union has at most
$`2m-D(t_m+s)+q+1`$ labels, so we have ample disjoint pairs
for $D$ sufficiently large. The same works for
$`q=O(t_m+s)`$ with a fixed implied constant.

The resulting arms use $`O(t_m+s)`$ edges. Use any completion
containing these arms. They exist and belong to one component
by the [lifting lemma](#when-the-omitted-length-has-no-available-position).
Here $`\min(m,N+1-m)\ge m/3`$, so taking $D$ large and then
$m$ large allows the prescriptions and several such sets of
arms at once, whenever they are independent. This defines
the value.

Two choices, even on different intervals, agree by making a
third on the first interval. Avoid the lengths of both choices
and all representatives of trees hit by either. Then the third
choice works with either original choice separately. The
number of exclusions is still $`O(t_m+s)`$, so the same
argument applies, fixing the constants for this comparison
before choosing $`D`$. As in the covering theorem, common
completions give equality. For adding a short edge, take arms
for the smaller forest with $q$ different from the incoming
length, avoiding that length and both endpoint trees. They
still serve a representative per tree after the addition,
so the same comparison works.

On increasing $`m`$ the old forest has one more prescription
over the new prefix. Use the arms for the new forest, avoiding
length $`m+1`$ and the two trees joined by its old edge. These
arms have lengths at most $`m`$ and are independent over the
old forest. They work on both sides. As before, compare by
fresh arms over the old forest. This works even if the old
covering interval fails the bound with one more prescription.

Finally, for a change of position contract the intersection. As in the
[exchange lemma](#changing-one-prescription), match the ends of the old and
new joins, matching any common end to itself. Any tree missing the interval is
such a common end. Connect each unmatched pair of distinct trees by a short
path between representatives in the interval, using fresh trees for its
internal vertices. There are at least $`m+1-s`$ represented trees. Use the
[path construction](edge-intervals.md#joining-the-pieces-of-an-arm) on these
representatives, avoiding all four end trees as internal vertices, the
prescribed lengths and the changing length. Take disjoint paths with fresh
lengths. The two joins are now parallel. Use common arms for the resulting
identical partitions and complete on either side, avoiding the changing length
for both the arms and $q$. One slide suffices. The additional paths cost at
most six edges. As in the comparison above we allow for this extra constant
cost by choosing $`D`$ large at the outset. Dropping the paths preserves the
original values, proving the lemma.

**Recognizing the value.** Suppose the interval is
$`[a,a+m+1]`$. In local coordinates a completion with at
most $`\gamma m/\log m`$ spokes missing from the star at 0
has this value, provided also $`s\le\gamma m/\log m`$,
for a sufficiently small absolute $`\gamma`$. Use the same
assertion at the right endpoint by reflection. Here we
count spokes of lengths $`1,\ldots,m`$.

Take the least unprescribed length $`q\le s+1`$. Identify
labels of the same residue modulo $q$. The given tree still
connects the resulting vertices even without length $q$,
which becomes a loop. Add to $F$ at most $`q-1`$ edges of the
given tree to connect all residues. These additions preserve
the value, since the same interval works throughout. Write
$`F'`$ for the enlarged forest. Now every two-tree forest
containing $`F'`$ and missing $q$ can be completed by $q$.
Indeed the positions of $q$ connect each residue.

Choose arms for $`F'`$ as above. Choose a set of
[adaptive spokes](spokes.md#choosing-a-sparse-set-around-exclusions)
from the given completion, excluding $q$, the arm lengths,
the prescribed lengths and all leaves in trees of $`F'`$ hit
by the arms. For this last exclusion there are at most
$`2s+1`$ identifications on the local interval. Thus the
exclusions cost $`O(t_m+\gamma m/\log m)`$, within the
allowance. In the adaptive construction choose the 100
disjoint pairs at distance $q$ instead of 1. Both labels
must be in $`[0.003m,0.004m]`$, possible since $`q=o(m)`$.
All other steps use the two labels separately and work for
any distinct targets, with 0 handled by leaving its spoke
in place.

Each chosen leaf gives a new tree, since the spokes belong
to the given completion. The arms and adaptive set therefore
have a common completion over $`F'`$ by the extension theorem.
Keep $`F'`$ and the adaptive set fixed in the projection
omitting $q$. The rank observation gives a path of forests
from the given tree to this common completion. All the forests
admit an edge of length $q$ by the residue condition. Each
exchange lifts by carrying subtrees on the adaptive spokes,
using the prepared pair at distance $q$ between its ends.
This proves recognition and hence agreement with the
completion lemma.

Take $`s\le 5b+4`$ now with $`b\le\lambda m`$.
The hypotheses of the value lemma hold with $`W=[a,a+c]`$
for sufficiently small $`\lambda`$. Thus we have the base
case of the omission theorem. The number of missing spokes
in the recognition argument has a logarithmic restriction.
There is no such restriction on the number of prescriptions
in the value lemma itself.

### Finding a place for a missing length

Let $`F`$ have $`k\ge1`$ missing lengths. A tree meeting $`W`$
just once has a single root, the label of $`W`$ in it. Mark
every root in a tree with multiple roots or a prescribed short
edge. At most $`15b+2`$ roots are marked since there are at most
$`5b+1`$ identifications on $`W`$. We can exclude some more
single roots from use, up to $`50(b+1)`$ marked labels in all,
and can mark two further intervals of $`L`$ roots each.

Give all trees with marked roots one common name. Give each
remaining tree its own name. This defines a word on $`[0,N]`$.
Take a missing length $`t`$. Choose an interval $`I`$ of
$`L`$ roots avoiding the two excluded intervals, with an
unmarked first root and with $`I+t`$ or $`I-t`$ in $`[0,N]`$.
Indeed even after excluding the intervals, the $`C`$ consecutive
candidates contain a run of length at least $`2L`$. At most
$`L/20`$ positions of $`I`$ are marked. Call occurrences of its
word copies. They are disjoint since the first name occurs
only once in $`I`$.

Start a search at $`t`$. Stop upon reaching a length that is
not a period of the word of names. For each period reached
use **every** pair of corresponding unmarked indices in copies
whose starts differ by that period. The two labels are in one
tree of $`F`$ with a single unmarked root in $`I`$. Reach all
lengths on their tree path. These lengths are long.

**Claim.** *The search stops at a nonperiod.*

Suppose all reached lengths are periods. Write $`v,z`$ for
the first and last starts of copies. Let $`Q`$ consist of the
reached lengths $`f`$ for which $`v+f+L-1\le N`$. This includes
$`t`$ by our choice of $`I`$. For every $`f\in Q`$ there is a
copy at $`v+f`$. Draw all corresponding unmarked pairs from
the copy at $`v`$. Together these pairs have rank at least
$`(19L/20)|Q|`$ since they form disjoint stars.

Identify all labels outside the copies to a single vertex. The
stars keep their rank. They are spanned by the original edges
of reached lengths, by the search rule. At most $`|Q|+L/10`$ of
these edges can meet a copy.

- A period $`f`$ with $`v\le N-f<v+L-1`$ takes one of the
  names in the first copy to the name at $`N`$. This allows
  at most $`L/20`$ periods.
- If $`N-f<v`$, an edge of length $`f`$ meeting a copy has its
  upper end in one. Necessarily $`f>z`$, since otherwise
  translating the last copy left by $`f`$ gives a full copy
  before $`v`$. So $`z<f\le z+L-1`$, and the name at $`f`$
  in this last copy agrees with the name at 0. Again this
  allows at most $`L/20`$ periods.

Thus $`(19L/20)|Q|\le |Q|+L/10`$, a contradiction.

Take a shortest path $`g_0=t,g_1,\ldots,g_l`$ to a nonperiod.
For $`0\le i<l`$ write $`u_i`$ for the corresponding pair used
to reach $`g_{i+1}`$. Use as $`u_l`$ any position of $`g_l`$
joining different names. Call it the final join. If $`l=0`$
this just inserts the missing length. Otherwise we put $`g_i`$
at $`u_i`$ for every $`i`$, including $`i=0`$.

As in the [reverse order
lemma](growing-intervals.md#making-the-changes-in-reverse-order), one can
replace any subset of the edges $`e_{g_{i+1}}`$ by the corresponding $`u_i`$
and retain a forest on the same trees. This statement ignores lengths. In
decreasing order of $`i`$ the necessary path is still present by shortestness.
Thus the changes within $`I`$'s trees just replace one forest by another on
the same sets of labels. With the final join as well we have filled the
missing length.

### Comparing two insertions

Call such a collection of positions a repair for $`t`$.
We allow any direct insertion joining two trees. For a repair
with internal changes we only require the following properties,
all provided by the search.

- The lengths $`g_i`$ are distinct. The final join joins different
  trees of $`F`$ and the subset assertion above holds for the
  internal replacements.
- Each replacement is within a tree having a root in one
  specified interval $`I`$ of length $`L`$. Each endpoint of
  an internal pair $`u_i`$ has contacts at short distances to
  at least $`9L/10-3`$ different trees with one root each.
  The tree undergoing the replacement may have multiple roots.

Use the value already assigned for $`k-1`$ missing lengths
after making one repair. First compare two repairs for the
same $`t`$. We can make a third by marking the intervals
and both end trees of both final joins before searching.
Its interval is disjoint from both and its final join uses
at least one new end tree. Thus we need only compare two
repairs with internal changes on disjoint trees and whose
final joins form a forest together on the trees of $`F`$.
The third repair avoids even the multiple-root trees, since
these are always marked. Disjoint trees give distinct
old edges and distinct lengths apart from $`t`$.

### Moving the missing length

Keep the first choice in place. Install the second choice in
the order $`g_l,g_{l-1},\ldots,g_1`$, leaving $`t`$ itself
for later. Then change $`t`$ from the first position to the
second. Undo the first choice in reverse order. A direct
insertion has no steps apart from the change of $`t`$.

Temporarily ignore all final joins. On either side of a change,
within the trees being worked on, the forest consists of
the original trees with some internal replacements as above,
possibly with one more edge missing. Indeed after changing
through $`g_i`$ for $`i\ge1`$, use the internal replacements
$`e_{g_{j+1}}\to u_j`$ for $`j\ge i`$, then omit $`e_{g_i}`$.
Equivalently use the replacements for $`j\ge i-1`$ and omit
$`u_{i-1}`$.

In the common part of a step at most two such edges are missing,
and they can be taken to be internal pairs $`u_i`$.

- For a change at $`g_i`$, $`1\le i<l`$, use the replacements
  for $`j\ge i-1`$ and omit $`u_{i-1},u_i`$. At $`i=l`$ omit
  just $`u_{l-1}`$.
- For the change of $`t`$ omit the initial pair $`u_0`$ of
  each choice with a nonempty path.

Orient these replaced trees toward one chosen root each. Each detached
part missing $`W`$ has a child endpoint of an omitted pair.
This gives short contacts to at least $`9L/10-3`$ different
single-root trees before the cuts. At most two of
these contacts have any one length.

Prescribe one short contact per detached part of the common
part. Use distinct fresh lengths and distinct target roots
unaffected by any cuts, avoiding all roots on final joins.
This is possible by the bound on $`L`$. These contacts work on
both sides of the step. Indeed before the changing edge is put
back each detached part goes to its own fresh root. Reinstating
an internal edge just joins two different trees, since the new
roots were unused. Restoring the final joins can only split
off some of their incidences to fresh roots, which preserves
acyclicity. Every tree now meets $`W`$.

Apply the induction hypothesis to this exchange of positions.
Between steps drop any redundant contact, keeping one per
detached part before restoring final joins. In a state with one
such part we can change its contact by using a fresh one first,
adding before dropping. Avoid both lists of target roots and
lengths as well as the roots on the final joins. The same count
applies, using the description of the state by one omitted pair.
This needs at most four additional short prescriptions throughout.
The induction hypothesis therefore gives independence for a fixed
missing length.

### Choice of the length and invariance

For two different missing lengths $`t,t'`$, choose repairs
together. Make one by the search and then mark its interval and
its two end trees before making the other. The repairs can be
made in either order. Indeed their internal changes are on
disjoint trees and their two final joins give a forest. Each
endpoint involved in the first search still has enough contacts
after making the second repair. Only two target trees can be lost
to its final join, and having more than one root in a tree being
changed is allowed. The same works in the other direction. Thus
we get the same forest after both repairs. Induction applied to
the second step gives independence of the missing length chosen
first. This comparison is needed only for $`k\ge2`$.

Finally consider two forests differing by one allowed change.
If one has one extra missing length, inserting that length at the
position used by the other is itself a repair. Otherwise we can
choose the same repair in both. Before searching, mark also
all the roots of the affected trees in both forests. Include
all roots already marked for multiple roots or prescribed short
edges on either side. These cost at most $`30b+4`$ marks plus
at most four further single roots for endpoints of the change.

The affected labels have one common name in both words, and
all other trees and names can be taken identical. Hence the same
search, internal changes and final join work. The two results
still differ by just the original change. Induction gives
equality of their values, completing the omission theorem.

## Omissions beyond the middle interval

For an interval at the middle of the label set, the
[omission theorem](#leaving-out-long-lengths) extends to
lengths exceeding every distance from a point of the
interval. In particular the remaining compulsory lengths
cannot touch the interval.

Write $`N=2a+m+\sigma`$ with $`\sigma=0,1`$ and put
$`P=[a,a+m]`$. A short length is in $`[1,m]`$ as before.

**Middle omission theorem.** *There is an absolute $`\eta>0`$.
For sufficiently large $m$ and $`N\ge2m`$ take a forest with
distinct lengths using at most $`\eta m`$ short lengths and
missing at most $`\eta m`$ long lengths, each at most*

```math
 N-a+\eta m .
```

*Suppose every tree meets $P$. We can assign a global slide
component to the forest, agreeing with the
[value lemma](#how-many-short-edges-can-be-prescribed)
when all long lengths are present. Adding or deleting one edge
or changing its position at the same length preserves the value
whenever both forests qualify.*

The proof first removes some edges whose lengths already come
under the omission theorem. This makes many trees available
just beyond $P$. To work with their labels, we need to count
copies of a word in which the distinct symbols may be sparse.

### Counting partial matches

Consider one step of the
[repair construction](#finding-a-place-for-a-missing-length)
for missing length $t$. Suppose an interval of at most $m$ labels
has a translate by $`t`$ or $`-t`$ in range. Suppose at least
$`2r`$ different trees meet the interval after exclusions, with
$`r=\Omega(m)`$. Exclude trees containing short prescriptions.
Choose $r$ of the remaining trees occurring at most $`m/r`$
times each on the interval, possible by counting labels.
Give them distinct names and give every other tree one common
name. Choose one index of each of the $r$ names. Take the word
from the first to the last chosen index, of size $L$.

Use the same search. For each reached period use the pairs of
corresponding **chosen** indices in any two copies with starts
differing by this period. If the search never reaches a
nonperiod, let $v,z$ be the first and last starts of copies
and let $Q$ be the reached lengths $f$ with $`v+f+L-1\le N`$.
Again $`t\in Q`$. From the first copy to the copies at
$`v+f`$ we have stars of total rank $`r|Q|`$. Even if the
copies overlap, different chosen indices have different names,
and equal indices can coincide only for equal starts.

Identify labels outside all the copies as before. The only
reached lengths outside $Q$ whose original edges can meet
a copy satisfy

```math
 v\le N-f<v+L-1 \qquad\text{or}\qquad z<f\le z+L-1 .
```

Indeed if $`N-f<v`$ the lower end misses all copies, and
$`f\le z`$ would translate the last copy before the first.
In the first range a prefix of our word of size $`N-f-v+1`$
agrees with the suffix of the full word of that size. Take the
longest such match. The shorter matches start at occurrences
of the **first** name within it, so there are at most $`m/r`$
possibilities including the longest. In the second range use
suffixes of our word matching prefixes of the full word,
counting by their last name. Hence

```math
 r|Q|\le |Q|+2m/r ,
```

impossible for large $m$. This proves that the search succeeds.

### The number of trees needed for a repair

Keep a specified set of labels playing the role of roots,
requiring every tree to contain at least one. They need not
be the labels used for the search. The repair uses internal
changes in the $r$ chosen trees only and a final join between
two trees, at least one of them chosen. Each endpoint used
in an internal replacement can reach the other $`r-1`$ trees
by short steps within the same copy.

Here are details for reusing the
[comparison of repairs](#comparing-two-insertions). With at most
$s$ short prescriptions take $`r\ge 100(s+1)`$ and start with
at least $`10r`$ trees on the interval before exclusions.

- To avoid two earlier repairs, exclude their chosen trees
  and the end trees of their final joins. For a common repair
  on the two sides of a change exclude all trees affected
  on either side, using the common name on all affected labels.
  In both cases we still have at least $`2r`$ choices.
- A direct insertion is always allowed as a repair. For the
  internal changes require only $`r-3`$ trees available by
  short steps at each endpoint. This allows the loss of two
  trees on performing another repair first. For avoiding a
  repair we only need to exclude its at most $r$ trees of
  internal changes and its final join.
- In [moving the missing length](#moving-the-missing-length)
  cut trees can have several roots. Orient each toward any one
  of them. Send the detached parts, even those with roots, to
  fresh trees as before. There are at most two parts. Excluding
  the cut trees, both joins, the other contacts and all used
  short lengths leaves enough choices since at most two
  neighbors use each length. Every tree then has a root.
  This costs at most four temporary short edges.

In particular the argument for agreeing values of the repairs
and invariance under one change goes through if values are
known with one fewer omission and room for these extra edges.
For any fixed set of labels, its number of represented trees
can go down by at most six from the starting forest during the
comparison. Before restoring the joins and contacts the changes
only preserve or split trees. There are at most two joins
and four contacts.

### Two ranges of omitted lengths

Take $`B=\lfloor\alpha m\rfloor`$ for a sufficiently small
absolute $`\alpha>0`$, and put

```math
 C=10^5(B+1),\qquad b=\lfloor B/10^6\rfloor,\qquad
 J=[a-10C,a-2C]\cup[N-a+2C,N-a+10C].
```

The roots for the construction are all labels of $`P\cup J`$.
Use $u$ omissions at long lengths through $`N-a-C+1`$,
called old, and $j$ at the next lengths through $`N-a+2C`$,
called new. Write $s$ for the number of short prescriptions
and $`\delta`$ for $`m+1`$ minus the number of trees meeting $P$.

First take $`j=0`$, $`u\le B`$ and $`s+\delta+10u\le20B`$.
The case $`u=0`$ follows from the value lemma using the convex
hull of the roots. Its length is at most $`m+20C+1`$, admissible
by choosing $`\alpha`$ small. Induct on $u$ by repairs. Each
old length has $C$ consecutive candidates in $P$ for a translate,
representing at least $`C-\delta`$ trees. Use $`r=3000B`$
in the comparison. The extra cost in $`s+\delta`$ is at
most ten, so all steps have values by induction.

Now allow

```math
 u\le B,\qquad s+\delta+10j\le20b
```

and induct on $j$. For $`u\ge B/4`$ there are at least
$`u+j-s`$ trees missing $P$, by counting all the trees.
One of the two intervals in $J$ therefore represents at least
$`(B/4-20b)/2`$ trees. Either interval gives a translate for
every new length. With $`r=3000b`$ apply the repair argument
to a new length. Values with one fewer new omission are
available at **all** old counts by induction. Thus we have
values and invariance in this range, including agreement for
inserting a new length directly.

### Removing more old edges

To complete the induction for $`u<B/4`$, delete old edges
until $`u=\lfloor B/2\rfloor`$, always keeping every tree
rooted. Use the value just obtained. These deletions do not
increase $`\delta`$.

There are enough deletions, even in common on both sides
of a change. In a single forest contract all edges other than
the old ones. At most $`11C+20b`$ contracted edges can touch
$J$. Indeed a long edge being contracted has offset $N$ minus
its length less than $`a+C`$, and to touch $J$ the offset
must be at least $`a-10C`$. Thus the $`16C+2`$ labels of
$J$ alone still represent at least $`5C-20b`$ vertices.
Each original tree can be split into one tree per contracted
vertex bearing roots, by deleting old edges. There were at
most $`m+1+u+j`$ original trees, but we must also count the
contracted vertices bearing $P$.

In fact at most $`C+20b`$ contracted edges touch $P$, since
the offset there is at least $a$ for a long edge. Thus at
least $`m+1-C-20b`$ vertices bear $P$. At most $`C+20b`$
of them can also bear $J$, by the same incidence count.
This leaves more than $B$ possible deletions. For two forests
use their intersection. It has at most one more tree, and any
tree missing the roots is left intact. The rooted trees still
allow the same count of deletions up to a loss of one. Use
these deletions on both sides. Any rootless tree is reattached
on each side by the original change.

Finally the allowed sets of deletions in one forest are the
independent sets of a matroid. Identify the roots to a point.
Deleting a set of old edges is allowed precisely when this
graph stays connected, the independence condition in the dual
graphic matroid restricted to the old edges. Any two choices of
a given size are connected by single exchanges, by truncation
and basis exchange. Restore an edge before each new deletion.
The old count stays above $`B/4`$ and the deficit stays within
budget since every intermediate graph comes by deletions from
the same forest. Thus the value is independent of the choices.

For invariance one can use any number of deletions bringing
$u$ into $`[B/4,B]`$. Extend smaller independent sets to compare
at a common size. Across one change, if either count is below
$`B/4`$, use the same $`\lfloor B/2\rfloor`$ deletions on both
sides and apply invariance in the higher range. This also works
across the step from $j$ to $`j-1`$, using the already proved
invariance there. This completes the induction. When every tree
meets $P$ we have $`\delta=s-u-j`$. Taking $`\eta`$ small
enough now gives the theorem.

## Widening the middle interval

We can now repeat the enlargement. The main issue is the cost
of making many new lengths eligible at once. Charging a fixed
amount per new omission at **each** enlargement could use up
the entire allowance in just a few steps. We will pay only a
constant per enlargement, regardless of the number of omissions.

Use $`P=[a,a+m]`$ and $`N=2a+m+\sigma`$, $`\sigma\in\{0,1\}`$,
as in the [middle omission theorem](#omissions-beyond-the-middle-interval).
Put

```math
 Q(L)=[a-L,a+m+L],\qquad h(L)=N-a+L .
```

**Widening theorem.** *There are absolute constants
$`\epsilon,\lambda>0`$. For large $m$, $`N\ge2m`$, take a
nonnegative multiple $L$ of $`w=\lfloor m/10000\rfloor`$ with*

```math
 L\le\min\{a-1002w,\lambda m^2\}.
```

*Consider forests of distinct lengths with at most $`\epsilon m`$
short edges, missing at most $`\epsilon m`$ long lengths,
all at most $`h(L)`$. Require every tree to meet $`Q(L)`$
and at most $`\epsilon m`$ trees to miss $P$. The assignment
of slide components in the middle omission theorem extends to
these forests, preserving the same invariance under adding,
deleting or changing the position of an edge.*

In particular one can use roots **and** omit lengths out to a
distance of order $`m^2`$ beyond the original range.
All lengths that still have to be present miss the enlarged
interval. The argument will use two ranks, one before and one
after identifying $P$.

### The cost of a change

Let $k$ be the number of long omissions, $s$ the number of
short edges, and $`\delta`$ the deficit of trees meeting $P$,
as before. Write $t$ for the number of trees missing $P$.
Use the cost

```math
 c(F)=2k+\delta=k+s+t .
```

The equality follows by counting the $`m+1+k-s`$ trees.
In particular $`s,k,t\le c(F)`$. Deleting a long edge costs
two if at least one resulting part misses $P$, one otherwise.
Adding a short edge costs one if both trees meet $P$ and zero
otherwise.

Start with the middle omission theorem at $`L=0`$ and a bound
$`c(F)\le b_0=\lfloor\beta m\rfloor`$ for a sufficiently small
absolute $`\beta>0`$. We will decrease the bound by
a constant per step $`L\to L+w`$, keeping it at least
$`b_0/2`$ by the choice of $`\lambda`$. We can then take
$`\epsilon=\beta/10`$. All auxiliary forests below have cost
at most $`b_0`$. We take $m$ large after fixing the constants.

In one step write $`Q=Q(L)`$, $`Q'=Q(L+1002w)`$,
$`h=h(L)`$. Long lengths through $h$ are old. The new ones are
$`h+1,\ldots,h+w`$. First we enlarge the set of roots from
$Q$ to $`Q'`$ with only old omissions. Then we allow omissions
at new lengths. At the end restrict the roots to $`Q(L+w)`$.

### Attaching to the old interval

Suppose the bound for $Q$ is $b$. We extend to $`Q'`$ at cost
at most $`b-200`$ with only old omissions. Attach each tree
missing $Q$ by a fresh short edge to a label of $Q$. Use one
of its labels in $`Q'\setminus Q`$. There are at least $`m/2`$
possible destinations near the corresponding end of $Q$
before exclusions. Choose all lengths distinct. These additions
cost zero since the trees miss $P$. Use the resulting value.

Here is why the choices agree. It suffices to change one contact
at a time, since we can choose a third list avoiding the lengths
in both given lists. If the destinations are in distinct rooted
trees, add the new contact before dropping the old one. If they
are in the same tree, choose an auxiliary contact from the
same detached tree into $Q$ with a fresh length. We can choose
its destination outside the component of the first destination
formed by the edges other than the old lengths. Indeed no
length greater than $h$ touches $Q$, so even after including
the short edges at most $`s+1`$ labels of $Q$ can lie in this
component.

If necessary delete one old edge on the path separating the
first and auxiliary destinations. Both parts still meet $Q$.
If the original destinations now separate, change directly.
Otherwise use the auxiliary contact between the two choices.
Restore the deleted edge with the new contact in place. The
other attached trees are pendant throughout.

To compare across one change, take the intersection of the two
forests. Each side adds at most one join. Any tree missing even
$`Q'`$ needs no contact, since each side must attach it. Give
every other tree missing $Q$ one common contact into $Q$,
avoiding both changing lengths. For trees incident to the
changing joins we want the destinations in distinct rooted
trees avoiding those joins.

We can achieve this after at most 32 common old deletions.
Choose the contacts away from the changing joins first. At
each end of $Q$ select 16 candidate destinations for the
remaining contacts. Use the first or last $`\lfloor m/2\rfloor`$
labels of $Q$, respectively. Choose labels incident to no
short edge, avoiding used distances from all the corresponding
sources. There are at most four such sources. All 32 labels
are separate on contracting edges other than the old ones.
Cut old edges of the intersection until these labels are in
distinct trees, always splitting a pair of them. Each resulting
part of any split meets $Q$. Now select the remaining contacts
greedily, avoiding the trees of the changing endpoints and the
destinations and distances already used in this last selection.

Thus on both sides we have rooted forests with the same extra
edges and deletions. Indeed even if a join connects two trees
with contacts, their destinations are separate. The old
invariance applies. On either side remove redundant contacts,
keeping just one per tree still needing one, then restore the
deleted edges. These cuts only split trees into parts meeting
$Q$, so the resulting contacts give the value defined on that
side. The extra cost fits the 200 allowance. This proves
invariance and agreement with the previous assignment.

### Two intervals for new lengths

Put $`u=a-L`$, $`v=a+m+L`$ and use

```math
 I_-=[u-1002w+1,u-2w],\quad I_+=[v+2w,v+1002w-1],\quad
 T=I_-\cup I_+ .
```

For every new length $f$ we have $`I_-+f,I_+-f\subseteq[0,N]`$.
Contract all edges except those of old lengths. The labels of
$T$ still represent at least $`990w`$ vertices. Indeed a present
length greater than $h$ touching $T$ must have offset in
$`[u-1002w,u-1]`$. This costs at most $`1002w`$ identifications
and the short edges cost at most $`b_0`$ more. The estimate
also holds for any subforest.

We first treat **one** new omission. We pay an absolute
constant for this step. The two intervals will then allow
a much cheaper treatment of all larger numbers of new omissions.

### Preparing a single new length

Take $`r=200`$. Seek $`20r`$ labels in one of the two
intervals with the following properties.

- They represent distinct trees with no short edge, each
  having at most 20 labels in $T$.
- All mutual distances avoid the short lengths in use.

Call a forest with this property prepared. For such a forest
missing one new length, choose $r$ of these labels and perform
the [repair search](#counting-partial-matches). Give their
trees separate names and all other trees one common name.
The proof there only needs the first and last names to have
bounded frequency inside the word. Here it gives

```math
 r|Q_*|\le |Q_*|+40
```

if no nonperiod is found, with $`Q_*`$ denoting the nonempty
set of full translates in that proof. This is impossible.
All internal paths use long lengths since the chosen trees
have no short edges.

Use the value after repair, now with only old omissions. We
can apply the [comparison of repairs](#moving-the-missing-length)
even with many short prescriptions. At each endpoint used for
an internal replacement we have contacts to the other $`r-1`$
trees in the **same copy**. Their lengths already avoid
every original short prescription. This leaves only the two
cuts, the two final joins and at most four temporary contacts
to avoid. Thus the same comparison applies, taking the
labels of $`Q'`$ as roots. To compare two choices make a third
repair avoiding all their chosen trees and the end trees of
both final joins. There are enough labels left among the
$`20r`$. As before a direct insertion may always serve as
a repair.

Values of prepared forests agree across a single change
leaving the same new omission. Exclude all trees incident
to the change on either side and use the same $r$ labels
and repair on both sides. Indeed unaffected trees are
identical, and we can avoid a further short distance among
the chosen labels by taking at least a third of the remaining
ones greedily. This proves agreement by the old invariance.
These comparisons use at most 20 extra units of cost, by
the bound of six on lost trees meeting $P$ and the fact
that one new omission is filled.

### Exposing the labels by deletions

We can prepare any forest under consideration by deleting
at most $`D=200r`$ old edges while keeping each tree rooted
in $`Q'`$. We give the construction also for the common
choices needed to compare deletions.

Contract the edges other than old ones. Call each vertex
bearing labels of $T$ a site. In each tree with sites contract
further old edges until there is one site per vertex,
never identifying two sites. This just absorbs vertices
without sites along the edges of the tree. At least $`990w`$
sites were present. Since $`|T|=2000w`$, fewer than $`100w`$
bear more than 20 labels of $T$. At most $`2/11`$ of the
vertices in the resulting forest on sites have degree
greater than ten. Exclude also vertices containing a short
edge or a bounded number of specified endpoints. We still
have at least $w$ sites available, hence at least $`w/2`$
represented in one interval.

Choose $`20r`$ of these, one label per site, greedily avoiding
all short lengths in use between them. This works since
$`40r(b_0+2)<w/4`$ for our choice of $`\beta`$. Delete the
remaining old edges incident to the chosen vertices, at most
$D$ of them. Uncontracting gives the required trees, each
still rooted since every new piece contains a site. Trees
without sites are left alone.

The choice can be common across one change. Work on the
intersection, excluding the endpoints of both positions
from the chosen vertices and avoiding short lengths on either
side. Restoring either position leaves the chosen trees
untouched. Any piece of the intersection missing $`Q'`$
is uncut and reattached as before.

To compare two lists of at most $D$ deletions from the same
forest, apply the construction after **both** lists have
been deleted. Exclude the endpoints of all deleted edges.
The fresh list works alone and together with either original
list, since its chosen trees are untouched by restorations.
In detail, within each tree on either side the fresh cuts
only split off pieces bearing sites. Any tree without sites
in the common forest is unchanged. It still has its original
path to a piece bearing a root, up to the first fresh cut,
whose near end itself lies in a piece bearing a site.
Thus both unions of lists keep all trees rooted. Compare each
list with the fresh one through its union with that list.
All intermediate forests are prepared, since further rooted
deletions preserve the property.

Use the value after preparation. The common choices prove
invariance, including across inserting the new length
directly. In this last case make the deletions before
insertion, then restore them on the side with only old
omissions. We have proved the extension to one new omission
with bound

```math
 b_1=b-200-4D-20 .
```

Here $`4D`$ pays for two lists of deletions. Next we avoid
paying this amount for each further omission.

### Ranks for several missing lengths

Let $J$ be the set of missing new lengths, $`|J|\ge2`$.
For $`1\le d\le w`$ let $`A_d`$ consist of all pairs at
distance $d$ within each of $`I_-,I_+`$. Write $`\rho_d`$
for the rank of $`A_d`$ after contracting the forest,
$`\pi_d`$ for its rank after additionally identifying $P$
to a point. Rank is the decrease in the number of components
on adding the pairs. In particular $`0\le\pi_d\le\rho_d`$.
Put

```math
 \rho=\min_{1\le d\le w}\rho_d,\qquad R=32 .
```

**Direct insertion test.** *If $`\rho\ge R`$, some length
in $J$ has positions of rank at least 16 over the forest.*

Take any two members $`f<f+d`$ of $J$. Their positions span
$`A_d`$. Indeed for $`x,x+d`$ on the left use the common
neighbor $`x+d+f`$, and on the right use $`x-f`$.
Subadditivity proves the test.

If $`\rho<R`$, we will raise it by deleting one old edge.
We need **one and the same deletion** for many different $d$.
Here is the key observation making the cost per step constant.

### A simultaneous deletion

Fix an absolute integer $M$ and consider the steps $d$
with $`\rho_d\le M`$. Call them small in this argument.
Suppose there is at least one. We claim we can delete
an old edge whose endpoints stay connected after adding
$`A_d`$ to the remaining forest, **for every small step**.
The claim also applies after up to two preliminary deletions,
since it uses only the site count. No covering condition is
needed for the claim itself.

First collect all trees that meet a pair of a small step
going between different trees. Only $`O_M(\log m)`$ trees
are collected. Indeed the gcd of the small steps is already
the gcd of at most $`1+\lceil\log_2 w\rceil`$ of them.
Each strict drop at least halves it. On each interval the
selected steps connect all positions in each residue modulo
that gcd. To see this, first use one step to connect each
residue modulo that step. Then use the remaining steps on
a complete initial set of representatives. There is room
since the steps are at most $w$. Thus the selected steps
span the pairs of **all** small steps. Their total rank
over the forest is at most $`M(1+\lceil\log_2 w\rceil)`$.
Every collected tree is in a nontrivial component on the
contracted vertices, so twice this bound suffices.

As before contract to the forest on sites. There are at
least $`990w`$ sites. If the claim fails, every edge $e$
of this forest has a small step $`d_e`$ for which its ends
stay separate on adding $`A_{d_e}`$ after deletion. Choose
either side of the cut in its original tree. The indicator
of the component containing this side after adding the
pairs is periodic with period $`d_e`$ on each of our two
intervals. On $T$ it is the indicator of the chosen side
together with **at most $M$ whole other trees**, all from
the collected list. Indeed the original tree was in a
component of at most $`M+1`$ trees after adding these pairs.

Consider a site of degree one or two. In degree one take
the side containing the site. In degree two take the
difference of two nested sides at the incident edges,
the larger containing the site and the smaller missing it.
Thus the indicator of the site's labels is a sum modulo
two of

- at most two periodic words, each of period at most $w$ on
  each interval, and
- indicators of at most $`2M`$ whole trees from the list.

A nonzero sum of at most four of the periodic words has
at least 250 nonzero entries on $T$. On either interval
extend each summand periodically in both directions.
With $E$ denoting translation by one, the product of
$`E^d-1`$ over their periods, with repetitions, annihilates
the sum. This recurrence has order at most $`4w`$ and
nonzero coefficients at both ends. A run of $`4w`$ zeros
would therefore force zero throughout that interval.
Use the 250 disjoint blocks of this size in an interval
where the sum is nonzero.

Consequently two different sites of degree one or two
having at most 100 labels each cannot use the same list of
whole trees. Otherwise their difference would be nonzero
with support at most 200. There are only
$`O_M((1+\log m)^{2M})=o(w)`$ lists, and at most $`20w`$
sites with more than 100 labels. In a forest the number of
vertices of degree at least three is at most the number
of leaves. So at most $`40w+o(w)`$ sites are nonisolated.

On the other hand $`A_d`$ joins the sites into at most
$`2d`$ groups, since the two intervals have $d$ residues
each. For any small step, all but at most $`2M`$ isolated
sites must belong to groups consisting of a single site,
as the pairs have rank at most $M$ over the forest.
Thus there are at most $`2w+2M`$ isolated sites. This
contradiction proves the claim.

### The two rank allowances

Induct on $`|J|`$, taking $`B=b_1-2R-2`$. We will treat
every forest satisfying

```math
 c(F)\le b_1,\qquad
 c(F)-\rho_d-\pi_d\le B\quad(1\le d\le w).
```

Inserting one missing new length directly respects the
bounds for the smaller set of omissions. Indeed each
$`\rho_d`$ drops by at most one, and each $`\pi_d`$ by at
most one. If the inserted edge joins two trees meeting $P$,
$`\pi_d`$ is unchanged. Thus for each $d$ the sum of
the drops is at most the saving in cost. With only one
new omission left, the first bound suffices.

For $`\rho\ge R`$ use a direct insertion and the inductive
value. All direct insertions agree. At a single length this
follows by invariance under changing a position. To compare
two lengths, use the length of rank at least 16 as intermediary.
We can insert it independently of any one join at another
length, and the two insertions can be made in either order.
This also proves agreement across any one change with $J$
fixed when both minima are at least $R$. Pick a common
insertion avoiding all trees touched by the change.
On the first side at most four trees are touched, so rank
16 is more than enough.

### Raising the minimum rank

Suppose $`\rho<R`$. Use the simultaneous deletion with
$`M=2R+2`$. Both resulting parts meet $`Q'`$ since at least
one of the sets of pairs reconnects them and all such
pairs lie there. For every $d$ with $`\rho_d\le 2R+2`$,
the rank $`\rho_d`$ increases by one, and $`\pi_d`$ also
increases by one exactly when at least one part misses $P$.
Thus $`c(F)-\rho_d-\pi_d`$ is unchanged. For larger ranks
the first cost bound suffices. This bound holds even with
two such deletions since before deletion we had

```math
 c(F)\le B+2\rho\le B+2R-2=b_1-4 .
```

Use the value after deletion, working down in $`\rho`$.
To compare two choices apply the simultaneous deletion to
the intersection after both cuts, now with $`M=2R+4`$.
This supplies a third choice working together with either.
Indeed each preliminary cut raises any rank by at most
one. Restoring edges can only add connections, so the third
choice works in the original forest and after either cut
for all required steps. We may restore the edges when
checking the choice even if the intersection itself has
a tree missing the roots. Compare each choice to the third
through their joint deletion, using the already proved
invariance at larger minimum ranks.

For a change with $J$ fixed use one common deletion from
the intersection in the same way. If the smaller minimum
is below $R$ the larger is at most $R$, so one deletion
fits the cost allowance on both sides. Compare after
deletion by induction on the smaller minimum. If one
side already had minimum $R$, invariance there allows the
extra deletion on that side.

Finally if the original change inserts a missing new length,
perform it after a simultaneous deletion. Both forests with
that length inserted are in the inductive range by the
insertion bound. The inductive invariance allows restoring
the deleted edge there. This proves agreement across the
insertion also at small ranks.

At the end of the step we have the assertion with the
uniform bound $B$. Restricting the roots as planned gives
the induction on $L$. The decrease per step is an absolute
constant, which proves the widening theorem.

The [rank checker](../../scripts/graceful-sliding/check_widening.py)
runs through all 602,170 labeled forests on four through eight
sites, using two consecutive windows and designating alternate
labels as meeting $P$. It checks both rank changes in 7,428,132
tests of single cuts and steps. When there is no common
deletion it also checks the representation by periodic words
and whole trees at sites of degree one or two. The small
windows in this test do allow such failures.

```sh
uv run scripts/graceful-sliding/check_widening.py --max-vertices 8
```
