# Sufficient sets of spokes

- [Overview](#overview)
- [A sparse set of spokes](#a-sparse-set-of-spokes)
- [Consecutive spokes at one end](#consecutive-spokes-at-one-end)
- [Some initial spokes can be missing](#some-initial-spokes-can-be-missing)
- [Growing from near an end](#growing-from-near-an-end)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

A [spoke theorem](#a-sparse-set-of-spokes) requires only $`O(\sqrt N)`$
specified edges, at a cost of $`O(N\log N)`$ slides. Every spoke can carry a
whole subtree while it moves. For connectivity alone, an **absolute constant**
number of [consecutive spokes at one end](#consecutive-spokes-at-one-end)
suffices. We [omit long lengths](omissions.md#leaving-out-long-lengths)
temporarily. When several branches need to change roots we move them two at a
time, reusing the same short lengths. We can also allow up to
$`\delta m/\log m`$ [exceptions](#some-initial-spokes-can-be-missing) among
the first $m$ spokes, including the unit spoke.

From a tree whose shortest $`m`$ edges form a tree on $`m+1`$ consecutive
labels, we can go [all the way to the star](#growing-from-near-an-end) in a
smallest failure if these labels are within $`\delta m^2`$ positions of either
end for $`m\ge K`$, with $`K`$ independent of $`N`$.

**Builds on** the [branch lemma](near-stars.md#growing-a-branch) and its
[prime recursion](near-stars.md#ordering-the-primes), the [omission
theorem](omissions.md#leaving-out-long-lengths), the [value
lemma](omissions.md#how-many-short-edges-can-be-prescribed) and the [interval
growth bound](growing-intervals.md#reaching-across-a-gap).

## A sparse set of spokes

There is also a sufficient condition that prescribes only
$`O(\sqrt N)`$ edges. Fix $`s=\lceil\sqrt N\rceil`$. For a sufficiently
large absolute constant $`C`$, let

```math
 P_N=\{i\in[2,N-1]: i\le Cs\text{ or }s\mid i
                   \text{ or }s+1\mid i\}.
```

**Spoke theorem.** *For all sufficiently large $`N`$, every gracefully
labeled tree containing the spokes $`\{0,i\}`$ for $`i\in P_N`$
reaches the star at 0 in $`O(N\log N)`$ slides.*

There is no degree condition at the labels $`i`$ of these spokes.
In particular the other $`N-O(\sqrt N)`$ edges can form large
subtrees below them. We use two observations.

### Carrying subtrees

In the lift of a change of length $`d`$ in a forest missing 1,
suppose a specified set of spokes occurs in the common forest.
They form a star with center 0. On deleting them, each resulting
tree contains at most one vertex of this star. Protect the spoke
of any tree containing an endpoint of either choice for 1 or
$`d`$, or either target in the two ends. At most ten spokes are
lost. All unprotected spokes can now be used just as if their
outer labels were leaves. Each carries its whole tree, and no
edge we need to change or target lies in these trees.

This observation also works in a larger tree containing the star,
with a different center by translation or reflection. The
operative condition for the lift is that each of the two ends
has a target we can reach. If an end contains the center we always
take that as its target.

### Two scales of multiples

We show how to hang the consecutive labels $`p,p+1`$ from any
two targets $`v<w`$ in $`[0,N]`$ with $`w-v\ge2`$. We may exclude
any fixed number of spokes, taking the constants large enough.
The two sets of multiples in $`P_N`$ are disjoint since
$`s(s+1)>N`$. Use one for each target.

Fix a large integer $`D`$ compared with the number of exclusions,
then take $`C`$ sufficiently large compared with $`D`$.
Put $`B=Cs`$. Call a target $`z`$ small if $`z\le B`$.
For small targets use the previous lift inside $`[0,B]`$.
Choose the three windows for $`p`$ on scale
$`\lfloor Ds/100\rfloor`$ instead of $`N`$. They still avoid the
two intermediate ranges, and now $`p+1<Ds/100`$. In the branch
lemma the required positive gaps are still bounded below by a
constant times $`B`$. Avoid both sets of multiples in these
choices and in the low branches. They cost just $`O(C)`$
exclusions below $`B`$. Reserve the indicated labels of the small
targets and $`p,p+1`$ before choosing anything for large targets.
For target 0 leave its assigned spoke in place.

For a large target $`z>B`$ let $`b=s`$ or $`s+1`$ be its assigned
step, and let $`q=p`$ or $`p+1`$ be its assigned label. We will use
a spoke of length $`Hb`$ to attach a branch containing $`q`$ to
$`z`$. Choose $`r`$ so that

```math
 Ds/8\le r\le Ds/4,\qquad z-r=Hb .
```

There are at least $`D/9`$ choices for large $`s`$. Avoid exclusions
at $`r,Hb`$ and any already reserved labels. Choose all such
$`r,Hb`$ before growing branches. In particular we do not forbid
$`r`$ itself from being a multiple. We have $`H>C/3`$.

Choose an integer $`x\in[D,2D)`$ so the sequence

```math
 xb,2xb,4xb,\ldots
```

avoids the exclusions up to $`Hb`$ and misses the other reserved
labels. Each forbidden number rules out at most one $`x`$, by
the factor of two between the bounds. In counting these exclusions
there is no need to avoid the whole low interval, only the fixed
number of protected or reserved labels. The two sequences are
on disjoint sets of multiples.

1. Grow through $`q`$ to $`r`$, then through $`r`$ to $`xb`$ by
   the branch lemma on $`[0,B]`$. In the second construction
   $`r`$ carries the branch from the first. Avoid all the multiples
   except for the prescribed endpoints, and all labels used for
   other branches.
2. Double from $`xb`$ up to $`yb`$ with
   $`H/4\le y<H/2`$. In units of $`b`$, use the branch lemma
   through $`y`$ to $`H`$ on $`[0,H+1]`$. Forbid all previous
   doublings except $`y`$ and any earlier used or protected
   multiples except the two required endpoints. This costs
   $`O(\log H)`$ exclusions, since the low branches avoided
   the multiples. We chose $`C`$ large enough for the lemma
   with this many exclusions for every $`H>C/3`$.
3. Slide $`e_{Hb}`$ to $`\{r,z\}`$. The branch containing $`q`$
   now hangs from $`z`$.

In the low constructions reserve the fixed labels first, and on
each use of the branch lemma exclude the auxiliary labels used
so far. There are only $`O(\log N)`$ of these. This gives the
two disjoint groups of the lift in $`O(\log N)`$ slides.

### Finishing the spoke theorem

Use the same path of forests missing 1 as in the proof for trees
close to a star. It never changes a correct spoke, so it always
retains $`P_N`$. Each of the at most $`2N`$ projected changes
lifts by carrying the subtrees and using the construction above.
We restore every borrowed spoke after each lift. This proves the
theorem.

### Choosing a sparse set around exclusions

There is some freedom in which spokes to use. The following
version will also let us compare stars at opposite ends of a
slightly longer interval.

**Adaptive spoke lemma.** *For sufficiently large $`m`$, forbid
any $`\delta m/\log m`$ indices in $`[1,m]`$, with a sufficiently
small absolute $`\delta>0`$. We can choose a set of*

```math
 O\big(\sqrt m\,(\log m)^{13}\big)
```

*other indices in $`[2,m-1]`$ with the following property.
Using just their spokes we can perform the two-target lift for
any targets in $`[0,1.01m]`$ at distance at least two. We can
even lose any ten of the chosen spokes at the time of the lift.
The cost is $`O((\log m)^6)`$ slides.*

Always include $`1,m`$ among the original exclusions, adding
them if necessary. The spokes may carry subtrees. The lift protects
the trees containing the targets and the endpoints of the changes.
In particular for $`m=N`$ we obtain another sufficient set
of spokes for reaching the star, this time disjoint from a
prescribed set. The same path now costs $`O(N(\log N)^6)`$
slides.

We give details since the order of the choices matters. Let $`z`$
be a positive target. Use one of two constructions, with the
displayed intervals scaled by $`m`$.

| Range of $`z/m`$ | $`r/m`$ | $`h`$ | $`u/m`$ | $`H`$ |
| --- | --- | --- | --- | --- |
| $`[0.10,1.01]`$ | $`[0.015,0.020]`$ | $`z-r`$ | $`[0.035,0.045]`$ | $`h`$ |
| $`(0,0.10)`$ | $`[0.255,0.260]`$ | $`r-z`$ | $`[0.28,0.29]`$ | $`2h`$ |

The assigned member $`p`$ of a consecutive pair will be in
$`[0.003m,0.004m]`$. Use three applications of the
[stronger branch lemma](near-stars.md#ordering-the-primes) in order,

```math
 p\longrightarrow r\longrightarrow u\longrightarrow H .
```

Each arrow puts its starting label in the branch at its end, carrying the
previous construction with it. All three gaps are bounded below by a fixed
positive fraction of $`m`$. The branch at $`H`$ now carries both $`p`$ and
$`r`$. Now use exactly the [last slides of the
lift](near-stars.md#giving-the-two-ends-a-common-unit-edge) with $`r`$ in
place of the assigned label. In the first row slide $`e_h`$ to $`\{r,z\}`$. In
the second row use $`h,2h,3h`$ as in that lift, ending with the same position
of $`e_h`$. We have attached the consecutive label to $`z`$. For target 0
leave its assigned spoke alone.

We next select a supply of $`r,h`$ pairs simultaneously for
all positive targets. Avoid the original exclusions at $`r,h`$,
and in the second row at $`2h,3h`$ as well. Require these labels
to be distinct, avoiding $`z,1,m`$. There are $`\Omega(m)`$
choices per target since the variable labels are distinct
affine functions of $`r`$. Greedily retain $`\Omega(m)`$ choices
whose sets of labels are disjoint for this particular target.
Each choice eliminates only a bounded number of others.

Sample each possible index independently with probability
$`A\sqrt{(\log m)/m}`$. Keep a choice if both $`r,h`$ were
sampled. For any one target the trials on the retained choices
are independent. Split them into 100 groups of comparable size.
The chance a given group is missed is at most
$`\exp(-\Omega(A^2\log m))`$. For $`A`$ a sufficiently large
constant the sum of these probabilities over all targets and
groups is less than $`1/4`$. By the expectation bound there is
a sample of size $`O(\sqrt{m\log m})`$ which works everywhere.

Set aside the sampled indices used, and the required doubles
and triples of sampled indices. Also set aside 100 disjoint
consecutive pairs and 100 choices of $`u`$ for each row,
avoiding all these indices and the original exclusions. There
are still linearly many candidates in each required interval.

For every possible arrow above between indices set aside,
prepare several alternative constructions. We use only
$`O(\sqrt{m\log m})`$ arrows since each has one end in a
list of bounded size. Let $`D=O((\log m)^6)`$ bound the number
of positive labels in one construction. For each arrow make
$`20(D+1)`$ alternatives whose auxiliary labels are pairwise
disjoint for that arrow. Avoid all the indices set aside except
the two ends, as well as the original exclusions. We can do
this successively by the stronger branch lemma. The extra
exclusions at each application are only

```math
 O(\sqrt{m\log m}+D^2)=o(m/\log m).
```

Take as our spokes the indices set aside and all auxiliary
indices used. This gives the claimed size. At the time of the
lift choose the consecutive pair, the pairs $`r,h`$ with their
extra labels and the intermediates $`u`$ disjointly, avoiding
both targets and the protected indices. The lists of size
100 suffice by disjointness within each list. Choose alternatives
for the at most six arrows in order, avoiding the protected
indices, the targets and every auxiliary label previously
chosen. At most $`22+5D`$ alternatives at any step are lost.
This proves the lemma.

## Consecutive spokes at one end

We can substantially reduce the size of the sufficient set in
the [spoke theorem](#a-sparse-set-of-spokes) if we only ask for
connectivity.

**Consecutive spokes theorem.** *There is an absolute integer
$`K`$ such that any gracefully labeled tree containing the
spokes $`\{0,i\}`$ for*

```math
 1\le i\le K
```

*reaches the star at 0.* Reflection gives the assertion at
$`N`$. Thus in a least failure even an available interval of
this fixed size suffices if it starts at 0 or ends at $`N`$.

We will gain one consecutive spoke at a time. Direct all long
edges toward the initial interval. Matching each outside label
to the length of its parent edge gives a permutation. We would
like to correct one cycle of the permutation, attaching each
label by the spoke of its own length.

The difficult case is a branch already in the tree of 0.
Inserting its spoke would create a cycle and removing its
attachment first would leave a tree missing the interval.
To change its root temporarily, we search for a sequence of
attachments starting near the interval. The sequence may be
arbitrarily long. The key is a second sequence, inside the first,
where **two short edges at a time** suffice to move any number
of branches one after the other.

### The cycle to be corrected

Suppose the spokes through $`m`$ are present, with $`m\ge K`$.
Put $`c=m+1`$ and first assume $`N\ge2m+2`$. Use the
[omission theorem](omissions.md#leaving-out-long-lengths) with

```math
 b=10,\qquad W=[0,c].
```

Choose $`K`$ large enough for that theorem and for $`m>10C`$.
The eligible lengths are $`[c,n]`$ where $`n=N-C+1`$.

For the construction we use just $`P=[0,m]`$ as roots.
Remove all the short spokes through $`m`$, including length 1.
The remaining forest has one tree per root, since the original
spokes formed a tree on $`P`$. Its value is the original slide
component, by the completion lemma. Maintain this rooted forest
condition between replacements, sometimes joining two roots
temporarily. We always apply the omission theorem with the
larger $`W`$.

Every edge of length $`j\ge N-m`$ is already the spoke
$`\{0,j\}`$. Indeed the lower endpoint is in $`P`$ and all
possible upper endpoints larger than $`j`$ are accounted for
in decreasing order of length. Two attachments of one outside
label to $`P`$ would violate the rooted forest condition. The
same argument for $`N\le 2m+1`$ shows directly that all
remaining edges are spokes.

For $`x>m`$ let $`\pi(x)`$ be the length of the first edge
from $`x`$ toward its root. This permutes $`[c,N]`$, fixing
the labels from $`N-m`$ onward. Follow the cycle through
$`c`$. Take one short edge from $`c`$ to a root different
from its present root and from 0. Use a distance $`s\in[2,m]`$.
Add it and then drop the edge of length $`\pi(c)`$.

Now take each subsequent $`x`$ in order around the cycle.
Length $`x`$ is missing. Replace the parent edge of $`x`$ by
$`\{0,x\}`$, freeing length $`\pi(x)`$ in turn. We prove below
that this preserves the value. It changes no other parent,
since it simply reattaches the subtree at $`x`$. Finally length
$`c`$ is missing. Add $`\{0,c\}`$ and drop the temporary short
edge at $`c`$. This last step works even for a cycle of size
one. Restore the short spokes on $`P`$ by taking the corresponding
completion. We have gained the spoke at $`c`$, as desired.

### Searching for a replacement

We must justify one replacement at $`x\ne c`$. Keep the short
edge of length $`s`$ at $`c`$. Write $`R`$ for the present
forest rooted at $`P`$, with one missing length $`x`$. Write
$`r(y)`$ for the root of a label $`y`$. For a present eligible
length $`g`$ write $`V_g`$ for the part cut off from $`P`$ by
deleting its edge. In particular for the length $`h`$ of the
parent edge at $`x`$, the branch $`V_h`$ is rooted at $`x`$.
It is this branch we want to reattach. All searches refer to
the fixed $`R`$.

Call a label *marked* if it belongs to an interval of $`m+1`$
labels with at least ten distinct roots among them. Start a
breadth-first search on the present eligible lengths. Its sources
are the $`g`$ for which $`V_g`$ contains a marked label.

At a source choose a marked label in the branch. Store two
edges from this label to marked labels at distinct roots other
than its own, with lengths in $`[2,m]`$ different from $`s`$.
Indeed use the interval certifying the mark. Omitting the
four offsets $`\pm1,\pm s`$ and the original root leaves at
least five roots.

From a reached $`f`$ use the interval

```math
 I_f=[f,\min(f+m,N)].
```

Reach $`g`$ if some $`y\in I_f\cap V_g`$ gives a proposed root
$`w=y-f\in P`$ with

```math
 w\notin\{r(z):z\in I_f\}.
```

Record the predecessor $`f`$ at the first discovery, with all
such witnesses $`y`$ for that predecessor. This test on the
**whole interval** will allow us to trace a change of roots
back through the search.

### The search reaches every length

Let $`A`$ consist of all reached lengths. On the same interval
$`[c,n]`$ call a label good when its parent edge has length in
$`A`$ or is the short edge at $`c`$. Denote this set by $`G`$
and the other labels of $`[c,n]`$ by $`B`$. Then

```math
 |G|=|A|+1
```

since the longer lengths excluded from the search are still
the spokes at labels above $`n`$. Every $`y\in B`$ is unmarked,
since otherwise its parent length would be a source.

- For $`y\in B`$, at most 18 members of $`A`$ lie in
  $`[y-m,y]`$. Each proposes a different root for $`y`$, and
  this root must occur within distance $`m`$ of $`y`$. Two
  intervals of $`m+1`$ labels containing $`y`$ cover that
  neighborhood.
- For $`f\in A`$, at most nine members of $`B`$ lie in
  $`I_f`$. Even one implies that this interval has at most
  nine roots. Each root forbids only one position.

All labels of $`[c,n]`$ within $`m/2`$ of $`P`$ are marked.
Put $`q=\lfloor m/3\rfloor`$. If $`B`$ is nonempty, take its
first member $`v`$. The interval $`[v-q,v-1]`$ contributes at
least $`q-18`$ members to $`G\setminus A`$.

Group $`A\cap B`$ greedily, taking its first remaining label
$`u`$ and grouping with it all others through $`u+q-1`$.
Each group has at most nine members. Between any two consecutive
groups let $`v'`$ be the first member of $`B`$ at or after
$`u+q`$, where $`u`$ starts the earlier group. Such a member
exists by the next group. In $`[v'-q,v'-1]`$ there are at most
nine members of $`B`$. Indeed those before $`u+q`$ lie in
$`I_u`$ and the rest are good by the choice of $`v'`$. There
are at most 18 members of $`A`$ by the first estimate.
Thus each such interval contributes at least $`q-27`$ members
of $`G\setminus A`$. These intervals and the initial one are
disjoint. This gives

```math
 |G\setminus A|>|A\cap B|+1,
```

also if there are no groups. This contradicts $`|G|=|A|+1`$,
proving the assertion.

### Following a path of attachments

Follow the recorded path to $`h`$, writing it as
$`g_1,\ldots,g_l=h`$, with branches $`V_i'=V_{g_i}`$.
Plan the following new attachments.

- For $`i=1`$ take the first stored source contact.
- For $`i>1`$ choose any witness $`y_i`$ and put
  $`t_i=g_{i-1}`$, $`w_i=y_i-t_i`$. Use
  $`\{y_i,w_i\}`$ of length $`t_i`$.

Every witness at a step avoids **all later branches**. Otherwise
its test would have reached the corresponding length earlier.
Both endpoints of each stored source contact likewise avoid
all later branches since they are marked. Consequently for
$`j>i`$, either $`V_j'`$ is disjoint from $`V_i'`$ or it lies
strictly inside. The reverse inclusion would contain a witness.

Carry out the plan through step $`l-1`$. Each branch is still
intact at its step, and its old attachment is still its only
edge to the outside. The incoming length is free because the
preceding step removed it. If the new attachment goes to a
different root, insert it and then drop $`e_{g_i}`$. Each
insertion here and below joins two rooted trees, and the next
deletion leaves one tree per root again. A replacement using
the same length can also be made in a single operation.

Just before step $`i`$, the parts

```math
 U_j=V_j'\setminus\bigcup_{j<k<i}V_k',\qquad j<i,
```

are disjoint branches. Each has its planned attachment and
no other edge to the rest of the forest. Every other label
has its original root. The source attachment ends outside all
these parts, at a marked label of unchanged root.

Suppose $`i>1`$ and $`y_i`$ already has root $`w=w_i`$. We
will move the part containing $`y_i`$ temporarily to another
root. The operations avoid $`V_i'`$ and all later branches,
meaning that none of their endpoints belong to these branches.
So we can insert the planned attachment to $`w`$, remove
$`e_{g_i}`$, then undo the temporary moves. To justify the
reversal, ignore $`V_i'`$. It was a pendant tree throughout,
and we have just changed where it hangs.

### Tracing an earlier change of root

The original root of $`y_i`$ was different from $`w`$. Thus
$`y_i`$ lies in some $`U_j`$ with current root $`w`$. We look
for a way to move $`U_j`$ off that root.

- If $`j=1`$, use the other stored contact. Its outside endpoint
  still has its original root.
- If there were two or more witnesses at step $`j>1`$, slide
  the attachment of length $`t_j`$ to another witness. That
  witness is still in $`U_j`$ and proposes a different root.
- Otherwise $`y_j`$ was the only witness, and $`w_j=w`$.
  Choose another label $`z`$ of $`I_{t_j}`$ passing the test
  for a proposed root. Require a fresh short distance
  $`|y_j-z|`$ as detailed below. In particular $`z`$ lies
  outside $`V_j'`$ by uniqueness, and outside every later
  branch by the search order.

Such a choice exists. The interval has at least $`C`$ labels
and at most nine roots since $`y_j`$ is unmarked. So at most
nine positions fail the root test. Avoid the unit distance,
$`s`$, both source contact lengths, and the last short distance
chosen in this backward search. These cost at most ten more
positions.

If $`z`$ has current root different from $`w`$, we can move
$`U_j`$ directly by the short contact $`y_jz`$. Otherwise
$`r(z)\ne w`$ by the original test for $`y_j`$ on the whole
interval. Thus $`z`$ lies in an **earlier** part at root $`w`$.
Record this short contact and continue with that part. Indices
decrease strictly, so the process ends at a direct move.

### Moving along the recorded contacts

In forward order we have disjoint parts $`D_0,\ldots,D_p`$
attached at the same root $`w`$. Write $`E_j`$ for their
current attachments. The first part can move directly to a
different root. For each $`j>0`$ we have the following data.

- $`E_j`$ is $`\{a_j,w\}`$ of length $`d_j=a_j-w`$, with
  $`a_j\in D_j`$.
- A short edge $`S_j=\{a_j,z_j\}`$ joins $`D_j`$ to
  $`D_{j-1}`$, and consecutive short edges have different
  lengths.
- The same length $`d_j`$ can attach $`D_{j-1}`$ at
  $`z_j`$ directly to $`z_j-d_j\in P`$, different from $`w`$.
  Call this position $`F_j`$.

Move $`D_0`$ directly. If $`p=0`$ that suffices. Otherwise
insert $`S_1`$ and drop $`E_1`$. Restore $`E_0`$ by undoing
the direct move with $`D_1`$ hanging from $`D_0`$. Insert
$`F_1`$ and drop $`E_0`$.

Now at index $`j`$ we have just $`D_{j-1},D_j`$ together
off $`w`$, connected by $`S_j`$ and attached by $`F_j`$.
All other attachments are restored. To advance, use the
following operations in order, always inserting first.

1. Insert $`S_{j+1}`$ and drop $`E_{j+1}`$. All three
   parts now hang from $`F_j`$.
2. Restore $`E_{j-1}`$ and drop $`F_j`$. This brings all
   three back to $`w`$.
3. Insert $`F_{j+1}`$ and drop $`S_j`$. This takes just
   $`D_j,D_{j+1}`$ away from $`w`$.

Each incoming length is free. In particular $`E_{j-1}`$ is
absent at step 2 and the length of $`F_{j+1}`$ was released
at step 1. The two short edges coexist only at consecutive
indices. This proves the required temporary move of $`D_p`$,
which contains $`y_i`$. All endpoints used are outside the
remaining branches of the path, including $`V_i'`$.

### Finishing the replacement

At the last step we want $`\{0,x\}`$ in place of $`e_h`$.
The following works more generally for an edge from the last
branch to **any** outside label, using a fresh length reserved
throughout.

If its two ends currently have different roots, make the change
directly. Otherwise use the planned attachment as an intermediate
one, dislodging a part if necessary as above. In detail, after
the temporary moves test the two roots again. If different,
insert the desired edge and drop $`e_h`$. If equal, the planned
attachment goes to a different root. Insert it, drop $`e_h`$,
insert the desired edge and remove the intermediate one. For
a path of one step the source contact itself gives the
intermediate attachment when needed.

Undo the temporary moves and then the entire path before the
last step. Its operations avoid the final branch, so it may
hang from the chosen outside label throughout the reversal.

The path uses only one short source contact and replaces each
incoming missing length by the next one. During a temporary
move we may use another source contact, a short edge for the
direct move and two consecutive short edges. Hence including
$`s`$ we use at most six short edges at once. There are no
more missing long lengths than short edges, since every tree
meets $`P`$. All omissions are eligible. The omission theorem
with $`b=10`$ therefore applies throughout. This proves
invariance under the replacement and completes the proof
of the consecutive spokes theorem.

A [check of the construction](../../scripts/graceful-sliding/check_spokes.py)
recomputes the trees after every operation, including
intermediate insertions and deletions. It also tests the
sequence on arbitrarily long chains built separately from
the search. It does not lift the operations to slides.

## Some initial spokes can be missing

We can allow exceptions in the initial interval. Here is a version
in terms of the [value](omissions.md#leaving-out-long-lengths) of a forest.
Throughout this section take

```math
 K\le m\le N/2,\qquad
 0\le k\le\delta m
```

for a sufficiently large absolute $`K`$ and sufficiently small
absolute $`\delta>0`$. Put $`c=m+1`$, $`P=[0,m]`$, $`W=[0,c]`$.

**Boundary theorem.** *Let $`F`$ be a forest with one position of
every length in $`[c,N]`$ and one of each of at most $`k`$ lengths
in $`[1,m]`$. If every tree meets $`P`$, its value for $`W`$ is
the component of the star at 0.*

Two consequences are as follows.

- Any tree missing at most $`\delta m/\log m`$ spokes
  through $m$ reaches the star. **Every** length may be
  exceptional, even all of $`[1,\lfloor\delta m/\log m\rfloor]`$
  at once. Take $F$ by deleting the correct spokes through
  $m$. All its trees meet $P$ and the
  [recognition argument](omissions.md#how-many-short-edges-can-be-prescribed)
  gives its value from the original tree.
- In a least failure, any available $`[a,a+m]`$ with
  $`0\le a\le k`$ gives the star. We prove this consequence
  below. Again everything can be reflected.

### The fixed edges at the ends

Use the omission theorem with

```math
 b=10k+50 .
```

Then $`b\le\lambda m`$ and $`C\le m/100`$. Write
$`n=N-C+1`$, $`X=[c,n]`$, $`T=[n+1,N]`$. The eligible lengths
are precisely $`X`$. Let $`H`$ consist of the edges of lengths
in $`T`$. Each goes from $`P`$ to $`T`$, and they will stay
fixed throughout.

First discard edges outside $`H`$ joining two parts each
meeting $`P`$, as long as possible. Each deletion preserves
the value. We can make at most $`k`$ deletions, since the
initial forest has at least $`m+1-k`$ trees. At the end,
labels of $`P`$ are joined only as prescribed by $`H`$. In
fact every edge on any path between these labels would have
been removable if outside $`H`$.

Choose one root from $`P`$ in each tree, choosing 0 in its
tree. Call the set of roots $`P_0`$. At most $`k`$ labels of
$`P`$ have been omitted. All edges of $`H`$ are now directed
toward roots within their own $`H`$-components. Use this same
root set from now on. A label of $`T`$ is *covered* if it is
incident to $`H`$. At most $`k`$ are uncovered. Indeed each
of the $`|T|`$ edges of $`H`$ has a different child, and
every child outside $`T`$ is in $`P\setminus P_0`$. Conversely
every label of $`P\setminus P_0`$ has its parent edge in $`H`$.

### Replacing an attachment away from the fixed edges

We need a version of the preceding search. Suppose we have
a forest with one root of $`P_0`$ per tree, with $`H`$ fixed,
at most $`3k+3`$ missing lengths in $`X`$ and at most
$`3k+3`$ short prescriptions. We assume as above that each
component of $`H`$ meeting $`P`$ contains its selected root.

**Attachment claim.** *Cut any edge outside $`H`$ and replace
it by an edge of a currently unused length in $`[2,n]`$ from
the branch cut off to its complement. The two forests have
the same value.*

Here the cut and replacement describe the endpoints of a
sequence. As before the branch can be kept attached throughout.
The new endpoint in the branch need not be the old child.

Use precisely the [search](#searching-for-a-replacement) with
the following modifications.

1. Exclude the short lengths in use and also the length of the
   proposed replacement from the short contacts. Use only
   members of $`P_0`$ as proposed roots. The total number of
   excluded short lengths or roots is $`O(k+1)`$.
2. Search the present lengths in $`X`$. If cutting a short edge,
   even of length 1, include it as an extra target but never
   use it as an incoming length for a further step.

Use $`20(k+1)`$ distinct roots as the threshold for marking,
to leave both source contacts available even after the short
length exclusions. For the count let $`A`$ be the reached
lengths of $`X`$ and $`G`$ the labels of $`X`$ with a short
or reached parent. Then $`|G|\le |A|+3k+3`$. The two estimates
hold with $`O(k+1)`$ in place of the constants. An unmarked
label sees fewer than $`40(k+1)`$ roots in its neighborhood,
and an interval $`I_f`$ meeting such a label sees fewer than
$`20(k+1)`$. Exclude also up to $`k`$ proposals of omitted
roots in each count.

Near $`P`$ we still have many short contacts directly to roots.
The same grouping argument gives $`\lfloor m/3\rfloor-O(k+1)`$
good labels outside $`A`$ per group, plus the initial contribution
if there are no groups. For small enough $`\delta`$ this
beats all the $`O(k+1)`$ losses per group and the initial
allowance. Thus every label of $`X`$ is good.

This leaves at most $`O(k+1)`$ lengths of $`X`$ missing or
unreached. The only possible children of unreached lengths in
$`X`$ are the uncovered labels of $`T`$. Each of them has at
least $`m-C`$ candidates for an incoming length in $`X`$.
The backward estimate therefore reaches all these lengths too.
The same argument reaches an extra short target. Its child is
either uncovered in $`T`$ or lies in $`X`$. In the latter case
it either has the direct short contacts near $`P`$ or has at
least $`m/2`$ candidates in the backward interval.

Now [follow the path](#following-a-path-of-attachments).
At a step with a unique witness we again need a label $`z`$
in its interval. We lose at most $`k`$ to omitted roots,
$`20(k+1)`$ to roots occurring on the interval, and at most
$`2(3k+8)`$ to the unit distance, the short prescriptions,
the proposed attachment and the three reserved short lengths.
There are at least $`C=100000(b+1)`$ positions. The
[final step](#finishing-the-replacement) allows any specified
outside label. All temporary changes fit within $`b`$,
proving the attachment claim.

### Paths and cycles of parent lengths

First consider an uncovered $`z\in T`$ with a parent edge
of length in $`X`$. Replace this edge by a short contact to a
covered label of $`T`$ at a fresh distance. This is possible
since at most $`k`$ labels are uncovered, and each used length
excludes at most two labels from the $`C-1`$ candidates.
The target lies outside the branch since its path to its root
uses only $`H`$. Apply the attachment claim. Do this for all
such $`z`$. We have added at most $`k`$ short prescriptions
and freed as many lengths.

Every length in $`X`$ still present is now a parent length
at a label of $`X`$. While any $`x\in X`$ is missing as a
length, put the spoke $`\{0,x\}`$ in place of the parent edge
of $`x`$. This preserves the value by the claim. It frees the
old parent length, which can itself be short. Each such step
gains a correct spoke, so eventually every length of $`X`$
is used. The parent lengths on $`X`$ now permute $`X`$.

To correct a cycle choose a member $`x`$ with no other member
of this cycle below it. Take a short contact from its branch
to the complement, at a fresh distance. Such a pair exists
since two consecutive unused short lengths already connect
all labels by the residue argument. Replace its parent edge
by this contact. Although this can change the directions of
other edges in the branch, it does not affect any other
member of the cycle.

Follow the cycle, replacing parents by the missing spokes
as in the [consecutive spokes proof](#the-cycle-to-be-corrected).
At the end the short contact still attaches the same branch
at $`x`$, since all other changes were outside this branch.
Change it to $`\{0,x\}`$. These are all applications of
the claim, including the case of a one-element cycle with
an incorrect position. The directions inside the branch
are now restored. Thus we have corrected the cycle without
changing any other position. There were at most $`2k+1`$
short prescriptions and at most $`2k+1`$ missing lengths
between applications.

Once all these cycles are correct, keep the remaining short
prescriptions. Each of the lengths $`c,\ldots,n`$ now has
its spoke at 0. Put $`q=\lfloor3N/4\rfloor`$. We have
$`q\le n`$ for small enough $`\delta`$. Drop the spokes in
order through $`q`$, increasing $`m`$ at each step. Each
deletion creates one new tree meeting the interval extended
by the new label. Thus the
[value lemma](omissions.md#how-many-short-edges-can-be-prescribed)
applies throughout, since there are at most $`2k+1`$ short
prescriptions and the interval stays of length just the
current parameter.

At $`q`$ the whole label set satisfies the covering bound.
Drop all the short prescriptions. We are left with the
value of a prefix above $`q`$. This is always the component
of the star. Indeed continue the comparisons in the
[covering theorem](edge-intervals.md#comparing-consecutive-prefixes) up to
$`N-\lfloor N^{3/4}\rfloor`$, using $`[0,N]`$ throughout,
and finish with the global adaptive set. For the very first
comparison one may start with any arms for the prefix at
$`q`$, as in the definition of the value. This proves the
boundary theorem.

### Moving the interval to the boundary

For the second consequence start with a prefix covered by
$`[a,a+m]`$, with $`0<a\le k`$. The labels there represent
different trees. Use $`[0,a+m]`$ in the value lemma.
For each $`1\le j\le a`$ prescribe the edge

```math
 \{2a,m+j\}.
```

These edges have distinct lengths in $`[2,m]`$ and form a
star on distinct trees, since $`2a\in[a,m]`$. They preserve
the value. After the additions every tree meets $`[0,m]`$.
The boundary theorem gives the star. This also works for the
value of the prefix without any minimality hypothesis. In a
least failure the value agrees with the available component by
using the short star.

## Growing from near an end

There is a larger range in which we can go directly to the
star. The distance from the end can be much greater than
the length of the available interval.

**Growth near an end.** *There are absolute $`K,\delta>0`$
with the following property. Suppose $`N`$ is the least failure
of sliding and a global component has an available interval
$`[a,a+m]`$ with*

```math
 m\ge K,\qquad \min(a,N-a-m)\le\delta m^2.
```

*Then the component contains the star. For arbitrary $`N`$ the
same conclusion holds when the short tree on the interval is
a star at one end.*

We will keep a fixed set of longest edges at both ends of the
label set. In one step of the proof we join two distinct trees
near the interval to more distant labels by short edges. We
need **two** trees since we must be able to offer a branch an
attachment to a different root from its own. Once the search
reaches all the remaining lengths, we can change the whole
forest over the fixed edges.

### Which lengths stay fixed?

Reflect if necessary and take $`a\le\delta m^2`$. Take $`K`$ sufficiently
large. The [interval growth bound](growing-intervals.md#reaching-across-a-gap)
and its [star
version](growing-intervals.md#starting-with-a-star-on-the-interval) handle
$`N\le\epsilon m^2`$ for a fixed $`\epsilon>0`$. Otherwise, by decreasing
$`\delta`$ and increasing $`K`$, take

```math
 N>10(a+m).
```

Let $`P=[a,a+m]`$, $`c=m+1`$, $`W=[a,a+c]`$. Use the
[omission theorem](omissions.md#leaving-out-long-lengths) with

```math
 b=40\big(1+\lceil a/m\rceil\big).
```

Take $`\delta`$ small and $`K`$ large so that
$`b\le\lambda m`$ and $`C\le m/100`$. Set

```math
 t=a+C-1,\qquad n=N-t .
```

Lengths in $`[c,n]`$ are eligible. Fix the edges $`H`$ of
lengths $`n+1,\ldots,N`$ in the available prefix. For
$`i\in[0,t-1]`$ write $`L_i=i`$, $`R_i=N-i`$. An edge of
offset $`d=N-\text{length}`$ in $`H`$ joins $`L_i`$ to
$`R_{d-i}`$. We also use these coordinates farther in.

The prefix has one tree at every root of $`P`$. Its value
is the given component, since we can choose the short star
at $`a`$ in either case. We need the
[attachment claim](#replacing-an-attachment-away-from-the-fixed-edges)
for these roots, with $`H`$ fixed, and with at most one
missing eligible length and one prescribed short edge before
and after a replacement. The claim is again for any attachment
of the cut branch to the complement by an unused length in
$`[2,n]`$.

### A source farther from the roots

Use the [search](#searching-for-a-replacement) and
[attachment sequence](#following-a-path-of-attachments).
Exclude the prescribed short distance, if any, and the
length of the desired attachment from short contacts.
Take the marking threshold to be 16 distinct roots to allow
for these exclusions. Include a short edge as an extra target
if necessary. Choose two roots $`q_1,q_2`$ within $`m/20`$ of
the right endpoint of $`P`$ and never propose them in the
search.

For a reached length $`f`$ use either translate $`P\pm f`$,
restricted to $`[0,N]`$, provided at least $`C`$ labels
remain in that translate. Test the proposed root $`y\mp f`$
for absence from the roots on this translate. Use the one
translate giving the discovery throughout the attachment
sequence. In particular the alternative position $`F_j`$
in the [two-edge construction](#moving-along-the-recorded-contacts)
now uses the corresponding sign.

In addition to the ordinary sources include any search edge
whose branch meets

```math
 Z=[a+m+1,a+m+a+2m].
```

Give the ordinary source rule priority. For a source supplied
only by this extra rule we can free its length with **all** changes
of root going to $`q_1,q_2`$. We avoid the branches at all
later indices of the recorded path.

Choose a label in $`Z`$ in the source branch, at distance
$`D`$ from $`P`$. No edge of $`H`$ meets $`Z`$. We have
$`D>m/2`$, since any nearer label would be marked by an
interval containing at least $`m/2`$ roots of $`P`$.

We move through $`Z`$ in steps of about $`m/3`$.
Starting with $`q_1,q_2`$ as group zero, take
$`r=\lceil 3D/m\rceil`$ and two labels near each distance

```math
 jD/r,\qquad 1\le j<r
```

from $`P`$, with the chosen target as the last, single label.
Use bands of width $`m/20`$ around the intermediate distances.
Consecutive centers are between $`m/5`$ and $`m/3`$ apart.
Thus all distances between consecutive groups are short.
Choose each next group to make all these distances fresh,
even for unused steps, avoiding the initial exclusions.
Skip the child of any prescribed short edge in choosing
intermediate labels.

At the penultimate group impose the outgoing conditions to the
fixed last label as well. Each new distance is an affine
function with slope 1 or $`-1`$ of the label being chosen.
Distances with the same slope are distinct by the distinct
endpoints. Thus the exclusions cost $`O(r+1)`$ choices per
band. Since $`r\le3a/m+7`$, we can keep these below $`m/40`$
by the choice of $`\delta,K`$, allowing for rounding.

Stop on first encountering the source branch in any group.
Before that point, attach each label of each group to the
corresponding label of the preceding group. Those two preceding
labels already have paths to $`q_1,q_2`$ entirely within the
earlier groups. Hence both are outside the branch at the new
label. If its desired attachment goes to a different root,
insert it and drop the parent edge. Otherwise use the other
preceding label to change roots first, then change to the
desired attachment. Each parent edge removed is an original
eligible edge, since the parent at a label changes only when
we process that label.

Upon encountering the source branch, its attachment is still
intact. It may have moved along with an earlier group. Attach
it from the encountered label to a preceding label of different
current root and drop the source edge. If the source is itself
the final target, use this extra attachment only when the
desired replacement goes to the same root.

All temporary cuts were at labels of $`Z`$, hence the eligible
lengths removed are themselves sources. Later branches on the
recorded path avoid $`Z`$ and $`P`$. In tracing an earlier
change to a proposed root $`w`$, we can never end at a change
made by these groups, since $`w\notin\{q_1,q_2\}`$.
More explicitly, after the source operation the parts $`U_j`$
for $`j>1`$ are still attached as in the original proof when
processed. A label outside those parts whose original root
differs from $`w`$ still cannot have root $`w`$.
This is all the backward search needs from the source.

The additional short edges in use and eligible omissions number
at most $`2r+1`$ each, with $`r\le3a/m+7`$. Reserve their
short lengths when choosing the auxiliary contacts. The
$`C`$ positions at a step with one witness are more than enough
after these exclusions. Together with the constant number of
other temporary changes this fits $`b`$.

### Counting the two sides separately

Write $`A`$ for the reached eligible lengths. Call an outside
label bad if its parent edge has a present eligible length
outside $`A`$. The two estimates in the
[search count](#the-search-reaches-every-length)
continue to hold with absolute bounds. For a bad label at
most $`2\cdot15+2`$ reached incoming lengths on either side
pass the size requirement for the translate containing it.
Indeed it is unmarked, and we exclude the two additional
roots. For a reached length each permitted translate has at
most $`15+2`$ bad labels.

Use coordinates $`j`$ for the labels $`a+m-j`$ on the left
and $`a+j`$ on the right, so in both cases $`j\ge c`$.
We count bad labels using disjoint intervals of **lengths**.
Take the two intervals

```math
 J_L=[c,a+m-C],\qquad J_R=[a+m+1,n],
```

allowing the first to be empty. For each, compare the lengths
in the interval with the labels of the same coordinates on
the indicated side. Each length has a permitted translate on
that side, covering coordinates from the length itself up to
$`m`$ farther, truncated at the end of the label set.

On each interval the first $`\lfloor m/3\rfloor`$ coordinates,
or all if fewer, cannot be bad. On the left this follows by
the short contacts to $`P`$, and on the right by $`Z`$.
Thus the very same grouping count gives, for $`J=J_L,J_R`$,

```math
 |J\setminus A|\ge
 \#\{\text{bad labels counted on }J\}+\lfloor m/3\rfloor-O(1)
```

whenever the bad count there is positive. To see the margin,
the interval of width $`\lfloor m/3\rfloor`$ before the first
bad coordinate gives this many good labels at unreached
lengths, up to bounded exclusions. Each group of bad coordinates
at reached lengths costs a bounded number, and between groups
we gain another such interval up to bounded exclusions.

There are at most $`2C`$ uncounted bad labels. The right
coordinates below $`J_R`$ are in $`Z`$, leaving only the ends
beyond the counted intervals. But every present unreached
eligible length is the parent length at a different bad label.
With at most one missing eligible length we therefore have

```math
 |[c,n]\setminus A|\le
 \#\{\text{all bad labels}\}+1 .
```

Since $`C\le m/100`$ this excludes a positive count on either
interval. Now at most $`2C+1`$ lengths are missing or unreached.
The backward estimate reaches every remaining target. Indeed
a label farther than $`m/2`$ from $`P`$ has at least
$`m/2-C`$ incoming candidates on its own side, while a nearer
one already offers a source. This works also for the child
of an extra short target. This proves the attachment claim
in the required range.

### Changing all eligible positions

Identify all labels of $`P`$. Forests rooted at $`P`$ with one
tree at each root become spanning trees, and conversely. Fix
any target of this form with the same $`H`$ and one position
of each eligible length. We can reach it, preserving the value.

If the target is different, cut an incorrect edge and replace
it by a short edge across its cut, using the attachment claim.
Such a pair exists since short lengths connect all labels.
This frees one eligible length. Insert the desired edge of
that length in thought. Its cycle in the contracted tree
contains an edge outside the target tree. Replace such an edge
by the desired one, again by the claim. This gains a target
edge and never removes one, so in particular preserves $`H`$.
Continue with the newly freed length. When the short edge
is removed we may start again. We use just one short edge
and one missing length between applications of the claim,
and finally obtain the target.

### A target with a large interval

Keep $`H`$ and prescribe the spokes

```math
 \{a,a+j\},\qquad c\le j\le n-a .
```

In the contraction of $`P`$ these identify all of $`[a,n]`$.
They are independent over $`H`$, since every new label past
$`a+m`$ in this interval is untouched by $`H`$. There are
$`a`$ further lengths to insert, with offsets
$`t,\ldots,t+a-1`$. Any two of these offsets together give
full rank on the contraction.

Indeed for offsets $`u<v`$, from a left index $`i<t`$ one
can go by offset $`u`$ to right index $`u-i`$, then by
offset $`v`$ to left index $`i+v-u`$. Repeat to reach
$`[t,v]`$. The same holds on the other side, and these
indices on either side refer to labels of $`[a,n]`$.
Here we used $`N>10(a+m)`$.

Each offset $`u`$ alone gives a nonloop if $`a>0`$. Otherwise
any component away from the contracted interval is closed
under the pairs of offset $`u`$. Pick the least left index
$`i`$ in this component, which must have one by closure.
Its partner at right index $`u-i`$ needs an incident edge
of $`H`$ to belong to that component with $`i`$. But the
offset of that edge is less than $`t\le u`$, giving a
smaller left index.

Rado's theorem now supplies all $`a`$ positions. For the resulting target we
may take the short star at $`a`$. This gives an available interval $`[a,n]`$.
Its short parameter $`n-a`$ is already within the [explicit growth
theorem](growing-intervals.md#sweeping-to-a-specified-position), proving
growth near an end.
