# Leaves at six parents around one gap

- [Both sides of a gap](#both-sides-of-a-gap)
- [Chains of symmetric pairs](#chains-of-symmetric-pairs)
- [Using the prescribed counts](#using-the-prescribed-counts)
- [When only one side has offset zero](#when-only-one-side-has-offset-zero)
- [One zero or none](#one-zero-or-none)
- [Keeping a second gap](#keeping-a-second-gap)
- [An exact test for the second gap](#an-exact-test-for-the-second-gap)
- [Checks](#checks)

## Both sides of a gap

Take a tree with distinct vertex labels $`[0,m]`$ and distinct
absolute edge differences $`[1,m]`$, a graceful order. Suppose the
edges crossing the gap just before label $`g`$ have lengths exactly
$`[k,m]`$. Increase all labels at least $`g`$ by $`n`$, opening $`n`$
places. By the [gap lemma][gap] the missing lengths are
$`[k,k+n-1]`$.

We want to attach a prescribed number of leaves at each old vertex,
using the new places and missing lengths once each. Call each leaf
a request. As in the [mixed gap problem][mixed], number the places
and lengths from 0. At place $`i`$ the label is $`g+i`$, and length
number $`j`$ means $`k+j`$. For old parent label $`p`$ the rule is

- on the left ($`s=+1`$, $`p<g`$), a translation $`j=i+d`$ with
  offset $`d=g-k-p`$,
- on the right ($`s=-1`$, $`p\ge g`$), a reflection
  $`j=n-1-i+d`$ with offset $`d=p-(g+k-1)`$.

We classify all counts for offsets $`-1,0,1`$ on both sides. This
allows up to six parents. For translations alone there are also
[tests with larger offsets][one]. Let $`z_s`$ count the requests of
offset zero on side $`s`$, and $`a_s`$ those of nonzero offset.

**Six parents.** Suppose all offsets are $`-1,0,1`$ and each side
has at least one request of offset zero. No lower bound on any of the
four other counts is needed. The **only** condition for completion is

```math
a_++a_-\equiv(n-1)(a_-+z_-)\pmod2.
```

Indeed this is necessary by summing the length numbers modulo two.
Requiring both zero counts matters. With $`n=3`$ take just one left
zero and right offsets $`-1,1`$. Parity holds, but a right request
must land at length number 1. The other must then start at place 1,
and checking either choice leaves the wrong place for the identity.

## Chains of symmetric pairs

Use the same pairs $`\{j,n-1-j\}`$ for places and length numbers.
Call a pair a level and take consecutive levels from outside toward
the middle. Within a level use $`+1`$ for the smaller member and
$`-1`$ for the larger.

A chain uses one state $`(u,v)\in\{1,-1\}^2`$ per level. Interpret a
state also as a nonzero request, of side $`s=uv`$ and offset $`v`$.
Between consecutive levels with states $`(u,v),(u',v')`$ use

- place $`u`$ of the outer level for length number $`v'`$ of the
  inner one,
- place $`-u'`$ of the inner level for length number $`-v`$ of the
  outer one.

These are precisely the requests encoded by $`(u,v'),(u',v)`$.
For example, in the first assignment the reflection or translation
first takes $`u`$ to $`v'`$ in its own level, then adding $`v'`$ moves
one level inward. Thus transitions have the following rules.

1. Repeating a state uses two copies of its request.
2. Changing between the two states of side $`s`$ uses opposite
   offsets on side $`-s`$.
3. Changing between states of different sides uses one copy of each
   state's request. They differ in just one coordinate.

Close the outer end by sending $`-u`$ to $`v`$ on that level and the
inner end by sending $`u`$ to $`-v`$ there, using the respective end
states. Each end costs one zero offset of side $`-uv`$. This covers
every place and length number once, even for a one-level chain.

There are two variants at the center.

- In an even block the innermost level consists of adjacent numbers.
  We may use the last state's own nonzero request to close the inner
  end, since adding $`v`$ now takes $`v`$ to $`-v`$.
- In an odd block the last state can stand for the single central
  point. The last transition still works, since either move inward
  reaches the center, and either sign fixes it before adding the
  offset on the way out. Omit the inner end request. A single state
  here just uses the outer end request to fix the center.

## Using the prescribed counts

On each side pair opposite nonzero offsets as much as possible, then
pair equal offsets. At most one nonzero request per side remains.
Make a chain for each side $`s`$ using only states of that side.
Every equal pair from $`s`$ calls for a repetition of its state. Every
opposite pair from $`-s`$ calls for a change of state. All repetitions
in this chain are of the same state, so we may put them together at
one end. If there is an unpaired request from side $`s`$, make its
state this end, even if there are no repetitions. A chain with no
transitions uses one state.

For **even** $`n`$ the parity condition means that $`a_s`$ and
$`z_{-s}`$ have the same parity on both sides.

- If neither side has an unpaired request, each chain has at least
  two zeros of the required side to close it.
- If one side does, put its chain innermost, using the unpaired
  request to close it at the center and a zero at the other end.
  Close the other chain with two zeros as before.
- If both do, join the two chains at their designated ends. By rule 3
  this uses exactly the two remaining requests. The new outer and
  inner ends require one zero of each side.

Each case leaves only pairs of zeros of the same side. Use separate
one-level chains for them, outside the others.

For **odd** $`n`$ the two $`a_s`$ have the same parity and just one
$`z_s`$ is odd. If both $`a_s`$ are odd, reserve a central zero from
the side with even zero count. Both zero counts are now odd, and
joining the two chains works as before. If both $`a_s`$ are even, the
chain with an odd supply of zeros uses the single central point as its
last state. It needs just one zero. The other chain uses two, and
pairs of unused zeros go outside. This proves sufficiency. $`\square`$

## When only one side has offset zero

Here is a sharp bound for the [general completion test][complete] at
unit offsets. Suppose $`w=z_+\ge2`$ and $`z_-=0`$. Put $`a=a_+`$ and
$`b=a_-`$. The exact test is as follows.

1. If $`b=0`$, the left offsets must sum to zero.
2. Otherwise require the same parity as before,
   $`a+b\equiv(n-1)b\pmod2`$.
3. If $`n`$ is odd and $`a=0`$, require each of the two right counts
   to be even.

For the last condition, the right maps change parity and all other
maps are identities. Each cycle uses an even number of right maps.
Composing them shows that the alternating sum of their offsets is zero,
so each right count is even. The other necessities follow by summing
as before. With $`w=1`$ the test can fail. Take
$`n=4`$ with right offsets $`-1,1,1`$. A right request of offset 1
can neither start nor end at 0. The one right request of offset
$`-1`$ cannot both start and end there. Thus the identity must fix 0,
and the offset $`-1`$ must fix 1. The map of offset 1 at 3 then
repeats 1.

For sufficiency, if $`b=0`$ use adjacent transpositions and fixed
points. Assume $`b>0`$. We use two small arrangements as well as the
chains.

- Any two pairs of opposite nonzero offsets, each pair from one
  side, fit on two levels. Send both places of the outer level
  inward using one pair, and both places of the inner level outward
  using the other.
- On the innermost level for even $`n`$, a pair of opposite right
  offsets fixes both places.

Pair opposite nonzero left offsets until only $`A`$ equal requests
remain. Every opposite left pair can be used as a change of state
within a right chain. We can add these changes at the outer end of
any such chain, since its outer end closes with a left zero in either
state.

If $`A`$ is odd then $`n,b,w`$ are all odd. As before form two chains,
each with one unpaired request, and join them using those requests.
Use the right chain outside with a left zero, and the left chain
inside ending at the single central point.

Now $`A`$ is even. If $`b=1`$ and $`A>0`$, use the right request
with one left request to pass from a right state to a left state.
Repeat that left state, using the last left request to close at the
center of the even block. This leaves the following cases.

**Both right counts odd.** If $`A>0`$, go from a right state to
the state of the $`A`$ requests and then to the other right state.
This uses two of the $`A`$ requests and one of each right type.
Use up the rest by repetitions of these three states. If $`A=0`$
and there is an opposite left pair, use it with one of each right
type on two levels. If $`a=0`$ then $`n`$ must be even by condition 3,
so use the central pair of right offsets. These last two reductions
leave both right counts even.

**At most one right count odd.** Reserve a lone right request of
the odd count, if any, to close its chain at the center. When one
is reserved, $`b`$ is odd and parity forces $`n`$ even. The other
right requests are now paired by type.

Use a chain for each right type present, repeating its state. If
$`A>0`$, some right pair is available. Replace one repetition by a
move to the left state and back, repeating that left state in between
to use all $`A`$ requests.

**Closing the chains.** Two right ends take two left zeros. If $`n`$
is odd, the last chain can save one by using the single central point.
For an odd right count we already reserved one request to save a zero
at the even center. A lone such request can use its own one-level
chain. With no right requests left we may use a right state with
no repetitions for the paired left offsets. Thus one chain always
fits, and two fit for $`w\ge3`$ by parity. Extra pairs of zeros go
outside.

Only $`w=2`$ with two chains needs care. Here $`n`$ and both right
counts must be even. If $`A=0`$, repeatedly put two opposite right
pairs on two levels until only one type remains. If $`A>0`$ and
both right counts are positive and even, first use one central pair
of right offsets. This gives the earlier construction for two odd
counts, which used just one chain. $`\square`$

## One zero or none

We can finish the classification at unit offsets. Reversing the order
of the places exchanges the two sides and preserves the offsets.

**No zero offsets.** The positive and negative offsets must occur
equally often on each side separately. This suffices. Use the
two-level arrangement above for each two pairs of opposite offsets.
One last pair, if needed, fits on the two middle places.

**Only one zero offset.** Let it be on the left, so $`w=1`$. Use
the preceding three tests and exclude two more cases.

1. $`n`$ is even, $`a=0`$, and the smaller right count is odd.
2. $`n`$ is odd, there are just two nonzero left requests, their
   offsets agree, and the right counts are equal, positive and even.

To see necessity, consider the two places of the outermost level.
If both go to the next level, both places there must come back.
This uses two pairs of opposite offsets, each pair from one side.
If neither goes inward, two zeros are needed unless we have reached
the center. This proves necessity for no zeros, since the last two
places can only take an opposite pair, and an odd size is impossible
by parity.

With one zero, after removing such two-level pieces we must have a
single chain to the middle. Indeed once just one place goes inward,
one length number must be supplied from the next level. The other
place of that next level must go farther inward, since the zero has
been used. This continues to the center. It is exactly the chain
description, starting in a right state, with the appropriate central
variant. A single remaining level or central point is allowed.

In case 1 no left state can be reached and the right state cannot
change. The chain uses just one right type and each removed piece used
two of each, so the smaller count had to be even.

In case 2 the removed pieces again used two of each right type. The
chain must change from a right state to a left one to use the two
identical left requests. These changes use one left request each,
so there are exactly two changes between sides. They go into and
out of the same left state. In between there must be an even number
of switches between left states, each using one of each right type.
No transition can switch between the two right states. If the changes
between sides use different right types, each has odd total, since all
other occurrences are in the switches or in identical pairs. If they
use the same type, that type occurs at least twice more than the
other. Both conclusions are impossible.

For sufficiency, first handle $`b=0`$ as before. For $`b>0`$, the
preceding constructions with one chain still work.
In odd size, the chain ends at the central point. In even size, it
ends with one nonzero request. The only issue is combining two chains
when both right types are present. We detail the choices.

- If an opposite left pair is available, use it to change right
  states, so both right types can be repeated in a single chain.
  Choose the direction to put the reserved final request at its end.
  Any visit to a left state and back replacing a repetition works
  unchanged. If the last opposite left pair was used up with two
  odd right counts, both right counts are now even and $`A=0`$.
- With $`A=0`$ and no such pair, the smaller right count is even by
  the tests. Remove two opposite right pairs at a time until only one
  right type remains.
- With $`A>0`$ and no such pair, first suppose $`n`$ even. The right
  counts have opposite parity. Go from the odd type to the left state
  and then to the even type. Close with one further copy of the even
  type at the center. All remaining counts are even and can be used
  by repetitions.
- Finally take $`A>0`$ and $`n`$ odd with both right counts even.
  For unequal counts remove two opposite right pairs at a time until
  only one type remains. For equal counts $`A\ge4`$ by exclusion 2.
  Go from one right state to the other and back, passing through the
  left state each way. This uses two of each right type and four left
  requests. Again the rest go in repetitions.

This exhausts the possible two-chain cases. $`\square`$

## Keeping a second gap

Consider the [second insertion][second] at a right parent of offset
$`e`$, between two new leaves at the left parent of offset zero.
Suppose again that all first requests have offsets $`-1,0,1`$ and now

```math
z_-\ge1,\qquad z_+\ge |e|+3.
```

This works exactly when $`n+e`$, the number of right requests and the
number of nonzero offsets are all even. In particular the bound on
$`z_+`$ is independent of the four nonzero counts.

Indeed the new gap must be after $`(n+e)/2`$ places. Translations
must stay on their side of it and reflections must cross it, by the
cut test in [the second insertion argument][second]. This forces an
even number of reflections. The parity test then forces an even number
of nonzero offsets.

Conversely reserve the central $`|e|+2`$ places for the identity.
The remaining size is even, and the two remaining zero counts are
positive. The two nonzero counts have the same parity, and each has
the parity of the opposite zero count. Thus the even construction
uses ordinary ends throughout, avoiding the variant for adjacent
central places. All its transitions and ends stay on their side for
translations and change sides for reflections. The required cut is
inside the reserved interval, as desired. $`\square`$

With **no** right zero, assume instead $`z_+\ge |e|+5`$. Require
$`n+e`$, $`a`$ and $`b`$ even with $`a,b`$ as in the preceding test.

- If $`b=0`$, require zero sum on the left.
- If $`a=0`$, require each right count even.

These are again necessary and sufficient. Each cycle must use an even
number of reflections, giving the extra conditions as before.
Reserve the same central places, leaving an even number of identity
requests at least three, hence at least four. Use the preceding
construction with ordinary chain ends only. When $`b=0`$ every
opposite left pair can simply be a change between right states.
Two odd right counts with $`A=0`$ require an opposite left pair,
which is available by the extra condition for $`a=0`$.
No other case needs the special arrangement at the center. Thus the
cut is preserved here too. $`\square`$

## An exact test for the second gap

One can also decide whether the second gap works **without any lower
bound** on the number of zero offsets. We still require the two places
next to it to be identities. The test uses a graph on five vertices
and nonnegative integer counts. It can construct the permutation.

As before require $`h=(n+e)/2`$ to be an integer with $`1\le h<n`$.
We need a permutation fixing $`h-1,h`$ by identities, with every
translation staying on its side of the cut and every reflection
crossing it. By reversing both numberings and negating all offsets,
we can suppose $`e\ge0`$.

### A graph on the four states and one more vertex

First describe a test on complete paired levels away from the center.
Use only ordinary ends of chains, together with pieces of two levels
trading two pairs of opposite offsets as [above][w]. We may optionally
require a particular state $`T`$ at the inner end of the last chain.

Take a vertex for each state and a fifth vertex $`o`$. Use arbitrary
nonnegative multiplicities of these undirected edges and pieces.

- An edge between states, allowing a loop, uses two requests by the
  [transition rules][chains].
- An edge from $`o`$ to a state uses the zero request for closing
  an end there.
- A two-level piece uses four requests. Choose a side independently
  for each of its two opposite pairs. Such pieces need no edges.

The six request totals from these choices must equal the counts
supplied to this test. Require even degrees, counting a loop twice,
and a path to $`o`$ from every vertex of positive degree. For the
optional end require at least one edge from $`o`$ to $`T`$.

Indeed a chain describes a walk from $`o`$ back to $`o`$. Conversely
take an Euler circuit from $`o`$, empty if necessary. Cut it at every
visit to $`o`$ to get chains. We may choose any prescribed incident
edge as the last step, and place all two-level pieces outside. Each
level then uses exactly two requests, so the size is correct.

These are all possibilities when no center variants are allowed.
Across each boundary between consecutive levels, the numbers sent
inward and outward agree. If there are two each way, these two levels
form an isolated piece. If there is one each way, follow the run of
such boundaries. The inward source and outward target specify the
state as in the chain construction. At an end with one unused place,
the only remaining move within that level has offset zero. A level
with no incident moves uses two equal zeros, also a chain. Thus the
test is exact.

### What to remove from the middle

Put $`j=n-1-h`$. In the pair $`\{j,h\}`$, the larger place is fixed
by a left zero. Try the following two cases. In each case subtract
the indicated requests, rejecting any choice giving a negative count.
Use the graph test on the remaining requests.

1. Remove $`[j,h]`$, of size $`e+2`$. Use $`t`$ pairs of opposite
   left offsets and $`e+2-2t`$ left zeros, with $`0\le2t\le e`$.
   No end state is prescribed.
2. For $`e\ge1`$ remove just $`[j+1,h-1]`$, of size $`e`$. Use $`t`$
   pairs of opposite left offsets and $`e-2t`$ left zeros, with
   $`0\le2t\le e-1`$. Prescribe the last state $`T=(-1,1)`$.

For sufficiency use adjacent transpositions and identities in the
removed interval, fixing $`h-1`$ and also $`h`$ in case 1. In case 2
the last state fixes $`h`$ by the inner end rule. All remaining moves
between paired levels respect the cut, proving sufficiency.

For necessity, when $`e=0`$ the prescribed identities give case 1.
Otherwise no reflection can start in $`[j+1,h-1]`$, since its length
number would have to be at least $`h+1`$ but is at most $`h`$.
Nor can it end there, since a start at least $`h+1`$ gives a length
number at most $`j`$. The only possible connections of this interval
to the outside are translations to or from $`j`$. Such connections
must occur in both directions or neither.

If they occur, $`[j,h]`$ is closed, giving case 1. Otherwise
$`[j+1,h-1]`$ is closed. Its adjacent paired level $`\{j,h\}`$ has
an identity at $`h`$, exactly the inner end rule for $`T=(-1,1)`$.
This gives case 2. In either closed interval only identities and
disjoint adjacent transpositions are possible, by starting at the
smallest place and continuing in order. This proves necessity.
$`\square`$

## Checks

[The script][check] generates all six counts from direct assignments
through eleven places. It compares the classification with these sets,
including the two one-zero exceptions. For each possible cut it repeats
the check with the two required identities. It generates the predictions
of the exact test by tabulating chains and two-level pieces directly,
and checks the simpler bounds where they apply.

```sh
uv run scripts/labeling-conjectures/check_leaf_coefficients.py
```

[gap]: graceful-gaps.md#which-gaps-work
[mixed]: graceful-mixed-gaps.md#two-sides-of-a-cut
[second]: graceful-mixed-gaps.md#leaving-a-gap-for-a-specified-vertex
[complete]: graceful-mixed-gaps.md#when-only-completion-is-required
[one]: graceful-nullstellensatz.md#filling-an-interval
[w]: #when-only-one-side-has-offset-zero
[chains]: #chains-of-symmetric-pairs
[check]: ../scripts/labeling-conjectures/check_leaf_coefficients.py
