# Unmarked members in the odd groups

- [The result](#the-result)
- [One extra position](#one-extra-position)
- [An odd initial run](#an-odd-initial-run)
- [The extra position first](#the-extra-position-first)
- [Rows for a gap after ones](#rows-for-a-gap-after-ones)
- [An even initial run](#an-even-initial-run)
- [Verification](#verification)

## The result

Root a diameter-six tree at its center. The root and each of
its children have odd numbers of children. The children of a
depth-one vertex form a group. A member of a group is either
an earlier leaf or active, with a positive number of children,
all leaves. A mark means an odd child count at an active member.

**Theorem.** Suppose all active members of groups of odd
active size are unmarked. In each group of positive even
active size suppose all active members have the same mark.
Then there is a graceful labeling with 0 at the center.

The [mixed-pair argument](graceful-mixed-pairs.md) removes
the uniformity condition on the groups of even active size.

This includes mixtures of positive active sizes of both
parities in [Conjecture 6.1][thesis]. Use the [two-pass
notation][passes].

| Part | Active size | Earlier leaves |
|---|---|---|
| A | Odd | None |
| C | Odd | Positive even |
| B | Positive even | Odd |
| D | Zero | Odd |

Write $`a,c,b,d`$ for the four numbers of groups and
$`n=a+c+b+d`$. The groups in A and C together have $`R`$
active members. In B write the sizes as $`2q_i`$, with
$`Q=\sum q_i`$. Write U and V for the unmarked and marked
groups in B, respectively. By the [even case][even] and the
two passes assume $`R>0`$ and V nonempty.

Try the two passes. The number of marks is even. For failure
we have just two possibilities.

- U is empty and $`R,Q`$ are both odd. Indeed the marked block
  starts at $`R`$, with color sum $`RQ\bmod2`$.
- Both U and V occur, all $`q_i`$ are odd, $`b\equiv R\pmod2`$
  and V has odd size. By the [exchange calculation][exchange]
  all $`q_i`$ have the same parity and if even all contributions
  vanish. Otherwise each V group contributes $`b+1+R\bmod2`$.
  In particular $`d`$ is odd.

## One extra position

Choose a group X from B or D. In the two passes temporarily
count one of its earlier leaves as active. It now belongs to
A if it had one earlier leaf, C otherwise. Order the groups
accordingly. The child counts in the first pass have exactly
one zero, the extra position. The [gap lemma][gap] can now be
used for the last level.

We generally choose X in D or V. Insert it after an odd number
$`k`$ of the $`R`$ active members. Put the zero first in X.
The remaining B groups occur first in forward order with
$`2q_i-1`$ positions each and then with one position each in
reverse order. We can order U before V. In the second failure
case each remaining marked B group now contributes
$`b'+1+R+1\bmod2`$, with $`b'`$ the new number of B groups.
This vanishes if X belongs to D. If X belongs to V, the number
of remaining marked groups is even. In either case the marked
positions in X itself start at an even index and contribute
zero. Thus the whole list passes the parity test.

## An odd initial run

A group X with one earlier leaf can be used after the first A
group if $`a>0`$. One with more can be used after all A groups
if $`a`$ is odd, or after A and the first C group if $`a`$ is
even and $`c>0`$.

For odd $`R`$ try all X in D or V this way. The positive suffix
after the gap consists of adjacent pairs of equal parity. Indeed
X contributes an even block, then $`R-k`$ is even, and either
all remaining B groups are marked or U has even size. In the
latter case the U runs have even length on both traversals and
the two V runs meet in the middle. The gap lemma applies.

For even $`R`$ try X in D. Now both U and V have odd size.
The odd run of $`R-k`$ unmarked members meets the first odd
run from U, giving at least two unmarked members. The middle
marked run is even. The last U run is odd. Thus the suffix
has the same pairing with one final even count, begins with
two even counts, and has length at least five. Again the
gap lemma applies.

If these choices are unavailable, either A is empty or
$`R`$ is even, C is empty and every D group has at least three
earlier leaves.

## The extra position first

Take A empty. If $`R=1`$ use the [single-member theorem][one].
Otherwise every D group has just one leaf. For odd $`R`$ this
also holds for every V group. When $`R=2`$, if a V group X
has at least three earlier leaves put it between the two C
groups, with the zero first. The suffix begins with an even
number of odd counts from X and then at least two even counts,
one from the other C and the next from U. Parity passes as
above and $`k=1`$, so use the [further suffix rule][more].

Now choose X from D, or from V if D is empty. In the latter
case all B groups are marked. Put X first, with its zero
**last**. Put the C groups next. Order B with the groups
having at least three earlier leaves first. When $`R=2`$ also
put an unmarked B group first, possible by the preceding
paragraph.

The test passes. Any marked positions in X now form an even
initial block. The remaining marked B groups either start
their combined block at an even index for odd $`R`$ with U
empty, or have zero contribution by the exchange formula
with X in D. At least three even counts follow the zero
by the order just chosen.

We use a variant of the [early stop][stop]. After the active
steps, including the return through B, go out again through
the B groups with at least three earlier leaves, using all
but two of these leaves per group. Come back through those
groups once. Then cross back through all C groups except
the first, using all but one of each group's earlier leaves.
Stop with the cursor at 2. All these crossings have odd size
and can alternate steps in that group.

The parents now have the following positions.

- At $`-1`$ the first C group needs a positive even count.
- From 0 there are $`n-2`$ ones, followed by the active list
  including the zero.

The negative even count has no effect on parity. The added
initial ones preserve the test by the [stopping calculation][stop],
which is unchanged for a list containing a zero.

If X has an active member with at least three children, put
it last before the zero. Serve the even count at $`-1`$ in
pairs and the odd counts up to the zero by alternating steps,
leaving two requests at that last member. Otherwise all counts
from 0 before the gap are ones, an odd number of them.

## Rows for a gap after ones

It remains to serve a positive even count at $`-1`$ followed
from 0 by $`h`$ ones, a gap, then at least three counts at
least two and an arbitrary positive continuation. Here $`h`$
is zero or odd. Assume the parity test passes.

In the [slot notation][rows] each row takes the initial slots
$`2i-H_i,2t+1+L_t`$ and leaves positive counts starting at
$`q=h+1`$. The width $`w=|H|-|L|`$ equals $`q`$ or $`q+1`$,
so the [signed terminal theorem][signed] finishes. Serve all
but two of the requests at $`-1`$ first in pairs, using
$`H=L=(-1)`$.

| $`h`$ | High | Low | Insert |
|---|---|---|---|
| 0 | −1,2,1 | 3,−1 | |
| 1 | 0,−1,3,2 | 4,−1 | |
| 3 | 0,−1,−1,5,2,6 | 1 | 6,3,4,9 |
| 5 | 0,−1,3,−1,4,2,7,8 | 1 | 2,7,8,5 |

For $`h\ge3`$ the requests taken after the gap are one each
at $`h+2,h+3`$. To increase $`h`$ by four, keep the first
five high entries and the low entry fixed, insert the indicated
four high entries after those five and add four to all the
old remaining entries. For parents take the fixed entries
without the two negative ones. For children take all the
fixed slots. In either case the multiset together with the
insertions is its translate by four with $`0,1,2,3`$ adjoined,
by direct substitution. This proves the formulas by induction.

## An even initial run

Finally take $`R`$ even, C empty, every D group having at
least three leaves. Use X in D after all of A. Now $`k=R`$
is even, the parity test passes and the suffix is exactly the
original B traversal. Apply the [even initial run rules][more].

If $`R\equiv2\pmod4`$ start B with U. This gives an even
count in the first place. For $`4\mid R`$ it suffices to
put a count at least two fourth, or to put such counts both
second and third.

- A U group of size at least six can go first. Three U groups
  of size two also suffice, using the second and third places.
- If V has a group Y of size at least six, put it first if
  all its counts are at least three.
- Otherwise such a Y has a member with just one child. If
  Y has at least three earlier leaves, use the [last singleton
  move][move]. If it has one, take Y as X immediately after
  the first A group, zero first. Order U before the remaining
  V groups. The parity calculation for X in V above applies.
  The suffix begins with an even run of at least six odd
  counts followed by at least two even counts. Use the
  [further suffix rule][more].
- We may now assume one U group of size two and all V groups
  of size two. If there are at least three V groups use three
  of them first, followed by U. If there is just one take U
  first. In either case the fourth position belongs to U.

These cases exhaust the possibilities since U and V have odd
numbers of groups. This proves the theorem. $`\square`$

## Verification

```sh
uv run scripts/labeling-conjectures/check_unmarked.py
```

The [script][code] verifies the two insertion identities and
constructs complete labelings for trees on which the initial
two passes fail.

[thesis]: https://arxiv.org/pdf/1403.1564#page=86
[passes]: graceful-early-leaves.md
[even]: graceful-even-active.md
[exchange]: graceful-early-leaves.md#orders-in-the-even-groups
[gap]: graceful-middle-gap.md
[more]: graceful-middle-gap.md#further-suffixes
[one]: graceful-single-active.md
[stop]: graceful-one-group.md#stopping-the-return-early
[rows]: graceful-slot-residues.md
[signed]: graceful-mixed-centers.md#the-last-interval
[move]: graceful-penultimate.md#returning-to-diameter-six
[code]: ../scripts/labeling-conjectures/check_unmarked.py
