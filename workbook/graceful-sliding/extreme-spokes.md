# Spokes at the two ends

- [Overview](#overview)
- [Forbidding edges at one end](#forbidding-edges-at-one-end)
- [Reducing the number of edges at both
  ends](#reducing-the-number-of-edges-at-both-ends)
  - [A necessary increase at 26 vertices](#a-necessary-increase-at-26-vertices)
  - [Arithmetic restrictions](#arithmetic-restrictions)
  - [A unit leaf without extra spokes](#a-unit-leaf-without-extra-spokes)
  - [A switch of sides can be necessary](#a-switch-of-sides-can-be-necessary)
- [Computational checks](#computational-checks)
  - [Checking the 32 trees](#checking-the-32-trees)
  - [Checking the unit leaf lemma](#checking-the-unit-leaf-lemma)
  - [Testing forbidden edges](#testing-forbidden-edges)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

For the approach via the degree at 0, [at most two
slides](#removing-short-spokes) suffice to remove its shortest edge if its
length is at most 5 and $`N\ge10`$. We can remove the [sixth
spoke](#removing-the-sixth-spoke) in $`O(N^2)`$ slides while keeping the
shorter lengths off 0 for $`N\ge12`$. Allowing 1 and 3 to return temporarily,
we can [clear all seven](#clearing-the-first-seven-spokes) in $`O(N^2)`$
slides for $`N\ge14`$. In a failure of the shortest spoke approach at any
length, a [smallest branch](#short-edges-inside-a-smallest-branch) at that
spoke misses all lengths through the distance of its largest label from $N$.
At the other end of this induction the proposed [one-slide escape for rigid
trees](#a-rigid-tree-can-stay-sealed) fails at every order from 19 vertices
on. The examples require exactly four slides to remove the second-longest
spoke.

[Counting both ends](#reducing-the-number-of-edges-at-both-ends), we can make
all lengths up to $`\sqrt N`$ internal with at most two exceptions, without
increasing the spoke count. Reducing the count all the way to one under
this rule first fails at [26 vertices](#a-necessary-increase-at-26-vertices).
In a class of 32 trees, a temporary increase from nine spokes to ten is
necessary and sufficient to reach an extreme leaf. Under the same rule we can
always reach a [unit leaf](#a-unit-leaf-without-extra-spokes) or a smaller
count, in $`O(N)`$ slides. This is a starting point for [swaps of two
leaves](unit-edge.md#swapping-two-leaves). In the [component on
53 vertices](counterexample.md#other-obstructions) both extremes
have degree greater than 1 and all their incident edges are fixed
even with unrestricted slides.

**Builds on** the [residue class reduction](unit-edge.md#the-residue-class),
the [translation trace](extremal-trees.md#the-translation-trace) and [double
stars](near-stars.md#double-stars).

## Forbidding edges at one end

For $`D\subseteq[1,N-1]`$, take the induced subgraph $`\mathcal S_N(D)`$
where $`p_d>0`$ for every $`d\in D`$. We forbid a set of spokes at 0.
The star at $`N`$ is always present.

**Degree reduction.** *Suppose $`\mathcal S_{N-1}`$ is connected.
Then the following are equivalent.*

- Every $`\mathcal S_N(D)`$ is connected.
- From any tree, one can make 0 a leaf without increasing its
  degree at any step [[5, §2f, C47]][ref].

Indeed, no such path can introduce a new spoke at 0. Once 0 is a leaf
the remaining tree can reach the star at $`N`$ on $`[1,N]`$ by
hypothesis. Conversely, forbid precisely the spokes absent in the
starting tree. Take a path to the star at $`N`$ and stop as soon as a
spoke leaves 0. This decreases the degree. Repeat with the larger
forbidden set until 0 is a leaf.

The test for all $`D`$ [passes through 17 vertices](#testing-forbidden-edges).
A weaker test, still sufficient for the conjecture, takes just the
initial segments $`D=[1,j]`$. Here it suffices to move the shortest
spoke at 0 off that label while keeping all shorter edges away
from 0. The longer edges may use 0 freely. This weaker test
passes through **20 vertices**.

### Removing short spokes

**Two slides.** *Suppose $`e_k`$ is the shortest edge at 0 and
$`N\ge2k`$. For $`k\le4`$ this edge can slide off 0 immediately.
For $`k=5`$ it can do so after at most one preliminary slide.
All other spokes at 0 stay fixed and none are added.*

In particular we can remove all spokes of lengths 1 through 5 in
at most six slides for $`N\ge10`$. Here is a case requiring the
preliminary move, with $`N=11`$ and the edges in length order.

```math
 p=(3,5,2,4,0,0,1,2,0,1,0).
```

Deleting $`e_5`$ cuts off $`\{2,5,7,10\}`$, a union of residue
classes modulo 5 in $`[1,11]`$. Slide $`p_1`$ to 2 and then
$`p_5`$ to 3.

**Proof.** Write $`B`$ for the branch at $`k`$ after cutting $`e_k`$,
and $`C=[1,N]\setminus B`$. A length-$`k`$ pair in $`[1,N]`$ between
the parts suffices. Otherwise both parts are unions of residue classes
modulo $`k`$ [[5, Proposition 12.17(d)]][ref]. The class of 0 belongs
to $`B`$ and that of $`N`$ to $`C`$, ruling out $`k\mid N`$.

A single class with $`s`$ labels cannot form $`B`$. We have
$`s\ge2`$ but only $`s-2`$ available differences, the multiples of
$`k`$ other than $`k`$. If $`k\ge3`$ and $`C`$ is a single class then
$`e_{N-1}`$ forces $`1\in C`$, hence $`N\equiv1\pmod k`$. Now
none of the three positions of $`e_{N-2}`$ works. In making these
comparisons count the actual label 0 on the side of $`C`$.
This settles $`k=2,3`$. At $`k=4`$ both parts would have two classes.
They are both adjacent pairs of residues or both opposite pairs,
so they cannot supply both $`e_1`$ and $`e_2`$ away from 0.

Take $`k=5`$ and orient the edges toward 0, writing arrows from
child to parent. Suppose $`p_h>0`$ and the subtree below $`e_h`$
contains a label with a partner at distance $`h`$ in the other
part of $`[1,N]`$. Slide to this pair. The entire subtree changes
parts. If $`e_5`$ were still blocked, the new and old $`B`$ would
be nested unions of two or three classes. Their difference would
be a single class, impossible for the same reason as above.
This proves the result if any such pair exists.

Suppose there is no such pair. In particular, for $`h<5`$ the
child must have **all** its partners in $`[1,N]`$ on its side.
This test also applies to every descendant. Put $`r=N\bmod5`$
and $`R_j=N-j`$. The following table lists the remaining choices
for the residue set $`U`$ of $`B`$ after testing the four lengths
$`R_1,\ldots,R_4`$ for a position on one side. Use the pairs
$`i,R_{j-i}`$ for $`0\le i\le j`$ to check the row for $`r`$.

| $`r`$ | $`b`$ for $`U=\{0,b\}`$ | Three residues |
| ---: | --- | --- |
| 1 | 2, 3, 4 | 0, 2, 3 |
| 2 | 3, 4 | |
| 3 | 1, 2, 4 | 0, 1, 4 |
| 4 | 1, 2, 3 | |

The two triples have no child for length 1 and 2 respectively.
For $`b=2`$ there is no child for length 1. For the other cases
one can check each short length $`h`$ just at the ends. Whenever
we list possible arrows for it below, no three consecutive terms
of a progression of step $`h`$ are on one side, as seen modulo 5.
Thus the child must lie in the first or last $`h`$ labels.
Exclude $`5,N`$, which already point to 0.

- For $`b=1`$ the arrow of length 2 must be $`2\to4`$. For $`r=3`$
  length $`R_2`$ also needs child 2. For $`r=4`$ it needs 2 or
  $`R_2`$, but the arrow of length 3 must be $`R_2\to R_5`$.
- For $`b=3,4`$ respectively put $`a=1,2`$. We must have
  $`1\to1+a`$. Now length $`5-a`$ cannot use $`1+a\to6`$, since
  the descendant 1 has partner $`6-a\in B`$. At $`r=1`$ this is
  the only candidate. At $`r=2`$ the only other possible child
  is $`R_1`$, leaving neither 1 nor $`R_1`$ for length $`R_1`$.
  At $`r=4`$ length $`R_1`$ already needs child 1.
- This leaves $`r=3,b=4`$. We have $`1\to3`$, so length 3 must
  use $`R_2\to R_5`$ and length $`R_1`$ must use $`R_1\to0`$.
  Length $`R_4`$ has only $`2\to R_2`$ or $`3\to R_1`$. The first
  puts 2 below length 3, yet $`2+3\in B`$. The second puts 1
  below length $`R_4`$, yet $`1+R_4\in B`$.

Every contradiction gives the desired preliminary slide or rules
out the branch entirely.

### Short edges inside a smallest branch

There is a restriction at **every** length $`k<N`$. Suppose that a
spoke $`\{0,k\}`$ cannot be removed while keeping the shorter
lengths off 0. Among the reachable trees with this restriction
choose one minimizing the number of labels of the branch $B$
at $k$. Set

```math
 a=\min B,\qquad z=\max B,\qquad g=N-z,\qquad N=qk+r,\quad 0\le r<k.
```

**Branch theorem.** *We have $`a>g`$. Every nonzero residue of $B$
modulo $k$ is in $`[a,k-a]`$. No length through $g$ occurs in $B$.
In fact if a length $`d<a`$ occurs there, then*

```math
 g<d,\qquad a+d+g\le r,\qquad 3a+d\le k .
```

*By slides inside $B$ we can make this edge a leaf edge
$`\{x,x+d\}`$ with $`x\ge qk+a`$ and $`x+d>N-d`$, the larger
label being the leaf.*

As above $B$ is a union of whole residue classes in $`[1,N]`$.
Root it at $k$. A slide within $B$ preserves minimality. At
any stage, for any internal edge of length $h$, every label
in the part cut off from $k$ has **all** its neighbors at
distance $h$ in $`[1,N]`$ inside $B$. A slide to a neighbor
outside would shrink $B$.

First minimize the sum of the internal positions. Translating
any internal edge left by $`1\le t<a`$ cannot cross its cut,
since the translate lies in $`[1,N]`$. Thus $`k-t\notin B`$
by the reflected [translation trace](extremal-trees.md#the-translation-trace).
This gives the residue bound. Maximizing instead gives
$`k+t\notin B`$ for $`1\le t\le g`$. If $`a\le g`$, then
$`k+a\le N`$ and the period gives $`k+a\in B`$, a contradiction.

**All the contacts point down.** Suppose $`d<a`$ occurs in $B$.
Now minimize the sum of the internal positions **other than**
that of $d$. Cut this edge, getting $U$ away from $k$ and $V$
at $k$. We claim

```math
 y\in U,\quad y+d\le N \quad\Longrightarrow\quad y+d\in U .
```

Otherwise $`v=y+d\in V`$. We cannot have $`v=k`$, by the residue
bound. Let $u$ be its parent in $V$. Temporarily put $d$ at its
lowest available position. No internal edge can slide left by
$d$, so $`u-d`$ is outside the subtree at $u$ by the translation
trace. In particular it is not below $v$ in $V$.

Now attach $U$ at $`yv`$. Unless $`u-d\in U`$, the edge $vu$
can slide to $`\{y,u-d\}`$, a strict decrease. Both translated
labels are positive, and even an exit from $B$ is impossible
by minimality of its size. Thus $`u-d\in U`$. This makes $u$
another upper contact, in place of $v$. Continuing up to $k$
gives a contradiction.

**A single leaf.** No label of $U$ can be below $`qk`$.
The gap $`[qk-a+1,qk-1]`$ misses $B$ and a step $`d<a`$
cannot jump over it. Also $`qk\notin U`$. Otherwise $`qk+d`$
would have to exceed $N$ by the claim and the residue bound.
Then $`U=\{qk\}`$ would have no attachment of length $d$.
Thus $`U\subseteq[qk+a,z]`$.

Each maximal progression of step $d$ in $U$ can use its first
label for the attachment, by stepping down. If there are two
such labels, cut an edge of length $h$ on their path. With
$`b=\min U`$ put the attachment on the side opposite $b$.
Slide the cut edge to $`\{b-h,b\}`$. Indeed $`h<k<b`$ and
$`b-h\notin U`$. Again this decreases the sum or shrinks $B$.
A single progression with more than one label has too few
differences without $d$. Hence $`U=\{y\}`$ with $`y>N-d`$,
so $`d>g`$. Its neighbor $`x=y-d`$ must also be at least
$`qk+a`$, by the residue bound. This gives $`r\ge a+d+g`$.

**The path to the root.** For every length $h$ on the path
from $x$ to $k$, we have $`y-h>0`$ since $`h\le z-a`$.
Thus $`y-h\in B`$, so $`x-h\ge a-d>0`$ and $`x-h\in B`$
as well. Both $x$ and $`x-h`$ have residues in $`[a,k-a-d]`$,
since adding $d$ to each stays in $B$. Consequently the
distance of $h$ to a multiple of $k$ is at most $`k-2a-d`$.
On this path some edge first reaches a multiple of $k$.
Its length has distance at least $a$ to a multiple of $k$,
which gives the final inequality.

[smallbranch]: #short-edges-inside-a-smallest-branch

### Removing the sixth spoke

**Theorem.** *If $`N\ge12`$ and $`\{0,6\}`$ is the shortest
spoke at 0, we can move it off 0 in $`O(N^2)`$ slides while
keeping all five shorter lengths off 0.*

Thus for $`N\ge12`$ all six lengths can be made to miss 0.
The proof uses the branch theorem, then the unit edge in
the **other** tree.

**A change of the branch.** Suppose the conclusion fails.
Use the smallest branch $B$ above, with $`k=6`$. Its complement
$C$ now includes the actual label 0. Describe $B$ and the
positive part of $C$ by residues modulo 6. Each tree has
at least two residues by the [short spoke argument][short].
In any one slide changing the branch, the set moved is a union
of at least two residue classes. Indeed the new and old branches
are nested and their difference is a tree with no edge of length
6. A single full class has at least two labels and too few
available lengths for such a tree.

The residue bound leaves the following cases for $B$.
Its least label $a$ is 2 or 3. We can discard the sets
$`\{0,3\}`$ and $`\{0,2,4\}`$ since they give progressions
missing the difference 6. Thus $`a=2`$, $`g=1`$ and the
possibilities are

```math
 \{0,2,3\},\qquad \{0,2,3,4\},\qquad \{0,2\}.
```

We claim that in each case **no growth of the branch is
possible**. The first two cases are immediate by counting
residues. In the last, $`N\equiv1`$ or $3$ since $`N-1\in B`$.
After growth the positive part of $C$ would have just two
residues. It must retain 1 by length $`N-1`$.

- For $`N\equiv3`$ it retains 1 and 3. None of the five
  positions of length $`N-4`$ is internal to either tree.
- For $`N\equiv1`$ it must retain 5 by length $`N-2`$.
  Thus the old branch, the set moved and the remaining
  positive labels have respective residues
  $`\{0,2\},\{3,4\},\{1,5\}`$. All edges other than the
  sixth spoke and the moving edge must be internal to
  these three sets, with the actual 0 included in the last.
  Neither length 3 nor length 9 has such a position.
  Indeed both give a residue difference of 3, and the
  position starting at 0 ends in the set moved.

**The unit cut.** The unit edge is in $C$ by the branch
theorem. After removing it let $U$ be the part of $C$ away
from 0 and $N$. Every positive unit neighbor of a member of
$U$ lies in $C$, since otherwise the unit edge could grow
$B$. This rules out the first two cases. In the third it gives

```math
 u\equiv4\pmod6\qquad(u\in U).
```

Choose $U$ of minimum size. All distances between its labels
occur in its tree. Indeed both unit neighbors of every label
of $U$ are in $`C\setminus U`$. If an internal length of $U$
has a pair leaving $U$ in $`[1,N]`$, use the unit edge on the
opposite side of its cut and slide to that pair. This shrinks
$U$ or grows $B$. So every internal length is a period of
membership in $U$ on $`[1,N]`$. By the
[residue class argument](unit-edge.md#the-residue-class), $U$ is a
progression using all its differences, or a singleton.

Take $`b\in U`$. In $`C\setminus U`$ follow the path between
$`b-1,b+1`$, starting at the label nearer the middle of
$`[0,N]`$. Its first edge has length
$`h\le\max(b,N-b)`$, since $N$ is odd. Thus $b$ has a
neighbor $t$ at distance $h$ outside $U$. Use the direction
toward the farther extreme. If $`t=0`$ then $`h>6`$.

Attach $b$ by the unit edge to the neighbor opposite $t$
across this cut and slide the cut edge to $`bt`$. Here we
count $B$ on the side containing 0. The slide cannot grow
$B$, so the new unit cut separates $`b-1,b+1`$. One of them
is now in the part away from 0, contradicting its required
residue 4.

**Slide count.** The minima can be replaced by local steps.
After each step take the sixth spoke off 0 immediately if
possible. Otherwise every change in the branch still moves
at least two residues. To enforce $`a>g`$ and the residue
bound, use the indicated translations repeatedly until the
branch shrinks. For a fixed violation the direction stays the
same, so this takes at most $`\binom N2`$ slides.

If the unit is in $B$ after these tests, use the proof for
$`d=1`$, starting at $`y=\max U`$ in that proof. A position
$`y+1`$ exists. Check both this pair and the lowest unit position.
If either leaves $B$, use it to shrink the branch immediately.
Otherwise put the unit at its lowest position and take any
available one-step left translation of a non-unit edge inside
$B$. If there is none, the parent argument supplies such a
translation after choosing a unit contact, possibly leaving
$B$. Each round costs at most two slides and decreases the
sum of non-unit positions or shrinks the branch.

There can be at most one strict shrink while the sixth spoke
stays blocked. Once in the last case above, a reduction of
$U$ costs at most two slides and the final path argument
takes at most two more before the unit edge can grow $B$.
This gives the claimed bound.

[short]: #removing-short-spokes

The [path checker][sixcheck] verifies all 192,044 starts with
the sixth spoke shortest and initially blocked for $`12\le N\le16`$.
It also generates 7,035 test cases with $`17\le N\le60`$ by
matroid intersection. The longest computed route takes seven slides.

```sh
uv run scripts/graceful-sliding/check_sixth.py --exhaustive 16 \
  --max-n 60 --samples 35
```

[sixcheck]: ../../scripts/graceful-sliding/check_sixth.py

### Clearing the first seven spokes

We can go one step farther if we allow two of the earlier
lengths to return temporarily to 0.

**Seven spokes theorem.** *For $`N\ge14`$ we can make every
length through 7 miss 0 in $`O(N^2)`$ slides. If 7 is initially
the shortest spoke, we can keep $`2,4,5,6`$ off 0 throughout.*

First clear the first six lengths by the preceding theorems.
Suppose 7 is still a spoke. We allow 1 and 3 to use 0. Once
7 leaves, clear 1 and then 3 if necessary, by the
[two-slide result][short].

Suppose we cannot remove the seventh spoke. Use $B$ for its
branch and $C$ for the other tree, **including** 0. The positive
labels in each form a union of at least two residue classes
modulo 7, by the [short spoke argument][short]. Choose $B$
smallest. Write $`N=7q+r`$, so $`q\ge2`$ and $`1\le r\le6`$.
The [branch theorem][smallbranch] applies since it only needs
moves with positive endpoints. Thus with $`a=\min B`$ and
$`g=N-\max B`$ we have

```math
 g<a,\qquad B\bmod 7\subseteq\{0\}\cup[a,7-a].
```

Also the unit edge is in $C$. We will show that $B$ cannot
grow either, then use the unit cut or the cut at length 3
inside $C$.

**Possible transfers.** Suppose one slide moves a nonempty
tree $W$ from $C$ to $B$, leaving $L$ on the side of 0. Then
$W$ is a union of whole classes, and it cannot be a single
class. That would be a tree on a progression of step 7, missing
that difference. In particular $`2\le |W\bmod7|\le3`$.
Nor can $W$ be cut into two trees each a union of whole classes.

Here are all the candidates. A string denotes the residues of
the positive labels. A dagger on $W$ requires the moving edge
to have one of the six lengths just below $N$.

| $r$ | $B$ | Possible $W$ |
| --- | --- | --- |
| 1 | 02 | 34, 35 |
| 1 | 03 | 24, 25, 45†, 46, 245 |
| 1 | 023 | 45† |
| 1 | 024 | 35† |
| 1 | 025 | 34† |
| 1 | 034 | 25 |
| 2 | 03 | 45, 46, 56 |
| 3 | 02 | 45, 56 |
| 4 | 03 | 56 |
| 5 | 03 | 16, 46 |

To obtain the table enumerate the sets $B$ above with
$`0\in B\bmod 7`$, and split the remaining residues into
$W,L$ with $`r\in L\bmod7`$. For $`1\le j\le6`$ test
$`\{i,N-j+i\}`$, $`0\le i\le j`$. Require a pair internal
to one of the three sets, with the actual 0 counted in $L$.
One length may fail this test if it offers both a $WB$ and a
$WL$ pair. The dagger marks these cases.

**Moving by the unit edge.** Suppose first that 1 is the
moving length. We can attach $W$ by a unit edge to $B$ at
any contact. We use two facts from the unstarred entries
with such a contact.

1. A full class in $W$ has a unit contact to $B$ at every
   label of the class.
2. Each length not divisible by 7 occurring between labels
   of $W$ has a pair from $W$ to a positive label of $L$.

For the first fact check neighbors modulo 7, allowing for
the actual 0. For the second, a length $`h\le N-7`$ has all
seven starts available modulo 7. Test both signs of each
nonzero residue difference in $W$. For $`h>N-7`$ use the
same six lists of pairs as for the table, skipping start 0.
The [residue check][sevencheck] includes both tests.

In the tree on $W$ the paths joining the contacts of the
first fact can only use multiples of 7. Otherwise cut the
edge in question and use the unit attachment to $B$ on
the side opposite the $W$ endpoint of the pair in the second
fact. Slide to that pair. This sends a proper part back to
$L$, impossible by the observation on cutting $W$. Hence
the whole class is connected within itself, again impossible
without length 7.

**Carrying the unit edge.** Suppose the moving length is
different and the unit edge is inside $W$. Cut the latter.
Before the transfer the piece away from 0 cannot have a
unit contact to $B$, by the preceding paragraph. After
the transfer the piece away from 0 cannot have one to $L$,
since it would give the forbidden split of $W$.

These must be opposite pieces. Indeed no $W$ in the table
contains three consecutive labels. Thus the two pieces
contain all the contacts to $L$ and all those to $B$,
respectively. In the case 245 a label of residue 2 has
both kinds of contact. Otherwise $W$ must consist of two
adjacent classes to contain a unit edge. Neither is residue
1, and each has its outside neighbor in the same set at
every occurrence. The two pieces would each be one full
class, or one would be empty. Both are impossible.

**Leaving the unit edge behind.** Now the unit is in $L$.
No further growth is possible since $L$ has at most three
positive classes. So every label on the far side of the unit
cut has both unit neighbors in $L$. The positive residues of $L$
contain no three consecutive ones, by the table. The only
possibility is the single label 1 with neighbors 0 and 2.

Take the first edge from 2 toward 0 after removing the unit
edge, of length $`h<N`$. Attach 1 to whichever of 0 and 2
is opposite $`1+h`$ across this cut. Then slide the cut edge
to $`\{1,1+h\}`$. If $`1+h`$ is outside $L$ we count it
with 0. This grows the seventh branch or puts 2 on the far
side of the unit cut. Either is impossible. This exhausts
the transfers.

**The unit cut in the fixed complement.** Return to the
smallest $B$. Write $U$ for the piece of $C$ away from 0
when the unit edge is cut. It misses $N$ as well. Every
label in $U$ has both unit neighbors in $C$. The possibilities
for those labels are very limited.

- Label 1 is possible if $`2\in C`$.
- All other labels have residue 5, except that for $B$ of
  type 02 we also allow 4. Type 02 requires $`r=1,3`$.

Indeed residue 0 belongs to $B$, and its other residues
are among $`2,3,4,5`$. They include 2 or 3, since $`a\le3`$.
Check the two neighbors. For residue 5 we need 4 and 6
outside $B$, so $B$ is of type 02, 03 or 023. In each case
$`r\ne6`$ by $`g<a`$. Call all labels in $C$ other than
$`0,N`$ with both neighbors in $C$ eligible. Each eligible
label $u$ has its own **ineligible** unit neighbor $`w(u)`$,
different for different $u$. Use 0 for 1, the predecessor
for residue 4 and the successor for residue 5.

We claim that $U$ is always a singleton. To see this put

```math
 M(u)=\max(u,N-u),\qquad M=\max_{u\in U} M(u).
```

In $`C\setminus U`$ any edge separating two of the $`w(u)`$
has a length $h$ with no allowed contact from $U$ to its
complement. Indeed, if $`v\in U`$ has such a contact to
$t$, attach the unit edge to a $`w(u)`$ opposite $t$ across
the cut. Count $B$ on the side of 0. Sliding to $vt$ would
grow $B$ or put an ineligible label on the far side of the
new unit cut.

A separating length $`h\le M`$ is therefore a period of $U$
on $`[1,N]`$. It is at most the diameter of $U$. Otherwise
there would be a contact from the minimum to the right or
the maximum to the left. Even if the only target is 0,
then $`h=M\ge7`$ and the position is allowed.

Contract all edges longer than $M$ in $`C\setminus U`$.
The $`w(u)`$ stay distinct. Only one length above $M$ can
meet any of them, namely $`M+1`$, and their mutual distances
are at most $M$. For the last assertion, eligible labels
other than 1 are between 4 and $`N-2`$, and 1 with neighbor
0 gives $`M=N-1`$. Thus to join the $`w(u)`$ requires at
least $`|U|-1`$ of the periods above. Each is a difference
from $`\min U`$ to another label in $U$. This leaves no
length for an edge at the minimum **within** $U$. The claim
follows.

**Changing the singleton.** For $`U=\{u\}`$, take the path
between its two unit neighbors in the other tree. Some first
edge from one end has length $`h\le M(u)`$. The only possible
exceptional length is $`M(u)+1`$, and the two first edges
are distinct unless the path consists of one edge, which
has length 2. Take a target at distance $h$ from $u$, toward
the farther end of $`[0,N]`$, so a target of 0 is allowed.
Attach $u$ by the unit edge on the opposite side of the cut
and slide the cut edge to this target from $u$.

The new singleton must be a neighbor of $u$. Thus we are
in type 02 with consecutive eligible labels $`x,y=x+1`$.
In particular $`x\equiv4\pmod7`$. Deleting lengths $`1,h`$
isolates those two labels. Indeed in the change of singleton
the unit edge is fixed at $xy$ and the cut edge was the only
other link to the second singleton. With $xy$ in place we
may put length $h$ at any allowed contact from either label.

We show that $N$ is even. Give either label the name $p$,
the other $q$, and let $`z=2p-q`$ be the outside neighbor
of $p$. We can put length $h$ from $q$ to a label $`t\ne z`$.
There is a target since length $h$ has attached $q$ before.
If it is $z$ then $`h=2`$ and we can use the opposite direction
as well, since $`x\ge4`$ and $`y\le N-3`$.

In the tree on the remaining labels of $C$, take the first
edge from $z$ to $t$. Its length must exceed $`M(p)`$.
Otherwise, with $p$ the unit leaf, repeat the preceding slide
on this edge of the path from $z$ to $q$. The new far side
contains $z$ or contains both $q,t$, contradicting eligibility
or the singleton claim. Thus for **each** of $`x,y`$ the
outside neighbor has strictly larger $M$ than the label itself.

For odd $N$ this forces $`2x=N-1`$ and both first edges
would need the same length $`M(x)+1`$. They cannot be the
same edge since the outside neighbors are at distance 3.
This proves the assertion.

**Using length three.** For type 02 with $N$ even we may
go directly to this step. Length 3 is in $C$ since the only
differences in $B$ are $`0,\pm2`$ modulo 7. The two lengths
just below $N$ are forced at $`\{1,N\}`$ and $`\{0,N-2\}`$,
since $`2,N-1\in B`$.

Let $V$ be the side of the length-3 cut away from 0. All
neighbors of any $`v\in V`$ at distance 3 in $`[0,N]`$
belong to $C$. Testing modulo 7 gives

```math
 v=3\quad\text{or}\quad v\equiv1\pmod 7,\qquad
 3\le v\le N-3.
```

Indeed 1 and $`N-2`$ are excluded by the forced edges.
Consequently both neighbors of every $v$ are outside $V$,
and neither can be on the far side of **any** such cut.
Also $`|2v-N|\ge3`$. For residue 1 use $`r=1,3`$ and the
fact that $`2v-N`$ is even.

Minimize $`|V|`$. Every internal edge length is a period of
$V$ on $`[1,N]`$. Otherwise attach length 3 on one side of
the internal cut and slide to a contact on the other, reducing
$V$ or growing $B$. Hence the lengths in $V$ exhaust all
differences from $`v=\min V`$, by counting. Take the first
edge on the path between $`v-3,v+3`$ from the neighbor nearer
the center. Its length is at most $`M(v)`$, so $v$ has a
contact of this length toward the farther end. Put length 3
from $v$ to the neighbor opposite the target across the cut,
then slide to the contact. This grows $B$ or puts one of the
two excluded neighbors on the new far side, a contradiction.

**Number of slides.** As for the sixth spoke, the choices by minimality can be
made locally. Check for a removal of 7 after every step. Enforce the bounds on
$`a,g`$ and the residues by repeated translations, and move the unit edge out
of $B$ by the [one-sided leaf
theorem](extremal-trees.md#a-leaf-from-a-margin-on-just-one-side) on the
reflected interval $`[1,N]`$. In the latter argument stop on shrinking $B$,
since the leaf would have to be $N$. Each test takes $`O(N^2)`$ slides and
there are at most three strict shrinks while 7 stays blocked.

Before growing $B$ check for a growth by the unit edge first.
The transfer arguments use only a bounded number of further
slides. A nonsingleton $U$ gives a separating edge and a
contact immediately, and the argument with two singletons
also takes a bounded number of slides. In the last step
each reduction of $V$ costs at most two slides. This gives
the claimed bound.

The [checker][sevencheck] also executes the construction from every
tree for $`14\le N\le17`$ whose shortest spoke is 7 and whose
seventh edge cannot slide off 0. This gives 4,686,405 starts.
Another 21,105 were sampled through $`N=60`$. It checked the tree
after each move. The largest observed upper bound on a path length
was 12.

```sh
uv run scripts/graceful-sliding/check_seventh.py --exhaustive 17 \
    --max-n 60 --samples 35
```

[sevencheck]: ../../scripts/graceful-sliding/check_seventh.py

### A rigid tree can stay sealed

Consider the opposite end of the induction. The only spokes at
0 have lengths $N$ and $`m=N-1`$, and $m$ is a leaf. A move
inside $`[1,N-2]\cup\{N\}`$ is called internal here. Call the
tree *sealed* if no edge of length $`d<m`$ can slide to
$`\{m-d,m\}`$. Put $`F_d`$ for the part cut off from $N$
by removing the edge of length $d$. A sealed tree is *rigid*
if no internal slide increases

```math
 \left(\max F_1,\ \sum_d p_d\right)
```

in lexicographic order. It was conjectured that **every rigid
tree has an internal slide to an unsealed tree**
[[5, §2l, C55]][ref].

**Counterexamples.** *C55 fails at every order from 19 vertices
on. It holds at all smaller orders. Our examples need exactly
two internal slides to become unsealed. They need exactly four
slides to remove the spoke of length $m$ while keeping all shorter
lengths off 0.*

Indeed to move the spoke to $`\{1,N\}`$ we must first attach
something at the leaf. The four-slide paths below also show
why these examples do not refute sliding.

At 19 vertices an example in the original coordinates is

```math
 p=(11,7,13,4,5,8,6,10,9,8,1,3,3,1,3,2,0,0).
```

The nine internal slides give the following new positions.
In every case $`\max F_1=11`$ stays put, the sum drops and the
tree stays sealed.

| Length | 1 | 2 | 3 | 8 | 9 | 12 |
| --- | --- | --- | --- | --- | --- | --- |
| Positions | 10 | 5 | 3, 6, 10 | 2, 5 | 7 | 1 |

A shortest path out is
$`p_2=5,\ p_5=7,\ p_{12}=5,\ p_{17}=1`$ in order.

**Cut test.** From now on reflect the labels by $`i\mapsto N-i`$,
and write $`x_d=N-d-p_d`$. On deleting the old 0 and its leaf we
have a tree on $`[0,m]\setminus\{1\}`$, with lengths
$`1,\ldots,m-1`$. Use $`F_d`$ for the reflected set, now away
from 0. We are minimizing $`(\min F_1,\sum_d x_d)`$.

The tree is sealed just when $`d+1\notin F_d`$ for every $d$.
For the effect of an internal slide of length $d$ to the pair
$P$, keep $`F_d`$ and replace every $`F_h`$, $`h\ne d`$, by

```math
 F_h\ \mathbin{\triangle}\ F_d
 \quad\text{if }P\text{ crosses the old cut of }h.
```

Indeed this is the side missing 0 that separates the ends of
edge $h$ and no other new tree edge. Thus an exit at $h$ occurs
exactly if $`h+1\in F_d`$ and $P$ crosses the cut of $h$
[[5, Proposition 12.44]][ref].

**An infinite family.** For $`m\ge22`$ put $`R_i=m-i`$ and take
the positions in length order

```math
 (6,R_9,2,R_{10},R_9,4,R_{10},\
    \underbrace{0,\ldots,0}_{m-15},\
    2,6,3,2,3,0,0).
```

Here are all far sides and all other internal positions.
A dash means none. In the row for $j$ the position $j$ is
available only if $`2j\le m`$. The range for this row is
$`[8,R_{11}]\setminus\{10\}`$.

| $d$ | $`F_d`$ | Other $`x_d`$ |
| --- | --- | --- |
| 1 | 7 | 7 |
| 2 | $`R_7`$ | $`R_7`$ |
| 3 | 5 | 5 |
| 4 | $`R_6`$ | $`R_6`$ |
| 5 | $`R_4`$ | — |
| 6 | 4 | — |
| 7 | $`R_3`$ | — |
| $j$ | $j$ | $j$ if in range |
| 10 | 4, 10 | 4, 10 |
| $`R_{10}`$ | $`R_{10},R_6,R_3`$ | 4, 7 |
| $`R_9`$ | $`R_9,R_7,R_4`$ | 2, 5 |
| $`R_8`$ | $`R_8`$ | — |
| $`R_7`$ | $`R_5`$ | — |
| $`R_6`$ | 6, 7 | — |
| $`R_5`$ | $`3,6,7,m`$ | 5 |
| $`R_4`$ | $`2,5,R_5`$ | — |
| $`R_3`$ | $`6,7,m`$ | — |
| $`R_2`$ | $`2,3,5,6,7,R_5,R_2,m`$ | — |
| $`R_1`$ | $`R_1`$ | — |

To read the table, the edges at 0 directly attach labels
$`8,\ldots,R_8`$ and $`R_2,R_1`$. From $`R_2`$ hang 2 and 3.
Below 2 are 5 and $`R_5`$, and below 3 the chain $`m,6,7`$.
The other five leaves attach at $`10,R_{10},R_9`$. This accounts
for the whole tree. The last column follows by stepping $d$
in either direction from each member of $`F_d`$.

In particular the tree is sealed. Every change increases $`x_d`$.
For the unit cut the only change of membership is when
$`x_{R_{10}}`$ goes to 7, which adds labels above 7. Thus we
have rigidity.

For each row with a move, neither new endpoint belongs to any
$`F_h`$ with $`h+1\in F_d`$. For example at $`d=R_{10}`$
these forbidden sets have union $`\{R_{11},R_5,2,5\}`$,
missing both $`\{4,R_6\}`$ and $`\{7,R_3\}`$. For the variable
row check $`j-1`$. Its far side is the singleton $`j-1`$ except
at $`j=8,11`$, where it is $`\{R_3\}`$ or $`\{4,10\}`$
respectively. Thus no move unseals.

Now put $`x_{R_{10}}=7`$ and $`x_{R_5}=2`$. The first move
hangs $`R_3`$ below 7. The second attaches it to 2, carrying
the chain $`7,6,m`$ with it. This puts both $`R_3`$ and $m$
in $`F_{R_4}`$. Move $`x_{R_4}`$ to 1, attaching this part
to the missing label. The spoke of length $m$ can now move
to $`\{0,m\}`$ in the reflected coordinates.

**Checking the cutoff.** The [direct checker][rigidpy] includes
the five smaller examples $`17\le m\le21`$ and their paths.
It tests every internal move by rebuilding the original tree
and testing every possible attachment at the leaf.

To [exhaust the smaller orders][rigidcpp] it suffices to generate
sealed trees where no $`x_d`$ can decrease. Indeed in a rigid
tree $`x_1=\min F_1-1`$ by the unit slide at the minimum,
and a move keeping this edge cannot increase $`\min F_1`$.
At least one of its two endpoints must stay on that side.

In the search identify the missing label 1 with 0. For each
chosen edge of length $d$ keep a partition given by the other
chosen edges, the pair $`\{1,d+1\}`$ and all length-$d$ pairs
with lower endpoint below $`x_d`$. If the ends of the chosen
edge are together, prune. In a tree satisfying the tests all
these additional pairs stay on one side of its cut. Conversely,
at a completed tree separation in this partition verifies all
the required noncrossings. Apply the cut test for rigidity
and exits at each completion.

| Vertices | Sealed minima | Rigid | Without an exit |
| ---: | ---: | ---: | ---: |
| 14 | 585 | 2 | 0 |
| 15 | 2,889 | 6 | 0 |
| 16 | 14,168 | 64 | 0 |
| 17 | 76,200 | 356 | 0 |
| 18 | 422,452 | 2,085 | 0 |
| 19 | 2,535,929 | 13,223 | 3 |
| 20 | 15,791,222 | 92,484 | 36 |

There are no rigid trees at smaller orders in the range
$`N\ge4`$ of the question.

```sh
cd scripts/graceful-sliding
uv run check_rigid.py --max-vertices 80
clang++ -std=c++20 -O3 check_rigid.cpp -o /tmp/check_rigid
/tmp/check_rigid 5 20
```

[rigidpy]: ../../scripts/graceful-sliding/check_rigid.py
[rigidcpp]: ../../scripts/graceful-sliding/check_rigid.cpp

## Reducing the number of edges at both ends

For $`N\ge2`$ let $`S`$ consist of the lengths below $`N`$ whose
edge meets 0 or $`N`$. Call these edges spokes in this section.
A slide that keeps $`|S|`$ constant keeps $`S`$ itself. It can
move a spoke to the other end. Write $`n=N-1`$, so $`n\in S`$.

**Monotone spoke reduction.** *Can we always reach $`S=\{n\}`$
without increasing $`|S|`$ at any step?* The
[search](computation.md#checking-reflections-and-spokes) gives a positive
answer through $`N=24`$, that is, **25 vertices**. The
[counterexample below](#a-necessary-increase-at-26-vertices) shows that
the answer is **no** at $`N=25`$, even if we only ask for an extreme leaf.

A positive answer at every order would imply the conjecture by
induction. When $`S=\{n\}`$ the edges of lengths $`1,\ldots,N-2`$
form a tree on $`[1,n]`$, and either 0 or $`N`$ is already a leaf.
The two extreme stars are [connected](near-stars.md#double-stars).

In fact it suffices to reach $`|S|\le2`$. If $`S=\{n,d\}`$,
deleting the two extremes gives two trees on $`[1,n]`$. If
$`1,n`$ are in the same tree we can put length $`n`$ at either
end. Choose the end already used by $`d`$. Otherwise the edge
$`\{1,n\}`$ is absent, so $`d=N-2`$. Sliding length $`d`$ to
that edge joins the two trees, again giving an extreme leaf.

### A necessary increase at 26 vertices

Take $`N=25`$ and the following lower endpoints in order of length.

```math
 p=(12,1,10,10,15,15,15,7,6,5,8,11,3,10,0,9,0,0,0,3,4,3,2,0,0).
```

Here $`S=\{15,16,17,18,19,21,22,23,24\}`$. The class reachable while
keeping $`S`$ fixed consists of **32 trees**. All have degrees 6 and 5
at 0 and 25 respectively, and none admits a slide decreasing $`|S|`$.

**The 32 trees.** Remove the edges of lengths $`1,3,4,12`$. This leaves
the four isolated labels $`I=[11,14]`$ and a tree $`K`$ on the other
labels. Choose $`u\in I`$ and write the three remaining labels in
increasing order as $`a,b,c`$. Attach these labels to $`K`$ as follows.

| Label | Length | Neighbor in $`K`$ |
| :--- | :--- | :--- |
| $`a`$ | 12 | $`a+12`$ |
| $`b`$ | 3 | $`b-3`$ or $`b+3`$ |
| $`c`$ | 4 | $`c-4`$ or $`c+4`$ |

Finally join $`u`$ to $`u-1`$ or $`u+1`$ by the unit edge. The displayed
tree has $`u=12`$. The four choices of $`u`$ and three independent
binary choices give $`4\cdot2^3=32`$ trees, all with the same spokes.
To move $`u`$ one step within $`I`$, put the unit edge between it and
the next label. Slide that label's attachment to $`u`$, preserving its
length. The next label now plays the role of $`u`$. This reaches all
four choices, and each binary choice can be changed by a single slide.

**Closure.** Consider any slide that does not increase $`|S|`$. A
unit slide can only change the neighbor of $`u`$. Cutting an attachment
separates its label and possibly $`u`$ from $`K`$. For lengths
$`12,3,4`$ respectively, the separated labels lie in
$`[11,12],[12,13],[13,14]`$. Indeed the $`i`$th attached label occupies
position $`i`$ or $`i+1`$ in $`I`$, and if it is joined to $`u`$ they
occupy those two positions together. The table gives all internal
pairs of the required length from those labels. Thus an attachment
slide stays in the family.

It remains to check the edges of $`K`$.

- For lengths $`2,5,6,7,8,9,10,11`$ the labels
  $`1,20,21,22,7,6,5,8`$ respectively stay leaves. In each case the
  current edge is the only internal pair of its length at that leaf.
- Cutting length 13 separates 16 and possibly some of $`\{12,13\}`$.
  Only the attachment of length 3 can meet 16. Cutting length 14
  separates 10 and possibly some of $`I`$. In each case the extra
  labels have no internal partner at the required distance, and 16
  or 10 has only its current partner.
- Lengths 15 through 24 cannot meet $`I`$, so check their cuts in
  $`K`$ alone. In order, the sides away from 0 are

```math
 \{5,6,7,15,20,21,22\},\ \{9\},\ \{17\},\ \{18\},\ \{8,19\},
 \ \{23\},\ \{4\},\ \{1,3,16,23\},\ \{2\},\ \{10,24\}.
```

For each cut the current edge is the only crossing pair of its length.
For instance, the other pairs of length 15 meeting the first set are
$`\{5,20\},\{6,21\},\{7,22\}`$, all inside it. This proves closure.

**Reaching an extreme leaf.** From any of the 32 trees make these
successive assignments.

```math
 p_5=20,\qquad p_{15}=5,\qquad p_5=1.
```

First move the leaf 20 from 15 to 25. Then reattach the branch of 15
by $`\{5,20\}`$, and finally replace $`\{20,25\}`$ by $`\{1,6\}`$.
The counts are $`9\to10\to9\to8`$. Three slides are optimal for a
decrease since the first change in the count must add a spoke and each
slide removes at most one. Continue with

```math
 p_2=4,\quad p_{22}=1,\quad p_{21}=2,\quad p_{23}=1,\quad
 p_5=4,\quad p_{16}=7.
```

All nine slides use only labels outside $`I`$, so it suffices to check
them on $`K`$ alone. The remaining spokes have lengths
$`17,18,19,24`$ and all meet 0. Deleting the leaf 25 leaves a graceful
tree on $`[0,24]`$. By [connectivity through 25
vertices](computation.md#checking-reflections-and-spokes) it can reach
the star at 0 with $`\{0,25\}`$ held fixed. Thus the entire class lies
in the star component of $`\mathcal S_{25}`$.

### Arithmetic restrictions

Fix a class under slides preserving $`S`$, and suppose no member
has a slide decreasing it. In any member the internal forest on
$`[1,n]`$ has one tree $`B_d`$ per $`d\in S`$, containing its
spoke's internal endpoint. The following restrictions hold.

1. $`B_d`$ is a union of residue classes modulo $`d`$ on $`[1,n]`$.
   Otherwise an internal pair of length $`d`$ leaves $`B_d`$ and
   we can slide the spoke to that pair.
2. A left spoke forces all the positive multiples of $`d`$
   up to $`n`$ into $`B_d`$. A right spoke gives their images
   by reflection in $`N/2`$. In particular if $`d`$ divides
   $`N`$ the spoke can switch sides.
3. For two spokes $`d,e`$ on the same side we have
   $`\mathrm{lcm}(d,e)\ge N`$ by disjointness. For opposite
   sides there is no equality $`N=id+je`$ with $`i,j>0`$,
   since $`id=N-je`$ would belong to both trees.

Thus **all but at most two** lengths through $`\sqrt N`$ are
internal, one possible exception per end. If two exceptions
occur, neither can switch sides. Also $`\gcd(d,e)`$ does not
divide $`N`$. Otherwise choose $`1\le i\le e/\gcd(d,e)`$ with
$`id\equiv N\pmod e`$. Then $`id\le de<N`$, which gives the
forbidden equality.

There is a restriction on changes of these trees as well.
An internal slide transferring labels from $`B_d`$ to $`B_e`$
moves the branch cut off from the spoke of $`B_d`$. By taking
set differences before and after, this branch is a union of
whole classes both modulo $`d`$ and modulo $`e`$. For the two
short exceptions let $`g=\gcd(d,e)`$. Each class modulo $`g`$
is wholly in or out of the branch. Indeed every compatible
pair of residues modulo $`d,e`$ occurs in $`[1,n]`$ by
$`\mathrm{lcm}(d,e)<N`$. The branch misses the two distinct
classes of the spoke endpoints modulo $`g`$. In particular
for $`g=2`$ no such transfer is possible.

### A unit leaf without extra spokes

**Unit leaf lemma.** *For $`N\ge3`$, from any tree we can reach a tree with
smaller $`|S|`$, or one with a unit leaf whose unit edge misses 0 and $`N`$,
in $`O(N)`$ slides that never increase $`|S|`$.*

The [unit leaf theorem](unit-edge.md#reaching-a-leaf-on-the-unit-edge)
does not suffice, since its slides can add spokes. We redo its two steps with
the positions restricted to $`[1,n]`$, which we call the internal labels. A
partner of a label $`x`$ at distance $`h`$ is one of $`x\pm h`$.

If the unit edge is a spoke, its cut splits the internal labels, since the edge
of length $`n`$ keeps one of them with the extremes. Slide it to two consecutive
internal labels across the cut, which decreases $`|S|`$. Otherwise let $`U`$ be
the side of the unit cut missing 0 and $`N`$. Continue until $`|U|=1`$ or
$`|S|`$ drops. One of $`1,n`$ is on the other side by the edge of length $`n`$.
Reflect if necessary to get $`n\notin U`$.

**A residue class.** Suppose an edge of length $`h`$ cuts the tree on $`U`$ into
$`P,Q`$, where $`P`$ has a unit neighbor and $`Q`$ a partner at distance $`h`$
among the internal labels outside $`U`$. Use the first for the unit edge and
then slide the edge of length $`h`$ to the second. Now $`P`$ replaces $`U`$.

If no edge allows this and $`|U|\ge2`$, we claim that $`U`$ is a full residue
class $`a,a+p,\ldots,z`$ in $`[1,n]`$ with $`p\ge2`$. Its edges then have the
lengths $`p,2p,\ldots,z-a`$. Let $`H`$ be the smallest subtree of $`U`$
containing all its labels with an internal unit neighbor outside $`U`$. The
length $`h`$ of any edge of $`H`$ is a period of membership in $`U`$ on
$`[1,n]`$, since both parts of its cut have such a label.

- The label $`\max U<n`$ is in $`H`$ and $`\max U+1\notin U`$. For an edge
  $`\{x,x+h\}`$ of $`H`$ we have $`x+h<n`$, so $`x+1`$ and $`x+h+1`$ are both in
  $`U`$ or both outside. Hence $`x+1\notin U`$ for every label $`x`$ of $`H`$.
  Both ends of a run of $`U`$ are in $`H`$, except that 1 may not be. So a run
  not containing 1 is a single label.
- Suppose $`U`$ has a run $`[1,r]`$ with $`r\ge2`$. It is not all of $`U`$,
  since its tree would need $`r-1`$ of the lengths $`2,\ldots,r-1`$. So $`H`$
  has an edge $`\{y,y+h\}`$ with $`y\le r<y+h`$. If $`h\le r`$, the period gives
  $`r+1\in U`$. If $`h>r`$, it puts $`1+h`$ and $`2+h`$ in $`U`$, giving a
  second run with more than one label. Both are impossible.

Thus no two labels of $`U`$ are consecutive, all of them are in $`H`$ and every
length in $`U`$ is a period. For $`a=\min U`$ each of these $`|U|-1`$ lengths
$`h`$ gives $`a+h\in U`$, so they are all the differences from $`a`$. The least
of them is itself a period, which proves the claim.

Put $`h=z-a`$. The edge of this length is $`\{a,z\}`$. Let $`K`$ be the rest of
the tree, on the labels outside $`U`$. The length $`g`$ of an edge of $`K`$ is
not a difference of $`U`$, so partners at distance $`g`$ from labels of $`U`$
are in $`K`$.

**If $`a\ge2`$.** Let $`\{b,c\}=\{a,z\}`$. Suppose the cut of an edge $`e_g`$ of
$`K`$ separates a unit neighbor of $`b`$ from an internal partner of $`c`$ at
distance $`g`$. Put the unit edge from $`b`$ to this neighbor and slide $`e_g`$
to this partner of $`c`$. If $`e_g`$ was a spoke then $`|S|`$ has dropped.
Otherwise suppose the cut also separates two internal labels at distance $`h`$.
Slide $`\{a,z\}`$ there. The part of $`U`$ containing $`b`$ replaces $`U`$. Call
this an exchange. We may also interchange $`b,c`$.

All of $`b\pm1,c\pm1`$ are internal. Let $`m(x)=\max(x-1,n-x)`$ be the largest
distance from $`x`$ to an internal label, and take $`m(b)\le m(c)`$. Let
$`w=b+\epsilon`$ be the neighbor of $`b`$ in $`U`$'s direction, so
$`\epsilon=1`$ for $`b=a`$ and $`-1`$ for $`b=z`$. We have
$`2a\le n-1`$ and $`2z\ge n+3`$. Indeed $`a-p<1`$ and $`a+p<n`$ give the first.
From $`z-p\ge2`$ and $`z+p>n`$ we get the second. Checking the three kinds of
edges at $`w`$, each has length at most $`m(b)`$. So for each such length both
$`b,c`$ have internal partners.

Take the first edge of $`K`$ from $`w`$ towards $`c+\epsilon`$. It separates
these two labels, at distance $`h`$. If it allows no exchange then
$`b\pm1`$ are together, on the side of $`w`$, and $`c\pm1`$ are together on the
other side. Now take the first edge from $`w`$ towards $`b-\epsilon`$. This is a
different edge, so $`c-\epsilon`$ is on the side of $`w`$. Thus it separates
$`b-\epsilon`$ from both $`c-\epsilon`$ and $`w`$. One of $`b\pm1`$ is opposite
a partner of $`c`$, giving an exchange.

**If $`a=1`$.** Since $`1\in U`$ the edge of length $`n`$ is $`\{0,n\}`$. Take
the first edge $`e_g`$ of $`K`$ from $`z+1`$ towards 2. These labels are at
distance $`h`$. First suppose $`g\ne n`$ and let $`Z`$ be the side of its cut in
$`K`$ missing 0 and $`N`$. It misses $`1,n`$ as well and contains exactly one of
$`2,z+1`$. Hence we can attach $`U`$ to either side of the cut, using the unit
edge $`\{1,2\}`$ or $`\{z,z+1\}`$. Also $`1+g`$ is internal and in $`K`$.

- If $`e_g`$ is a spoke, attach $`U`$ to the side without $`1+g`$ and slide
  $`e_g`$ to $`\{1,1+g\}`$. This decreases $`|S|`$.
- If $`e_g`$ is internal and $`1+g\notin Z`$, attach $`U`$ to $`Z`$ and slide
  $`e_g`$ to $`\{1,1+g\}`$. Now $`Z`$ replaces $`U`$.
- If $`1+g,2\in Z`$, attach $`U`$ by $`\{z,z+1\}`$, slide $`e_g`$ to
  $`\{1,1+g\}`$ and then $`\{1,z\}`$ to $`\{2,z+1\}`$. The part of $`U`$
  containing $`z`$ remains.
- If $`1+g,z+1\in Z`$ and $`e_g`$ is internal, then $`z`$ has an internal
  partner $`t`$ at distance $`g`$. Otherwise $`g\ge z`$ and $`z+g>n`$, but
  $`e_g`$ joins $`z+1`$ to an internal label other than 1. For $`t\notin Z`$
  attach $`U`$ by $`\{z,z+1\}`$ and slide $`e_g`$ to $`\{z,t\}`$. Now $`Z`$
  replaces $`U`$. For $`t\in Z`$ attach $`U`$ by $`\{1,2\}`$, slide $`e_g`$ to
  $`\{z,t\}`$ and $`\{1,z\}`$ to $`\{2,z+1\}`$. The part of $`U`$ containing 1
  remains.

Finally let $`g=n`$, so $`z=n-1`$. Length $`n-1`$ cannot use $`\{0,n-1\}`$ or
$`\{1,n\}`$, since 1 and $`n-1`$ are in $`U`$ but 0 and $`n`$ are not. So its
edge is $`\{2,N\}`$. Attach $`U`$ by $`\{n-1,n\}`$ and slide $`\{0,n\}`$ to
$`\{1,N\}`$, keeping $`|S|`$. The new side $`U`$ misses 1 and 2. After
reflection it misses $`n,n-1`$ and the edge of length $`n-1`$ is $`\{0,n-1\}`$.

**Number of slides.** Except for this last step, each round takes at most three
slides. It replaces $`U`$ by a proper subset or by a set $`Z`$ missing both 1
and $`n`$. The latter happens at most once, since then we stay in the case
$`a\ge2`$. The last step also occurs at most once, as afterwards $`U`$ misses
$`n-1`$ until it is replaced by a set $`Z`$. This proves the lemma.

### A switch of sides can be necessary

At $`N=9`$ take

```math
 p=(4,1,3,3,0,3,2,0,0).
```

Here $`S=\{5,6,7,8\}`$. Holding the sides fixed and allowing
only internal positions for the other lengths, we can just
toggle $`p_1`$ between 4 and 3. At the displayed tree the internal
trees of spokes $`5,6,7,8`$ respectively have label sets

```math
 \{4,5\},\quad\{1,3,6,7\},\quad\{2\},\quad\{8\}.
```

The toggle transfers 4 from the first set to the second.
Both partitions satisfy the residue condition, so no spoke
can move inside. Allow a switch of sides. The following successive
assignments reach $`S=\{8\}`$ from the displayed tree.

```math
 p_6=0,\quad p_3=1,\quad p_5=2,\quad p_2=4,\quad
 p_6=1,\quad p_7=1.
```

## Computational checks

### Checking the 32 trees

The [direct check](../../scripts/graceful-sliding/check_spoke_increase.py)
starts at the [displayed tree](#a-necessary-increase-at-26-vertices) and
tries every other position of every length, testing acyclicity from
scratch. Following all slides that preserve $`S`$ gives exactly the 32
trees described above and 68 undirected slides. No slide decreases the
count. The check also replays the nine slides from every tree, verifying
each intermediate count and the final leaf at 25.

```sh
uv run --no-project scripts/graceful-sliding/check_spoke_increase.py
```

### Checking the unit leaf lemma

The [lemma checker](../../scripts/graceful-sliding/check_spoke_leaf.cpp)
carries out the [construction](#a-unit-leaf-without-extra-spokes) and tests each
claim of the proof on the way. It passes for all trees through 13 vertices,
where the longest route takes 13 slides. It also passes for 2.2 million random
trees with $`12\le N\le62`$.

```sh
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_spoke_leaf.cpp \
    -o /tmp/spoke_leaf
/tmp/spoke_leaf all 12
/tmp/spoke_leaf random 1 12 20 1500000
/tmp/spoke_leaf random 2 20 40 500000
/tmp/spoke_leaf random 3 40 62 200000
```

### Testing forbidden edges

For the [degree reduction](#forbidding-edges-at-one-end) omit position
0 from the corresponding rows throughout the
[prefix recursion](staircases.md#computing-exact-fibre-components), including
the search for common completions. Every acyclic prefix still extends.
After contracting $`e_N`$, the labels $`[1,N]`$ represent all
$`m+1`$ components when length $`m`$ is next. Its positions on those
labels alone form $`m`$ paths, so some pair works. In the word cache
include the forbidden set restricted to the remaining lengths.
The compact calculation already distinguishes the sets of joins.

All subsets pass through **17 vertices**, including 32,768 choices
at that order. For initial segments the check goes through
**20 vertices**, with all 19 initial segments at that order.
On 10 vertices the two versions of the audit each check 88,000
words across 256 subsets and 12,793,717 completion vectors.

Build `/tmp/prefixes` as in the [prefix
computation](computation.md#computational-evidence).

```sh
/tmp/prefixes 10 18 --root-sets --audit
/tmp/prefixes 10 18 --root-sets --audit --compact
/tmp/prefixes 17 19 --root-sets --compact
/tmp/prefixes 20 20 --root-prefixes --compact
```

[ref]: references.md
