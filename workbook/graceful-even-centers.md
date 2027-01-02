# Even center degree and an odd second level

- [The result](#the-result)
- [Numbering the positions](#numbering-the-positions)
- [A test over two elements](#a-test-over-two-elements)
- [At most eight groups](#at-most-eight-groups)
- [Reducing the group sizes](#reducing-the-group-sizes)
- [The finite rank check](#the-finite-rank-check)
- [Verification](#verification)

## The result

Root a tree at its center and suppose all leaves are at depth three.
Call the children of a depth-one vertex a *group*. Let $`n`$ be the
number of groups and $`m`$ their total size, the number of grandchildren
of the root. A graceful labeling of a tree with $`M`$ edges uses the
vertex labels $`[0,M]`$ and the absolute differences $`[1,M]`$ on
edges, each once.

**Theorem.** Suppose $`m`$ is odd and $`n\ge5`$. There is a graceful
labeling with 0 at the root. The conclusion also holds for $`n=4`$
when just one group has even size.

For odd $`n`$ use the [two odd levels theorem][odd]. Here we prove
the even case. A [further argument](graceful-small-centers.md)
covers all remaining cases with three or four groups.
For instance the six groups can have sizes
$`2,4,6,3,1,1`$ with completely arbitrary positive leaf counts at
their members. One may add any direct leaves at the root afterwards.

The idea is to look at the linear span of the differences between
possible placements of the grandchildren. They have to pass just
one parity test to allow all the leaves to be placed. In a small part
of the tree the differences span a hyperplane over $`\mathbb F_2`$.
We can therefore toggle the parity for **any** nonconstant pattern
of even and odd leaf counts in that part.

## Numbering the positions

Write $`n=2k`$. Give the root 0 and its children the labels

```math
H_i=M-i\quad(0\le i\le k),\qquad
Y_i=i\quad(1\le i<k).
```

The remaining labels and lengths both form $`[k,M-k-1]`$. Choose
$`t=0`$ or 1. Number the labels alternately from the two ends,
starting low if $`t=0`$ and high otherwise. Use parent positions

```math
j(H_i)=2(i-1)-t,\qquad j(Y_i)=2i+t-1.
```

For $`t=0`$ these are $`-2,0,1,\ldots,n-2`$. For $`t=1`$ they are
$`-3,-1,1,2,\ldots,n-2`$. We will be free to use either.

Use [lists][slots] $`P,Q`$ of parents to assign the grandchildren.
Counting from zero, their child positions are

```math
z=2i-P_i\ \text{ at length }M-k-1-i,\qquad
z=2i+1+Q_i\ \text{ at length }k+i.
```

This follows directly by subtraction. Require $`|P|-|Q|=n-1`$.
Use positions $`[0,m)`$, with an optional switch replacing $`m-1`$
by $`m`$ when $`n=4`$. The new length interval begins at

```math
k+|Q|=k+(m-n+1)/2=(m+1)/2.
```

The first $`m`$ label positions become the parents in the [last
level theorem][last]. To check this, let $`a,b`$ be the first and
last unused labels, and $`l,h`$ the first and last unused lengths.
When the grandchildren start high, the first two parents are
$`M-k-1=a+h`$ and $`k=a-l+1`$. The other parents follow from the
same two ends in order. When they start low use the reflected rule.

In the switched case there is one fewer label taken at the starting
end and one more at the other. As in the [switch calculation][switch],
we then start at the other end. Thus the final index of grandchild
$`z`$ is $`z`$ ordinarily and $`z\oplus1`$ after a switch, where
$`\oplus`$ is bitwise exclusive or.

## A test over two elements

Let $`p`$ be the number of leaves modulo two. Color the final
indices $`z`$ by

```math
g_p(z)=\left\lfloor\frac{z+p}{2}\right\rfloor\bmod2.
```

The last level theorem says to sum this color over the grandchildren
with odd leaf counts. Even sum suffices. When all the leaf counts
are even we are done. When they are all odd, $`p=1`$ and the sum
vanishes since $`m`$ is odd.

Consider now a set of $`d`$ groups at the beginning of the placement,
with all later groups fixed. Within the first part let $`v_i`$ be
the sum of the colors in group $`i`$ modulo two. We will check
two properties.

1. Every nonsingleton group can receive both colors in at least
   one placement.
2. For a fixed placement vector $`v_0`$, the vectors $`v-v_0`$
   span a space of dimension $`d-1`$ over $`\mathbb F_2`$.

If a group has both parities of leaf count, put its members in
opposite colors and exchange one of each parity to toggle the sum.
Otherwise let $`u_i`$ equal 1 if the whole group has odd counts and
0 otherwise. The contribution of the first part is $`u\cdot v`$.
All differences have even coordinate sum, since the set of indices
is fixed. By the rank test they span the whole even-sum subspace,
whose orthogonal complement consists of the constant vectors. Hence
for nonconstant $`u`$ at least one **actual placement** changes the
sum. The argument requires no way to combine placements.

## At most eight groups

Let $`e,o`$ count the even and odd group sizes. Both numbers are odd.
Choose the first block by this table.

| Condition | Even groups | Odd groups |
|---|---:|---:|
| $`e=1,n=4`$ | 1 | 3 |
| $`e=1,n\ge6`$ | 1 | 5 |
| $`e\ge5,\ e\equiv1\pmod4`$ | 5 | 1 |
| $`e\equiv3\pmod4,\ o\ge3`$ | 3 | 3 |
| $`e\ge7,\ e\equiv3\pmod4,\ o=1`$ | 7 | 1 |

If both leaf parities occur anywhere we can choose the block so
that both occur in it. Include a group with both when possible.
Otherwise take groups of different leaf parities, one of even and
one of odd size. If all pairs across the two kinds agreed, all
leaf counts would have the same parity.

For the first block of $`d`$ groups use the positions above with
$`n`$ replaced by $`d`$. This leaves consecutive positions from
$`d-1`$ to $`n-2`$ for the remaining groups, for **either** value
of $`t`$. The first block has width $`d-1`$, and the number of
remaining even groups is divisible by four. Append one [block
Q][blocks] per four even groups and one block O per odd group,
in fixed order. These have width equal to their number of groups.
Adding the width already used to each later parent translates
its child indices by the number of children already placed, by
the two formulas for $`z`$. Thus the later indices and assignments
are unchanged by any choice in the first block. The four-group
case allowing a switch has no later groups.

## Reducing the group sizes

Use the 16 rows in [the table `ROWS`][code]. In a row the first
two strings give $`P,Q`$. The symbols `a,b,c` stand for $`-1,-2,-3`$.
The final bit says whether to switch. The third string gives
[pair cuts][cut] in order. The first character in a cut is the
group position, the last is the number of low rows and the middle
digits give the number of high rows. For example `5104` inserts
position 5 after 10 high rows and 4 low rows.

For each row verify the positions and cuts. Inserting two children
at a cut shifts the child positions of both suffixes by two. The
prefix multiset together with the two added positions is the old
prefix multiset shifted by two with 0 and 1 adjoined. Thus the full
interval or the switched interval stays of the same form. Apply the
cuts in reverse order.

A singleton retains size 1. Reduce every larger size to $`2,3,4`$
or 5 with the same residue modulo four. At every nonsingleton
require a cut. Adding **four** children at that cut shifts each
affected old slot by four. The four new slots comprise one of
each residue modulo four. Indeed each pair takes one of each
parity, and the second pair is displaced by two. The index change
$`z\mapsto z\oplus1`$ in the switched case preserves this property.
Thus $`v`$ and the presence of both colors in any group that already
had them persist. The size reduction preserves both checks.

## The finite rank check

For each line of the block table try the multisets of even sizes
from $`2,4`$ and of odd sizes from $`1,3,5`$. The number of choices
is respectively $`20,42,18,40,24`$.

For each choice index the groups in any one order. For each row of
matching type, assign the groups bijectively to its positions. Each
size must exceed or equal its multiplicity in the two strings, with
even difference. A position without a cut must receive size 1.
Supply the differences by pair cuts. For each $`p=0,1`$ compute the
color sums $`v`$ and record which groups have both colors.

For example, for sizes $`2,1,1,1,1,1`$ the row `b21234` with low
list `0` has child order $`2,0,-2,1,2,3,4`$. The size-two group
has positions 0 and 4, of the same color. The row `c12234` with
low list `a` gives $`-1,1,2,-3,2,3,4`$. This time the pair is in
positions 2 and 4 of opposite colors. The change of starting end
is important.

Subtract one of the vectors from the rest and use binary row
reduction. For both colors in every case the rank is $`d-1`$,
and every nonsingleton group occurs with both colors. The
[checker][code] uses just a subset of the possible assignments,
keeping one per size order and its single exchanges of equal
sizes. This proves the two properties, and hence the theorem.
$`\square`$

## Verification

```sh
uv run scripts/labeling-conjectures/check_even_centers.py
```

The script also constructs the full labelings on examples with
both parities in individual groups and with further blocks after
the first one. The proof uses positive leaf counts at every
grandchild and leaves open the analogous statement for even $`m`$.

[odd]: graceful-balanced-six.md
[slots]: graceful-slot-polynomials.md#the-two-sets-of-rows
[last]: graceful-slot-terminal.md
[switch]: graceful-balanced-six.md#a-change-of-starting-end
[blocks]: graceful-balanced-six.md#small-placements
[cut]: graceful-slot-residues.md#three-insertion-identities
[code]: ../scripts/labeling-conjectures/check_even_centers.py
