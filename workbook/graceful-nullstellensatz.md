# Choosing leaf labels by interpolation

- [The only obstruction](#the-only-obstruction)
- [The first moment](#the-first-moment)
- [Reflected pairs](#reflected-pairs)
- [Lists on both sides](#lists-on-both-sides)
- [The last leaf](#the-last-leaf)
- [Both sides of a gap](#both-sides-of-a-gap)
- [Filling an interval](#filling-an-interval)
- [Two increasing paths](#two-increasing-paths)
- [Signed counts can cancel](#signed-counts-can-cancel)
- [A longer interval of offsets](#a-longer-interval-of-offsets)
- [References and checks](#references-and-checks)

## The only obstruction

Suppose a tree has some of its vertices labeled and we have $`n`$ requests
for new leaves at known labels $`p_i`$. Parents may repeat. Each request
has a finite list $`A_i`$ of unused labels entirely to the right
($`s_i=1`$) or to the left ($`s_i=-1`$) of its parent. Delete choices
giving an edge length already used. On what remains the length is

```math
L_i(x)=s_i(x-p_i).
```

We want distinct representatives $`x_i\in A_i`$ giving distinct lengths.
Labels and lengths can be rational for this first result.

**List theorem.** Suppose each list still has at least $`n`$ labels.
The **only** obstruction is the conjunction of the following conditions.

1. There are odd numbers of requests of each sign.
2. All positive requests have one parent $`p`$ and all negative
   requests have one parent $`q`$.
3. All lists are the same set of $`n`$ labels closed under
   $`x\mapsto p+q-x`$.

In particular three distinct parents always suffice under the list
hypothesis. With just the two parents of condition 2, it suffices that
one list differ or that the common list fail the reflection test.
For example the two requests at 0 and 5 with both lists $`\{1,4\}`$
fail, while changing either list to $`\{1,3\}`$ works.

This sharpens the [one spare choice lemma][spare] at equal list sizes.
The usual coefficient test [1, Theorem 1.2(ii)] vanishes in the whole
odd-odd case. Looking one degree higher separates the cases where there
are more parents. We then use Hall's theorem. For now we may have more
available labels or lengths than requests. We give applications to
**exact** completion below.

## The first moment

We may restrict each list to size $`n`$. Write

```math
\Delta(X)=\prod_{i<j}(X_j-X_i),\qquad
F=\Delta(X)\Delta(L(X)),\qquad P=\Delta(X)\Delta(sX),
```

where $`(sX)_i=s_iX_i`$. Thus $`P`$ is the top part of $`F`$. Use the
grid functional from the coefficient formula [2, Theorem 3.3]

```math
\Lambda(G)=
\sum_{x\in\prod_i A_i}
\frac{G(x)}{\prod_i\prod_{a\in A_i\setminus\{x_i\}}(x_i-a)}.
```

Put $`d=(n-1,\ldots,n-1)`$. On monomials this functional is zero if
any exponent is below $`n-1`$, is 1 on $`X^d`$ and is $`\sum A_j`$
on $`X^{d+e_j}`$, where $`e_j`$ is a unit vector. For the last
evaluation reduce $`X_j^n`$ modulo $`\prod_{a\in A_j}(X_j-a)`$ first.

If $`b`$ signs are negative, complementary permutations of exponents
in the two determinants give, up to a common sign,

```math
\Lambda(F)=[X^d]P
=\pm b!(n-b)![z^b](1+z)^{\lceil n/2\rceil}
                    (1-z)^{\lfloor n/2\rfloor}.
```

This is nonzero unless $`n`$ is even and $`b`$ is odd. Henceforth
assume this exceptional parity. We claim that for each $`i`$ there
is a nonzero constant $`C_i`$ depending only on the signs such that

```math
\Lambda(X_iF)=C_i\sum_{j:s_j=-s_i}
   \left(\sum_{x\in A_j} x-\frac n2(p_i+p_j)\right).
```

### The coefficients with one exponent changed

For $`j\ne i`$ put

```math
C_{ij}=[X^{d-e_i+e_j}]P,\qquad
B_{ij}=[X^{d-e_i}]\Delta(X)\,\partial_j\big(\Delta(sX)\big).
```

Here $`\partial_j`$ differentiates in $`X_j`$. As in the
[spare choice proof][spare], the exponent permutations must be
complementary except for swapping the two complements at $`i,j`$.
The exponents there in the first determinant are $`h,h+1`$ for
$`0\le h\le n-2`$. In the second they are $`n-2-h,n-1-h`$.
Differentiation simply weights the contribution by $`n-1-h`$.

One exponent of each parity is used up in the second determinant.
For equal signs at $`i,j`$ the number of remaining negative signs is
odd. The contribution of the other positions vanishes for each $`h`$
by the same complementary permutation calculation. Thus both
coefficients are zero.

For opposite signs the other positions give a common nonzero factor,
since now $`b-1`$ is even. The product of the two permutation signs
is constant and the sign from the two distinguished positions
alternates with $`h`$. There are $`n-1`$ terms, an odd number, so
$`C_{ij}\ne0`$. It depends only on $`i`$ among these $`j`$, by
symmetry. Call it $`C_i`$. Pairing $`h`$ with $`n-2-h`$ gives

```math
B_{ij}=\frac n2 C_i\qquad(s_j=-s_i).
```

Define $`B_{ii}`$ by the same derivative formula. Translating all
arguments of a Vandermonde by the same amount leaves it unchanged.
Thus $`\sum_j s_j B_{ij}=0`$ and $`B_{ii}=\sum_{j:s_j=-s_i}B_{ij}`$.

### Extracting the parent labels

The part of $`F`$ one degree below $`P`$ is
$`-\Delta(X)\sum_j p_j\partial_j(\Delta(sX))`$. Thus

```math
\Lambda(X_i F)=
   \sum_{j\ne i} C_{ij}\sum_{x\in A_j}x-\sum_j p_j B_{ij}.
```

There is no contribution from $`X_iX^d`$ since $`[X^d]P=0`$.
This gives the claimed identity.

If no choice works, $`F`$ vanishes on the grid. Divide by $`C_i`$
and compare two indices of the same sign. Only $`p_i`$ can vary in
the right hand side, and the opposite group is nonempty. Therefore
each group has just one parent, even if the original lists were larger.

## Reflected pairs

Write $`R(x)=p+q-x`$. Within each group we only need distinct labels.
Across groups, a pair of choices conflicts precisely when the labels
are equal or are reflections of one another. Call $`\{x,R(x)\}`$
an orbit, allowing a singleton. In condition 3 the common set has even
size and hence no fixed point. Each pair must go entirely to one group,
which is impossible with odd counts.

To prove necessity take all lists of size $`n`$ and use induction.
If one group is a singleton, try any $`x`$ in its list. Delete its
orbit from all the opposite lists. Each now has size at least $`n-2`$.
Hall's condition for these $`n-1`$ lists can fail only if they are
identical and of size $`n-2`$. Failure for every $`x`$ therefore puts
every such orbit in every opposite list. Their size forces condition 3.

Now both groups have at least three requests. If two lists in one
group can take different members of a reflected pair, give them
those labels. Delete the pair from all the remaining lists. If no
solution exists, induction forces the reduced lists to be identical,
closed under reflection and of size $`n-2`$. Before deletion all
surviving lists were therefore the same closed set of size $`n`$.
Repeat the argument starting with two lists of the **other** group,
which can certainly take a pair. At least one of that group survives,
so the original two lists must also equal this set.

If no such pair exists, use Hall's theorem on the sets of orbits.
Any two lists of the same sign together meet at least $`n`$ orbits.
Indeed each orbit accounts for at most two occurrences across the two
lists. Any subcollection without two lists of the same sign has at
most two lists, each meeting at least $`n/2`$ orbits. Thus distinct
orbits can be chosen throughout, giving a solution.

Finally if an original list was larger, two different truncations of
it cannot both equal the same other list. This completes the proof.
$`\square`$

## Lists on both sides

Now let a request choose labels on **either** side of its parent.
The length is $`|x-p_i|`$. Retain only labels and lengths available
for use, as before.

**Two-sided list theorem.** For $`n\ge3`$ requests, each with at least
$`2n-2`$ choices, distinct labels and distinct lengths can be chosen
unless all requests offer the very same $`n-1`$ lengths. In that case
it is clearly impossible.

Each length gives at most two labels. Thus at this list size the only
possible failure of Hall's condition on lengths is the stated exception.
The theorem says that satisfying this condition on **lengths alone**
suffices even with the extra requirement of distinct labels.

The bound is sharp. Use parents 0 and 2 for $`n-1`$ requests and one
request respectively, translating all labels if desired. Give every
request the $`2n-3`$ choices

```math
\pm1,\pm3,\ldots,\pm(2n-5),\quad -(2n-3).
```

The first group needs all odd lengths through $`2n-3`$. The request
at 2 can also use $`2n-1`$, so Hall's condition holds. But both
the length $`2n-3`$ at 0 and the length $`2n-1`$ at 2 require the
same label. The restriction $`n\ge3`$ matters too. Two parents 0 and
5 with lists $`\{1,4\}`$ offer two lengths each and still fail.

### Reducing the last column

We prove the polynomial version at the boundary of [1, Theorem 1.3].
Take $`n\ge3`$ monic polynomials $`P_i`$ of the same degree $`d\ge2`$
over a field of characteristic zero. Each list $`A_i`$ has at least
$`m=d(n-1)`$ elements. We seek distinct $`x_i\in A_i`$ with distinct
$`P_i(x_i)`$. The only obstruction is that all image sets $`P_i(A_i)`$
are the same set of $`n-1`$ values. The two-sided theorem uses
$`P_i(x)=(x-p_i)^2`$.

First truncate all lists to size $`m`$. Write
$`Q_i(t)=\prod_{x\in A_i}(t-x)`$. If the choice is impossible, the
following product vanishes on the grid of labels.

```math
\Delta(X)\det[1,P_i(X_i),\ldots,P_i(X_i)^{n-1}]_{i=1}^n.
```

In the last column replace $`P_i(X_i)^{n-1}`$ by
$`R_i(X_i)=P_i(X_i)^{n-1}-Q_i(X_i)`$. This keeps the values on the
grid and lowers the degree to at most $`m-1`$. We will successively
subtract common multiples of earlier columns until this column is zero.
It follows that $`Q_i(t)=Q(P_i(t))`$ for a common monic polynomial
$`Q`$ of degree $`n-1`$. Thus the image sets are contained in its roots.
Each has at least $`m/d=n-1`$ elements, proving the claim. If an
original list was larger, varying its truncation while fixing another
list would still force its entire image into those same $`n-1`$ values.
This exceeds the capacity of their fibers.

Take the highest remaining degree $`e\le m-1`$ of the last column
and let $`c_i`$ be its coefficients in the respective rows. At the
corresponding total degree the product is

```math
\Delta(X)\det[1,X_i^d,\ldots,X_i^{m-d},c_i X_i^e]_{i=1}^n.
```

Every coefficient here with all exponents below $`m`$ must be zero by
the Combinatorial Nullstellensatz. We show that this forces $`e`$ to
be a multiple of $`d`$ and all $`c_i`$ equal. Subtracting the common
multiple of the column $`P_i(X_i)^{e/d}`$ then lets us continue down
to degree zero.

### Opposite orders of the exponents

Sort the powers $`0,d,\ldots,m-d,e`$ as $`b_0\le\cdots\le b_{n-1}`$,
remembering which entry came from the last column. Up to sign, the
terms of the product use these powers in some order and add to them a
permutation of $`0,\ldots,n-1`$. Look at the monomials with exponent
multiset

```math
E_j=b_j+n-1-j,\qquad 0\le j<n.
```

Every exponent is at most $`m-1`$, since $`b_j\le dj`$ for $`j<n-1`$
and $`b_{n-1}\le m-1`$. Only opposite orders can produce these
monomials. Indeed they minimize the sum of squares of the exponents,
by strict rearrangement apart from ties. Permuting the rows of both
determinants together preserves the product of signs.

**Distinct powers.** Suppose $`d`$ does not divide $`e`$. The special
power $`e`$ and any powers at distance 1 from it give a group of one,
two or three equal exponents, with no other ties. All terms have the
same sign apart from the factor $`c_i`$ in the special row. The
coefficient is therefore a nonzero constant times the sum of $`c_i`$
over the rows of that group. We can use any group of this size. If it
is smaller than $`n`$, vanishing of every such sum forces every
$`c_i=0`$.

The only remaining case is $`n=3,d=2,e=1`$. Take exponents $`1,2,3`$
instead. In row order the possible powers from the second determinant
are $`(1,0,2)`$ and $`(0,2,1)`$, with the same product of signs.
This gives a multiple of $`c_1+c_3`$, and again all pair sums vanish.
Thus the powers cannot be distinct.

**Repeated power.** Now $`e`$ occurs twice. The two copies are paired
with consecutive powers of the first determinant and give two
different exponents, say $`H`$ and $`H-1`$. Interchanging the two
columns of equal power reverses the sign and moves the special factor
from one of these groups of rows to the other. Within each group,
all assignments of rows have equal weight. The coefficient is thus
a nonzero constant times the difference between the averages of
the $`c_i`$ in the two groups. Exchange any two rows in opposite
groups and compare the two vanishing differences. The two coefficients
$`c_i`$ at those rows must be equal. We can use any two rows, as
required. This finishes the column reduction. $`\square`$

## The last leaf

Suppose $`n`$ labels $`U`$ and $`n`$ positive lengths $`D`$ remain
after labeling the core. We require all children on the same side
of their respective parents, with sign $`s`$. Then

```math
\sum_i p_i=\sum_{x\in U} x -s\sum_{d\in D}d
```

is necessary. Under one extra hypothesis it is sufficient. For
$`n-1`$ requests, each must have at least $`n-1`$ labels $`x\in U`$
with $`s(x-p_i)\in D`$. The last request can have any list size
when we take **all** its admissible labels.

Indeed use the list theorem for the first $`n-1`$ requests. There
are no opposite signs. The one unused label $`x`$ and length $`d`$
satisfy $`x-sd=p_n`$ by subtraction. This also works for $`n=1`$.

For example, open $`n`$ places in a [gap][gap] with crossing lengths
exactly $`[k,m]`$ in a graceful order on $`[0,m]`$. The missing
lengths are $`[k,k+n-1]`$. Suppose the gap is before label $`g`$ and
all parents are on the left. For a new label $`g+i`$ the length at
parent $`p`$ is $`k+i+(g-k-p)`$. Thus the offsets $`g-k-p`$ must
sum to zero. If all but one are in $`\{-1,0,1\}`$, this suffices.
The [two-step bound](#filling-an-interval) allows many more exceptions.

## Both sides of a gap

For a right parent, using the old label $`p\ge g`$, the normalized
length is $`n-1-i+d`$ with $`d=p-(g+k-1)`$. A left parent as above
gives $`i+d`$ with $`d=g-k-p`$.

Suppose all offsets lie in $`\{-1,0,1\}`$ and **each side** has at
least one request of offset zero. There is an exact completion if and
only if the number of nonzero offsets has the same parity as
$`n-1`$ times the number of right requests. Necessity follows by
summing the length numbers modulo two.

[The proof][six] uses pairs of symmetric places. It also gives a
[classification with only one side at offset zero][single], handles
[one zero or none][few] and decides when a [second gap][second] can
be kept between two of the new leaves.

## Filling an interval

Consider the same gap with all parents on the left. We want to permute
$`n`$ places so that the multiset of **displacements**
$`\pi(i)-i`$ is the prescribed multiset of offsets. We can number
the places from 1. Each assignment then gives the length
$`k-1+\pi(i)`$ to the leaf with label $`g-1+i`$. See [3, §4.1] for
the general displacement problem.

**Two-step bound.** Given $`n`$ integers $`u_i\ge-2`$, they are the
displacements of a permutation of $`[1,n]`$ if and only if

1. $`\sum_i u_i=0`$, and
2. some subset of the multiset of steps $`u_i+2`$ sums to one of
   $`n-1,n,n+1`$.

By taking the inverse permutation we can instead assume $`u_i\le2`$
and negate all the offsets in the test. The subset sums only run
up to $`2n`$, so the elementary table for attainable sums takes
$`O(n^2)`$ time.

### Attaching several stars

In particular this decides the [placement with the centers at the
far end of a gap][far] at **threshold 3**, for any number of centers.
There the core parent is at relative label 0. There are $`n`$ children
of the centers in $`[3,n+2]`$. The $`q`$ centers take
$`[n+3,n+q+2]`$. Write $`M=n+5`$. A center $`p`$ needs its offset
$`p-M`$ once per child, since a child $`x`$ of that parent gives length
$`M-y`$ exactly when $`x-y=p-M`$. Use the permutation with input $`y`$
and output $`x`$. The smallest offset is $`-2`$.

For example, use $`q=5`$, with three children each at offsets
$`-2,2`$, and $`c`$ children at offset 0. For $`c=0`$ the positive
steps are $`4,4,4`$ and no subset sums to $`5,6,7`$. For $`c=1`$
one can reach 6 with $`4+2`$. All larger $`c`$ then work by adding
fixed points to the permutation. These statements concern the indicated
positions, with no restriction on other possible ways to label a tree.

If **every** center has a child, the weighted sum zero suffices. The
positive steps include every integer from 1 through $`q-1`$. Hence one
can reach every sum through $`2n`$. Indeed take steps in sorted order.
No step exceeds one plus the sum of all earlier steps, so adding it
keeps the set of sums an interval.

### Distinct counts at the tip

Take the [two stars and a path][tip] with path length $`h\ge3`$ and
join $`q\ge4`$ more star centers to the tip. Here is a family that works
at **both** possible thresholds. Choose positive child counts
$`c_2,\ldots,c_{q-1}`$ and set

```math
c_0=c_2+\sum_{j=3}^{q-1}(j-1)c_j,\qquad
c_1=\sum_{j=3}^{q-1}(j-2)c_j-2c_2,
```

requiring $`c_1>0`$. For threshold 2 assign $`c_j`$ to offset $`j-1`$.
These offsets have weighted sum zero, which suffices by the
[threshold 2 construction][far]. For threshold 3 use offsets $`j-2`$
and exchange the counts $`c_0,c_2`$. The weighted sum is again zero
and the preceding argument applies.

For example, $`c_2=1`$ and $`c_j=j+1`$ for $`j\ge3`$ give **all distinct**
counts. For $`q=4`$ these are $`9,2,1,4`$. For $`q\ge5`$ we have
$`c_0>c_1>q`$. We can also scale all counts by the same positive integer.

## Two increasing paths

Draw an arrow from each $`i\in[1,n]`$ to $`\pi(i)+2`$. The step
length is $`u+2`$ if the displacement is $`u`$. Omitting loops, the
arrows form two disjoint increasing paths from 1 and 2 to $`n+1`$ and
$`n+2`$, in either pairing. We allow a path of length zero if its
ends coincide. Conversely two such disjoint paths using all positive
steps give a permutation by putting loops at the unused internal
positions, then subtracting 2 from every target.

The two path lengths measured by total rise must be $`n,n`$ or
$`n-1,n+1`$. Thus the conditions are necessary. Conversely a split
as in the test gives two increasing paths, possibly meeting, by using
the longer rise from 1 when the rises differ. We prove by induction
on $`n`$ that a disjoint realization exists. The case $`n=1`$ is
immediate.

### With a unit step

If the paths are disjoint we are done. If they meet, exchange the
parts after a common vertex, if necessary, to get a split into two
equal rises. The largest step $`D`$ is at least 3, since the average
including zeros is 2 and there is a unit step.

Combine one step 1 and one step $`D`$ into $`D-1`$. There are now
$`n-1`$ steps of sum $`2(n-1)`$. If the two steps were on different
paths, reduce each rise by one. If they were on the same path, reduce
its rise by two. These are valid splits for $`n-1`$.

By induction take disjoint paths on $`[1,n+1]`$ for the shorter
instance. Some vertex $`y`$ of the other path lies strictly inside a
step $`D-1`$. Indeed the starts are 1 and 2 and the ends $`n,n+1`$.
If no such vertex existed the step would lie strictly inside a step
of the other path, requiring a rise at least $`D+1`$.

Insert a new place just after $`y`$, shifting every larger label up
one. Use this place as the next vertex after $`y`$ on its own path,
including when $`y`$ was its last vertex. This adds a unit step and
restores the selected $`D-1`$ to $`D`$. All other rises stay unchanged.

### Without a unit step

Choose paths minimizing the number of common vertices. If this is
positive, minimize the first common vertex $`h`$ subject to that.
It is internal to both paths since steps of length 1 are absent.

The incoming steps have distinct sizes $`a<b`$ or there would be
an earlier meeting. Write $`c\le d`$ for the outgoing steps. By
exchanging tails we can match either incoming step to $`c`$.

- If $`c<b`$, put $`b,c`$ together, then swap their order. The
  intervening vertex moves to $`h-b+c<h`$. This either removes a
  meeting or moves the first one earlier.
- If $`c\ge b`$, put $`a,c`$ together and swap them. The intervening
  vertex moves to $`h+c-a`$, strictly between $`h`$ and $`h+d`$.
  The other path has no vertex there, removing a meeting.

Both contradict the choice. This proves the bound. $`\square`$

### A limit of the split criterion

For displacements at least $`-3`$ one can form three paths by adding
3 instead. Splitting the steps no longer suffices. For

```math
-3,-2,-2,-2,3,3,3
```

the positive steps are three copies each of 1 and 6, giving three
equal rises 7. But outputs 6 and 7 require $`+3`$ at inputs 3 and 4.
Inputs 1 and 2 also need positive displacements, with only one left.

### Three paths with longer steps

There is a partial converse for three paths. Take $`n\ge3`$ steps,
each zero or at least 3, of sum $`3n`$. Suppose the positive steps
split into paths from $`1,2,3`$ to $`n+1,n+2,n+3`$ in some pairing.
If no disjoint realization exists, **two distinct positive sizes**
$`x<y`$ must each occur at least twice, with $`y\ne2x`$. In particular
the split suffices when at most one positive size repeats.

To prove this, minimize the number of surplus visits, counting $`r-1`$
at a vertex on $`r\ge1`$ paths. Subject to this minimize the first
meeting $`h`$. It is internal to the paths that meet, since steps are
at least 3. Their incoming steps are distinct. The smallest outgoing
step is at least the largest incoming one, by the same swap to an
earlier meeting as before. Each swap removes one surplus visit and
adds at most one. A triple meeting is impossible, since swapping the
smallest incoming and smallest outgoing steps moves the intervening
vertex strictly inside both other outgoing steps.

Write $`x<y`$ for the two incoming sizes and $`y\le z\le w`$ for the
outgoing sizes. Choose $`a\in\{x,y\}`$ with $`a<z`$. Swap $`a,z`$,
moving the meeting to $`p=h+z-a`$. This lies strictly inside the
untouched step $`w`$, so the third path must visit $`p`$ to preserve
the minimum. Denote its incoming and outgoing sizes there by $`c,d`$.
These both exist since $`3<h<p\le n+3-a\le n`$.

We have $`d\ge a`$, since swapping $`z,d`$ would otherwise move the
meeting to $`h-a+d<h`$. Now swap $`c,a`$ at $`p`$ instead. This moves
the meeting to $`h+z-c`$.

- If $`c>z`$ this is earlier than $`h`$. Equality $`c=z`$ was already
  impossible, since the predecessor $`p-c=h-a`$ would have been an
  earlier meeting in the original paths.
- If $`a<c<z`$ this is strictly between $`h`$ and $`p`$, inside the
  steps $`w,z`$ on the other paths.
- If $`c<a`$ this is strictly between $`p`$ and $`h+z`$, inside the
  steps $`w,d`$ on the other paths since $`d\ge a`$.

Thus $`c=a`$. If $`z>y`$, taking $`a=y`$ and $`a=x`$ forces two
visits on the third path at distance $`y-x`$, but the outgoing step
at the earlier visit is at least $`y`$. So $`z=y`$. This repeats $`y`$,
and taking $`a=x`$ repeats $`x`$ on the third path. Its predecessor
at $`p`$ is $`h+y-2x`$, which cannot be $`h`$. $`\square`$

## Signed counts can cancel

Here is how the two-path criterion relates to the coefficient method.
Let $`z_j`$ mark a positive step $`j`$, and let $`H_s`$ be the sum
of the monomials for all ordered compositions of $`s`$ into positive
steps, with $`H_0=1`$. Record the positive steps in a monomial $`Z`$.

For a given zero-sum input, the criterion asks for a positive
coefficient

```math
[Z](H_n^2+H_{n-1}H_{n+1}).
```

The signed version uses a minus. Exchanging tails at the first common
vertex cancels all intersecting pairs. Thus a nonzero signed coefficient
suffices, but can miss solutions. For example take the six steps
$`0,1,1,2,3,5`$. The two coefficients before subtraction are each
24. A permutation with the required displacements is
$`1,3,6,2,4,5`$. The disjointness proof shows why the unsigned test
is exact even when the signed coefficient vanishes.

None of these tests forces a suitable order of the core in the
[leaf reduction][reduce]. They give criteria after the old vertices
have been placed.

## A longer interval of offsets

Here is another way to get exact completion. It applies even when
**many** requests lose two or more of the available places.

**Interval theorem.** Let $`a\ge1`$. A multiset of integers that
contains every integer of $`[-a,a]`$ and lies in $`[-a,a+2]`$ is the
displacement multiset of a permutation if and only if it sums to zero.
The values $`a+1,a+2`$ are optional. By inversion the two extra values
can instead be on the negative side.

The centered case with all values in $`[-a,a]`$ is [4, centered
completion]. We use its idea of prescribing signs before inserting
repeated values. We allow the first $`i+1`$ positive signs to take
**one more** position to appear. The key change is to include the zero
displacement in the second group of signs and to complement a matrix
with one more row. We give the argument since these changes matter for
the two extra offsets.

For the stars in a gap of threshold $`k\ge2`$, suppose there are
$`2k-1,2k`$ or $`2k+1`$ centers with positive child counts, and no
others. Their offsets start at $`1-k`$ and run through consecutive
integers. With $`a=k-1`$ the only condition for this placement is the
weighted sum zero. For example at threshold 4 take counts
$`6,1,1,1,1,1,1,0,3`$ in offset order $`-3,\ldots,5`$. The theorem
still applies with the zero count at offset 4. There is no pairing of
equal counts at opposite offsets.

### Two parities for pairing ranks

In this proof ranks start at 0. For a strictly increasing integer list
$`T`$ of length $`n`$ and a list $`U`$ of $`n`$ integers let $`P(T,U)`$
count pairs of permutations of the ranks satisfying

```math
T_i=A_i+U_{B_i}.
```

We need two facts from the method of [4]. Here are proofs, the second
using a matrix over a ring in which the variables square to zero.

**Sorted shifts.** Let $`L`$ be the sorted list of $`T_i-2i`$ and set
$`U_j=j+L_j`$. Then $`P(T,U)`$ is odd.

For a shift list $`R`$ let $`E(R)=\sum R_i^2`$. Sum the counts for
$`U_j=j+R_j`$ over the distinct rearrangements $`R`$ of a fixed
multiset. This counts precisely the pairs for which the multiset of
$`T_i-A_i-B_i`$ is the one fixed. Indeed the shifts are uniquely
determined. Swapping the two permutations cancels all but diagonal
pairs modulo 2. For a diagonal pair with permutation $`Q`$,

```math
\sum_i(T_i-2Q_i)^2-E(L)
=4\sum_i T_i(i-Q_i)\ge 2\sum_i(i-Q_i)^2.
```

The inequality is rearrangement applied to the nondecreasing list
$`T_i-i`$. Thus the sum for the multiset $`L`$ is odd and sums at
smaller energy are even.

Take any individual shift list of minimum energy among those with odd
count. Every such list is nondecreasing. Indeed for an adjacent descent
$`p>q`$, the two columns coincide when $`p=q+1`$, forcing an even
count. Otherwise swap the columns. This changes the two shifts to
$`q+1,p-1`$, lowering the energy. Thus among rearrangements of a
minimizer only the sorted one can have odd count, so the sum for that
multiset is odd. Since its energy is at most $`E(L)`$, the diagonal
calculation forces exactly $`L`$, as claimed.

**Reflected complement.** Suppose $`T_i\ge0`$ and $`U`$ consists of
$`n`$ distinct members of $`[-n,n-1]`$. Write $`V`$ for the complement
in that interval of $`\{-1-u:u\in U\}`$. Then
$`P(T,U)\equiv P(T,V)\pmod 2`$.

Use commuting variables $`z_t`$ for $`0\le t\le2n-2`$ over
$`\mathbb F_2`$, with $`z_t^2=0`$. Put $`z_{-1}=1`$ and
$`z_t=0`$ for $`t<-1`$. Use the matrix

```math
M_{ij}=z_{i+j},\qquad 0\le i<n,\quad -n\le j<n.
```

The coefficient of $`\prod_i z_{T_i}`$ in the minor with columns
$`U`$ gives the first parity. A term using the constant 1 cannot
contribute, and the target indices are distinct. A target above
$`2n-2`$ makes both counts zero.

Let $`J`$ exchange columns $`j`$ and $`-1-j`$. Then $`MJM^t=0`$.
Indeed in the product of two rows $`i,h`$ the nonzero terms
$`z_{i+j}z_{h-1-j}`$ come in reversed pairs or are squares of
variables. The two indices cannot both be $`-1`$. Both orders are in
range since a nonzero term requires $`-1-i\le j\le h`$.

Order the negative columns $`-1,\ldots,-n`$ and the others
$`0,\ldots,n-1`$. The first block is unit lower triangular. Multiply
on the left by its inverse to obtain $`[I\ \ H]`$ with all maximal
minors unchanged. The product identity says $`H=H^t`$. Expanding
a maximal minor on the identity columns leaves a minor of $`H`$.
Taking the reflected complement exchanges its row and column sets,
proving equality.

### Prescribing positive positions

Let $`S=\{s_0<\cdots<s_{a-1}\}\subseteq[0,2a]`$ satisfy
$`s_i\le2i+1`$. There is a permutation $`f`$ of $`[0,2a]`$ with
displacements $`[-a,a]`$ occurring once each and positive precisely
at $`S`$.

List the complement in decreasing order as $`t_0,\ldots,t_a`$.
Use the increasing target lists $`X_i=s_i`$ and $`Y_i=2a-t_i`$.
If $`L`$ is the sorted list of $`X_i-2i`$, the sorted list of
$`Y_i-2i`$ is

```math
(L_0-1,\ldots,L_{a-1}-1,0).
```

To see this, walk up one at positions of $`S`$ and down one elsewhere,
starting at height 0 and ending at $`-1`$. At $`s_i`$ the lower end
of the up step has height $`2i-s_i`$. At $`t_i`$ the lower end of the
down step has height $`t_i-2a+2i-1`$. Each up step pairs with a down
step having the same lower height, with one extra down step to height
$`-1`$. Finally $`L_i\le1`$, so the displayed shifts are in order.

Set $`U_j=j+L_j`$. These labels are distinct in $`[-a,a]`$ since
$`s_i\ge i`$ and $`L_j\le1`$. The sorted shifts for $`Y`$ give the
columns $`(U-1)\cup\{a\}`$. Their reflected complement in
$`[-a-1,a]`$ is

```math
V=[-a,a]\setminus\{-u:u\in U\}.
```

The two parity results give $`X_i=A_i+U_{B_i}`$ and
$`Y_i=C_i+V_{D_i}`$ with permutations on the respective ranks. Put

```math
f(s_i)=a+U_{B_i},\qquad f(t_i)=a-V_{D_i}.
```

These are complementary sets of images. The displacements are
$`a-A_i`$ and $`C_i-a`$, as required.

### Choosing the positions by rotation

Remove one copy of every displacement in $`[-a,a]`$, leaving $`m`$
entries. Add $`a`$ to each remaining entry to get nonnegative
heights of sum $`ma`$ bounded by $`W=2a+2`$. For $`m>0`$ use the
finite abelian group theorem [5] in the cyclic group of order $`m`$.
It orders the heights $`g_i`$ so that $`i+g_i`$ runs through all
residues modulo $`m`$. Repeat periodically on all of $`\mathbb Z`$.
Then $`i\mapsto i+g_i`$ is a bijection of the integers, by periodicity
and the distinct residues.

At time $`i`$ record the arrivals at times at least $`i`$ from
earlier starting times, subtracting $`i`$ from each. This gives a
periodic sequence of sets $`S_i\subseteq[0,W-1]`$ with

```math
S_i\sqcup\{g_i\}=\{0\}\sqcup(1+S_{i+1}).
```

They have constant size, necessarily $`a`$ by summing the entries of
this identity over one period. For $`0\le r\le W`$ put

```math
D_i(r)=2|\{s\in S_i:s<r\}|-r.
```

We have $`D_i(0)=0`$ and $`D_i(W)=-2`$. The update gives

```math
D_{i+1}(r-1)=D_i(r)+1-2\,\mathbf{1}_{r\le g_i}
\qquad(1\le r\le W).
```

If the earliest minimum of $`D_i`$ occurs at $`r<W`$, it has
$`r\ge1`$. In the next state the earliest minimum on $`[0,W-1]`$
occurs no later than $`r-1`$ because the correction is nondecreasing
in $`r`$. Thus the earliest minimum on $`[0,W]`$ either moves left
or moves to $`W`$. It cannot keep moving left. Rotate to a state
$`S=S_0`$ where it occurs at $`W`$. All earlier heights are at least
$`-1`$, so at the $`i`$th member $`s_i`$ we have $`2i-s_i\ge-1`$.
For $`m=0`$ simply use $`S=[0,a-1]`$.

### Combining the two parts

Use the permutation $`f`$ with positive positions $`S`$. Define
$`G`$ on $`[0,2a]`$ by $`G(a+x-f(x))=x`$. The inputs are distinct
since the displacements of $`f`$ are distinct. The displacements of
$`G`$ are $`f(x)-a`$, again exactly $`[-a,a]`$, and its first $`a`$
outputs form $`S`$.

Keep these first $`a`$ pairs and shift every later pair of $`G`$ up
by $`m`$ in both coordinates. In between, map $`a+i`$ to $`i+g_i`$
for $`0\le i<m`$. The inputs are consecutive. The outputs work since

```math
S\sqcup\{i+g_i:0\le i<m\}=[0,m)\sqcup(m+S).
```

Indeed translate the set update by $`i`$ and sum as multisets over
one period. The shifted later pairs fill the rest. The added
displacements are precisely the removed part's complement, proving
the interval theorem. $`\square`$

## References and checks

[The script][check] checks the first-moment identity by interpolation
on small grids. It expands the polynomial coefficient maps and checks
their kernels through degree four and five requests. It compares the
mixed gap criteria with direct assignments through eleven places and the
split test with permutation displacements through eight places. It
checks both parity counts at every permitted set of positive positions
through $`a=5`$ and tests rotation and insertion at these sizes
through $`m=4`$.

```sh
uv run scripts/labeling-conjectures/check_leaf_coefficients.py
```

1. Zhi-Wei Sun, “On Snevily’s conjecture and restricted sumsets,”
   *Journal of Combinatorial Theory, Series A* **103** (2003),
   288–301. [Theorems 1.2 and 1.3][sun]
2. Uwe Schauz, “Quantitative Combinatorial Nullstellensatz,”
   arXiv:1212.5694 (2012). [Preprint][schauz]
3. Gustav Nordh, “Perfect Skolem sets,” *Discrete Mathematics*
   **308** (2008), 1653–1664. [Displacement patterns][nordh]
4. AFTD, “Three split ballots for gap-free tournament scores with
   centered extremes,” OP-3476 (January 2, 2027).
   [Centered completion and the two parity identities][aftd]
5. Marshall Hall, Jr., “A combinatorial problem on abelian groups,”
   *Proceedings of the American Mathematical Society* **3** (1952),
   584–587. [Article][hall]

[spare]: graceful-leaf-extensions.md#one-spare-choice
[gap]: graceful-gaps.md#which-gaps-work
[six]: graceful-six-parents.md#both-sides-of-a-gap
[single]: graceful-six-parents.md#when-only-one-side-has-offset-zero
[few]: graceful-six-parents.md#one-zero-or-none
[second]: graceful-six-parents.md#an-exact-test-for-the-second-gap
[far]: graceful-gaps.md#stars-on-the-far-side-of-the-gap
[tip]: graceful-gaps.md#two-stars-and-a-path
[reduce]: graceful-gaps.md#a-reduction-to-leaves
[check]: ../scripts/labeling-conjectures/check_leaf_coefficients.py
[sun]: https://arxiv.org/pdf/math/0610893#page=3
[schauz]: https://arxiv.org/abs/1212.5694
[nordh]: https://gustavnordh.com/perfskolfinal.pdf#page=9
[aftd]: https://rainwangphy.github.io/aftd-platform/blog/2027-01-02-op-3476-3/
[hall]: https://doi.org/10.2307/2032592
