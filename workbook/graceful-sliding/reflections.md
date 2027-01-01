# Reflecting edges

- [Overview](#overview)
- [Reflecting individual edges](#reflecting-individual-edges)
- [Reaching an extreme leaf by paired
  reflections](#reaching-an-extreme-leaf-by-paired-reflections)
- [The determinant of a reflection
  family](#the-determinant-of-a-reflection-family)
- [Terminal classes larger than a cube](#terminal-classes-larger-than-a-cube)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

A [trace identity](#reflecting-individual-edges) gives an inward walk of at
most $`\binom N2`$ slides to a tree with exactly $`\lfloor N/2\rfloor`$ edge
midpoints strictly above $`N/2`$. Under individual edge reflections, each
[terminal class](#a-binomial-distribution) has a binomial distribution of the
number of such midpoints. We [exclude](#excluding-two-bottom-trees) a class of
twice the minimum size by analyzing four reflected paths in the tree. The
[next factor of three](#terminal-classes-larger-than-a-cube) occurs at $N=56$,
and the ratio to the minimum can grow exponentially in $N$. A [coefficient
test](#parity-with-some-choices-fixed) gives divisibility by powers of two
even when some reflections are forbidden. The strongest parity conclusion
there first fails at 17 vertices with two choices fixed.

Allow a move that reflects two edges together. We can now [reach an extreme
leaf](#reaching-an-extreme-leaf-by-paired-reflections) without decreasing any
depth and with the second-longest edge fixed. The proof uses two spanning
trees on reflected sets of labels, a separation lemma for Laman graphs and the
linear map from the trace identity. A [paired reflection of lengths
10 and 43](counterexample.md#other-obstructions) crosses between
components of the ordinary slide graph. We prove a [harmonic
identity](#a-harmonic-polynomial) for the determinant when no member of a
reflection family admits an inward slide. It gives a description by two copies
of a graph meeting at fixed vertices. This lets us [make any prescribed label
a leaf](#prescribing-a-leaf), except possibly the middle label, with the same
three types of moves.

**Builds on** the [signs of
trees](polynomials.md#signed-counts-in-adjacent-boxes).

## Reflecting individual edges

Call an edge *left*, *central* or *right* according as its midpoint
is below, equal to or above $`N/2`$. Reflecting the edge of length
$`d`$ replaces its position $`p`$ by $`q=N-d-p`$. A reflection
counts as a slide only when the position changes and we still
have a tree. The *depth* of the edge is $`\min(p,q)`$, so that
moving strictly between $`p`$ and $`q`$ increases depth.

**Balancing lemma.** *From any tree we can reach one with
exactly $`k=\lfloor N/2\rfloor`$ right edges in at most
$`\binom N2`$ slides. It suffices to increase the depth of
one edge or reflect a left edge to the right at each step,
stopping when neither move is available.*

There is an exact count behind the stopping rule. For a
tree $`T`$, put $`\sigma_d(t)=0`$ if replacing $`e_d`$ by the
edge at $`t`$ fails to give a tree. Otherwise take the ratio
of the new [sign](polynomials.md#signed-counts-in-adjacent-boxes) to the
old one. Thus $`\sigma_d(p_d)=1`$. Write $`L,R`$ for the sets
of left and right lengths. Then

```math
 |R|-k=\sum_{d\in L}\sigma_d(q_d)
     +\sum_{d\in L}\sum_{p_d<t<q_d}\sigma_d(t)
     -\sum_{d\in R}\sum_{q_d<t<p_d}\sigma_d(t).
```

Indeed contract the longest edge and put $`v_0=v_N=0`$,
taking $`v_1,\ldots,v_{N-1}`$ as a basis. Use the linear map

```math
 A v_j=-\sum_{i=1}^j v_i+\sum_{i=N-j+1}^{N} v_i .
```

The formula respects both zero vectors and gives trace
$`-k`$. For $`b_{d,p}=v_{p+d}-v_p`$ it telescopes to

```math
 A b_{d,p}=\sum_{p<t\le q} b_{d,t}
                 -\sum_{q<t\le p} b_{d,t}.
```

The vectors $`b_{d,p_d}`$ for $`d<N`$ also form a basis.
By Cramer's rule $`\sigma_d(t)`$ gives coordinate $`d`$ of
$`b_{d,t}`$ in this basis. Now take the trace again.
A right length contributes a term $`-1`$ at $`t=p_d`$.
Moving these terms to the other side gives the identity.

At a stopping point the three sums vanish. For termination
use the integer

```math
 \sum_{d=1}^N 2\min(p_d,q_d)+|R| .
```

Each step increases it, and the contribution of length $`d`$
is at most $`N-d`$. This proves the lemma.

### Reflections and signs

Let $`c`$ count central edges other than the longest, and put
$`s=c+1`$ for even $`N`$, $`s=c`$ for odd $`N`$. At **every**
tree we have

```math
 \#\{\text{reflections reversing sign}\}
    -\#\{\text{reflections preserving sign}\}=s.
```

Indeed add the trace identity to the one obtained by
reflecting the whole tree. The sums over strict improvements
cancel, and $`2k-|R|-|L|=s`$. Equivalently take the trace of
$`v_j\mapsto-v_{N-j}`$, whose diagonal entries in the tree
basis are the $`\sigma_d(q_d)`$.

It follows that **at least $`2^s`$ trees** are reachable from
any tree by sign-reversing reflections alone. The parameter
$`s`$ stays fixed. At a tree differing from the start in
$`i`$ positions we have at least $`s-i`$ sign-reversing
reflections increasing this distance. At the next distance
there are at most $`i+1`$ decreasing it. Thus by counting
edges we get at least $`\binom si`$ trees at each distance
$`0\le i\le s`$.

### Parity with some choices fixed

We can ask for balance between even and odd numbers of
reflections in a class. How many choices may we hold fixed?
It matters whether the **walks** have to respect the pins.

Contract the central edges, including the longest edge. The
remaining vertices consist of $p$ pairs exchanged by reflection
and $`s+1`$ fixed vertices, with $s$ as in the
[sign count](#reflections-and-signs). There are $`2p+s`$
noncentral lengths. Fix either position of any number of them,
leaving $m$ free. For each free length choose a preferred one
of its two positions. Use one bit per length, 0 for the
preferred position and 1 for its reflection.

A bit *uses* a pair if one endpoint moves in that pair.
A bit using no pair is immaterial to the tree test and
may be toggled freely. A bit using two pairs links them.
Form a graph on the $p$ pairs using these links.

**Parity theorem.** *Suppose $`m>2p`$ and every connected
component of the graph on pairs has at most four vertices.
In **each class with the pins held fixed** there are equally
many trees of either parity of the sum of the bits.*

*For $`m>2p`$ the conclusion holds through $`N=15`$
even without the restriction on the graph. At $`N=16`$
it can fail with five pairs.*

Here and below, the classes allow just the individual
reflections of free edges. No hypothesis about increasing
depth is required.

There is also a bound without a restriction on the links.
Let $G$ be the multilinear polynomial on the bits taking
value 1 on a chosen class and 0 elsewhere, including on
choices giving no tree. For a component of the graph on
pairs of order $q$ put

```math
 b(q)=\max\left(0,\min\left(q-4,
                   \left\lfloor\frac{3q-6}{4}\right\rfloor\right)\right).
```

**Degree bound.** *Every monomial of $G$ uses at most
$`2q+b(q)`$ bits of each such component. In fact its bits
using only pairs from **any** set of $q$ pairs satisfy this
bound.*

In particular the size of the class is divisible by

```math
 2^{\max(0,m-2p-\sum_q b(q))},
```

counting the orders $q$ once per component. Indeed all
coefficients are integral by interpolation on the Boolean
cube, and a monomial of degree $d$ sums to $`2^{m-d}`$.
A class violating parity at $`m=2p+1`$ has degree $m$.
Thus the first extra unit $`b(5)=1`$ is necessary.

#### Reducing the coefficient test

By the coefficient formula [[17, Theorem 3.3]][ref], the
top coefficient on a face of the cube is its alternating sum,
up to sign. Consequently if a monomial of $G$ has nonzero
coefficient, **any subset** of its bits can be left free,
fixing the others suitably, to obtain an unbalanced class.
Indeed the coefficient in just those variables is a nonzero
multilinear polynomial in the rest, since it contains the
remaining part of the monomial. It is nonzero at some Boolean
point. The restriction of the original class is a union of
classes on the face, so one of them is unbalanced.

Take a nonempty set of such bits, using $q$ pairs. Contract
the fixed edges of this face. We get a graph on one more
vertex than the number of bits. Each pair has two images
in this graph. Images may coincide with one another, and
even a fixed endpoint of a free edge may coincide with a
moving image. A bit has one of two forms.

- A single pair is used. The choices join a fixed vertex
  to one image or the other.
- Two different pairs are used. The choices join their
  images in one of the two matchings, one edge per choice.

Indeed using the two members of the same pair would leave
an edge unchanged after reflection. This would balance the
class. Call bits of the first kind single and the others
links. The support of a bit records the pair names used,
before identifications.

Suppose there are $`2q+h`$ bits with $`h>0`$. A vertex
that is not a moving image occurs in at least two singles.
It must occur somewhere for connectivity. If it occurs
just once, its incident edge can toggle freely since the
vertex is a leaf either way. There are at least $`h+1`$
such vertices. Thus the number $a$ of singles satisfies

```math
 a\ge 2h+3.
```

Indeed equality at $`2h+2`$ in the initial count would
give $`2q`$ distinct moving images, and no fixed endpoint
coinciding with a moving image. We still have a genuine
involution. Its trace on the incidence space is $h$,
the number of fixed vertices less one. Orient each option
and carry the orientation along in reflecting. In a tree
basis, diagonal entries are zero at blocked bits and
$`\pm1`$ at possible flips, by the determinant test. The
signs agree at the two ends of a flip, being reciprocal.
Summing over either parity in a class gives the same total
and hence the same size, a contradiction. This argument
also applies whenever the pins preserve the involution
with positive trace.

#### At most four pairs

Suppose some monomial violates the bound $`2q`$ on at most
four pairs. Choose the smallest such $q$ and keep just
$`2q+1`$ of these bits. By the coefficient test we may work
on this face. Every pair is used at least three times,
since deleting it and its incident bits must leave at most
$`2(q-1)`$ bits. The links connect the pairs, since otherwise
the bounds on smaller sets add. With $k$ links we obtain

```math
 q-1\le k=2q+1-a\le2q-4 .
```

Thus $`q=3`$ or 4. Here is the full finite check for these
two cases, including all identifications.

1. On $q$ named pairs enumerate multisets of $k$ links
   giving a connected graph. Enumerate up to two singles
   per pair, using each pair at least three times in all.
   By naming the two images in each pair we may assume the
   matchings on a spanning tree of links join like indices.
   Try both matchings on each other link.
2. If $f$ vertices are not moving images, then
   $`2\le f\le a/2`$. At $`f=2`$ there are no identifications,
   and at $`f=3`$ there is one. Try every identification,
   including one within a pair. No larger $f$ occurs.
3. Assign the fixed endpoints of the singles arbitrarily
   among the $`2q+2`$ vertices, using each of the $f$ vertices
   at least twice. Within a pair take these endpoints in
   sorted order. Skip the genuine involutions at $`f=2`$.
4. Keep the bit strings giving trees, by adding the edges
   one by one and discarding cycles. Search by single flips
   and sum the parity signs separately in each class.

| Pairs | Systems | Trees | Classes | Unbalanced |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 198 | 4,752 | 732 | 0 |
| 4 | 78,864 | 4,965,504 | 407,520 | 0 |

This proves the small bound and the first assertion of
the parity theorem.

#### Larger sets of pairs

Fix a monomial and any $q$ pairs. Count only its bits with
support contained in these pairs. Write their number as
$`2q+h`$, and suppose $`h>0`$. The sum of the numbers of
bits using the individual pairs is

```math
 2(2q+h)-a\le4q-3.
```

Some pair is used at most three times. Deleting it lowers
the excess $h$ by at most one, so induction from four pairs
gives $`h\le q-4`$.

For the second bound take a subset of these pairs with
largest excess, breaking ties by smallest size. Use
$`q',h',a'`$ for its parameters. Each pair is used at
least three times. Call a pair full if it has two singles.
No two full pairs can be linked, by the bound on two pairs.
A pair with $j$ singles can have at most $`2-j`$ links to
full pairs. Otherwise take $`3-j`$ such links with their
ends. The singles and these links alone violate the bound
on at most four pairs.

Thus the number $u$ of full pairs is at most $`2q'-a'`$,
since each of them needs at least one link. Also
$`a'\le q'+u`$. It follows that

```math
 2h+3\le2h'+3\le a'\le3q'/2\le3q/2,
```

as required.

#### The first unbalanced example

To check the remaining orders through $`N=15`$, we need
$`p\ge5`$ and at least one pin, since without pins the trace
applies. Thus $`s\ge2`$. Since $`p+s=\lfloor N/2\rfloor`$,
we need only $`N=14,15`$ with $`p=5`$, $`s=2`$ and one pin.
The pin determines which edges are contracted in addition
to the central edges.

Enumerate the central lengths and the depths of the other
twelve edges. The pin may be taken on the left by reflection.
It must touch a moving pair, since joining fixed vertices
preserves the involution. No other bit can join two fixed
vertices. Each pair must occur at least three times among
the free bits, with at most two singles. As above there
must be five to seven singles. Require each fixed vertex
missed by the pin to occur at least twice. A fixed vertex
on the pin must occur at least once among the free bits,
or after contraction no fixed endpoint would coincide with
a moving image and the trace would apply again.

| $N$ | Systems | Trees | Classes | Unbalanced |
| ---: | ---: | ---: | ---: | ---: |
| 14 | 3,988 | 772,612 | 39,288 | 0 |
| 15 | 17,364 | 3,241,848 | 177,098 | 0 |

At $`N=16`$ take the position vector

```math
 (6,7,8,4,5,6,7,5,3,1,2,0,2,1,0,0).
```

The central lengths are 2, 14 and 16. Pin 3 and 15.
Of the $`2^{11}`$ choices, 200 are trees. There are nine
classes of size two, one of size 23 and one of size 159.
The displayed tree belongs to the last class. Relative to
it this class has 79 even and 80 odd choices. All 800 trees
before pinning belong to one class. Thus there is a distinction
between fixing bits during the walk and just counting trees
of an unrestricted class at prescribed bits.

The [checker][pincheck] implements both finite reductions
and checks the example.

```sh
cd scripts/graceful-sliding
clang++ -O3 -std=c++20 check_reflection_balance.cpp -o /tmp/balance
/tmp/balance
```

[pincheck]: ../../scripts/graceful-sliding/check_reflection_balance.cpp

### A binomial distribution

Partition the trees into classes under reflections alone,
allowing either sign. Call a class *terminal* if no tree
of the class admits a slide increasing depth. Every slide
component contains a terminal class, by maximizing the sum
of the depths.

**Counting theorem.** *In each terminal class there is a
positive integer $`a`$ such that the number of trees with
$`k-s+i`$ right edges is exactly $`a\binom si`$ for
$`0\le i\le s`$. There are no other trees in the class.
We have $`a=1`$ precisely when the class is obtained from
one tree by independently reflecting a fixed set of
$`s`$ edges.*

Give each reflection weight 1 for a sign reversal and
$`-1`$ otherwise. For a tree with $`r`$ right edges the
total weight going up to $`r+1`$ is $`k-r`$, by the trace
identity. The total going down is $`s-k+r`$. At the maximum
of $`r`$ the first vanishes and at the minimum the second
vanishes. Thus the levels are as stated. In particular
from each tree one can reach either extreme monotonically
using just sign reversals. Writing $`a_i`$ for the size of
level $`i`$, the total weight between consecutive levels is

```math
 (s-i)a_i=(i+1)a_{i+1}.
```

This gives the formula with $`a=a_0`$. If $`a=1`$, every
tree is obtained from the unique bottom tree by reflecting
some left edges to the right. At level $`i`$ at most the
$`i`$ changed edges can take us down, so all of them do,
and with weight 1. Starting at the unique top tree we can
thus undo its $`s`$ changes in any order. This gives all
$`2^s`$ trees. The converse follows by counting.

At $`N=6`$ one terminal class consists of

```math
 (2,3,0,0,1,0),\qquad (2,3,3,0,1,0).
```

Only length 3 can reflect. At either tree the only other
slide sets $`p_1=1`$, decreasing depth. In particular the
balancing lemma alone cannot take us from an arbitrary tree
to one where every edge has maximum possible depth.
There are also [examples](#terminal-classes-larger-than-a-cube)
with $`a>1`$.

### Counting monotone paths

A sign-preserving reflection in a terminal class requires
$`a\ge3`$. In fact, starting at its lower end and going up
we can reach at least three top trees, and starting at its
upper end and going down we can reach at least three bottom
trees.

Put $`g(T)=(-1)^rD_N(T)`$, so a step has weight the ratio
of these signs. Let $`P(T,U)`$ count paths from a tree $`T`$
at level $`i`$ down to a bottom tree $`U`$, decreasing by
one level at every step. Iterating the weighted counts gives

```math
 \sum_U P(T,U)g(U)=i!\,g(T),\qquad 0\le P(T,U)\le i!.
```

The upper bound holds because the two trees specify the
$`i`$ lengths to reflect, if a path exists. Take $`T`$ to
be the upper end of the sign-preserving reflection. Going
down along it and then by sign reversals reaches a bottom
tree of opposite $`g`$. Its negative contribution relative
to $`g(T)`$ forces at least two other bottom trees. The
upward proof uses $`(s-i)!`$ in the same way.

### Excluding two bottom trees

**Reflection gap.** *In a terminal class $`a=1`$ or $`a\ge3`$.*

Suppose $`a=2`$. By the path count every reflection reverses
sign. At level $`i`$ every tree has $`i`$ neighbors below and
$`s-i`$ above. Identify a tree with its set of right lengths.
We have a subgraph of a cube and every pair of its vertices
differing at one length is adjacent.

Every bottom tree reaches **both** top trees by upward paths.
Indeed if it reaches only one, all $`s!`$ orders of the changes
to that tree occur. This gives a cube already accounting for
every neighbor at each of its vertices, impossible in a connected
class twice as large.

Write $`A,B`$ for the two bottom sets. Let $`i`$ be the first
level with a vertex reachable from both. At all lower levels the
vertices reached from $`A`$ form full layers of the cube on the
$`s`$ possible first steps. Indeed if a vertex is reached only
from $`A`$, every order of its upward steps from $`A`$ works,
by the downward path count. Thus only possible first steps can
be used and the numbers of upward neighbors force all choices.
The same holds for $`B`$.

A vertex at level $`i`$ reached from both has just one
predecessor from each bottom. Indeed among the additions to
$`A`$ exactly one must be outside the possible first steps.
Otherwise all $`i`$ predecessors are reached from $`A`$, or
none is. Thus $`i=2`$. The number of such vertices is even.
Of the $`s(s-1)`$ upward paths of length two from $`A`$, each
vertex reached from both gets one and every other destination
gets two. In particular at least two sets on level 2 contain
$`A\cup B`$. Hence $`A,B`$ differ by exchanging a single
element. Reversing the levels proves the same for the tops.

Suppress the fixed members of $`A\cap B`$. The bottoms are
now $`\{u\},\{v\}`$, and the tops are $`\{u,v,x\}\cup Z`$ and
$`\{u,v,y\}\cup Z`$ for a set $`Z`$ of size $`s-2`$.
The set $`\{u,v\}`$ is absent, since it would have two downward
neighbors. Thus every first step adds $`x,y`$ or a member of
$`Z`$, and all these choices occur. Once $`x`$ is added only
one top is possible, so the whole interval to it occurs, and
similarly for $`y`$. Any vertex containing just one of $`u,v`$
can descend in every order to its unique bottom. In particular
we can drop $`x`$ or $`y`$ in such vertices.

Consequently the class contains all subsets of $`Z`$ combined
with the following eight sets, where juxtaposition means union.

```math
 u,\quad ux,\quad uy,\quad uvx,\quad uvy,\quad vx,\quad vy,\quad v .
```

These account for all $`2^{s+1}`$ vertices. We next show that
this product with an eight-cycle is impossible for reflections.

### Four reflected paths

Start at the bottom $`u`$. Contract the longest edge. Write
$`\rho`$ for reflection of the vertices, fixing the contracted
vertex. Over $`\mathbb F_2`$ write the reflected edges in the
tree basis. Entry $`ij`$ is 1 just when the tree path for
$`\rho(e_j)`$ uses $`e_i`$. A set of edges can be reflected
simultaneously to give a tree precisely when the corresponding
principal minor is 1, by expanding the determinant at the
unchanged columns.

On $`u,v,x,y`$ in that order the principal matrix is

```math
 Q=\begin{pmatrix}
 0&1&0&0\\[2pt]
 1&0&1&1\\[2pt]
 0&1&1&1\\[2pt]
 0&1&1&1
 \end{pmatrix}.
```

Indeed the sets of **changes** from the bottom in the displayed
eight-cycle are

```math
 \varnothing,\ x,\ y,\ vx,\ vy,\ uvx,\ uvy,\ uv.
```

All other singletons and pairs have zero minor. Each is one
change from a member of the class, so a tree there would also
belong to the class. This gives the diagonal and all reciprocal
pairs of entries except those between $`u`$ and $`z=x,y`$,
whose product is zero. The minor on $`uvz`$ gives their sum
zero too.

For each other edge $`h`$ let $`f`$ be its row on these four
columns and $`g`$ its column on these four rows. We identify
both vectors with sets, using $`+`$ for symmetric difference.
We have the rule

```math
 f\ne0,\quad g\ne0\quad\Longrightarrow\quad g=f+xy .
```

Indeed, after any listed set $`S`$ of changes the possibility
of reflecting $`h`$ is unchanged, by the product description.
A central edge stays fixed and has diagonal entry 1 throughout.
Taking the determinant on $`S\cup\{h\}`$ by the Schur complement
gives $`f_S Q[S]^{-1}g_S=0`$ for nonempty $`S`$ in the list.
For $`z=x,y`$ the tests on $`z,uv,vz,uvz`$ reduce to

```math
 f_z g_z=0,\qquad f_u g_v=f_v g_u,\qquad
 f_i g_i=f_i g_z+f_z g_i\quad(i=u,v).
```

If both vectors are nonzero they must agree on $`u,v`$, since
a discrepancy forces one vector zero. A common 1 there forces
opposite bits on both $`x,y`$. With no common 1 the two
nonempty supports on $`x,y`$ are disjoint. This proves the rule.

### A tree on five vertices

Contract all edges except the four in $`Q`$. The columns of
$`Q`$ say that the paths of the reflected edges use respectively
$`v,uxy,vxy,vxy`$. Thus $`x,y`$ form a path (the intersection
of the last two distinct paths). Call it $`P,M,R`$ in order,
naming $`x,y`$ so $`v`$ joins $`P`$ to a new vertex $`D`$.
Edge $`u`$ joins $`E\in\{P,R\}`$ to the fifth vertex $`U`$.
Write $`E'`$ for the other one of $`P,R`$. The reflected
edges therefore have ends

```math
 \rho(e_u):PD,\qquad \rho(e_v):UE',\qquad
 \rho(e_x):DR,\qquad \rho(e_y):DR .
```

For a label $`a`$ in any of these five trees before contraction,
give it the value $`\mu(a)`$ equal to the tree of $`\rho(a)`$.
On an edge $`h`$ within one tree the set $`g`$ is exactly the
path between the endpoint values. We use the rule above to
control the possible changes of value.

Within $`M`$ follow the path between the ends there of $`e_x`$
and $`e_y`$. On each edge of this path $`f=vxy`$, since just
these three reflected paths traverse $`M`$. So the values
can change only along $`v`$. Both endpoint values are in
$`\{D,R\}`$, hence they agree. Similarly in $`U`$, between
the ends there of $`e_u`$ and $`\rho(e_v)`$, we have $`f=v`$.
The values can differ only by the path $`vxy`$. Both are
in $`\{D,P\}`$, so again they agree.

In $`D`$ mark four terminals (allowing coincidences), the ends
of the indicated edges. The preceding equalities and the fact
that $`\rho`$ is an involution give the following table. In
each row the two values are either the first pair or the
second pair.

| Terminals | First pair | Second pair |
| --- | --- | --- |
| $`\rho(e_x),\rho(e_y)`$ | $`M,M`$ | $`P,R`$ |
| $`\rho(e_u),e_v`$ | $`U,U`$ | $`E,E'`$ |

For example, if both ends at $`M`$ reflect into $`D`$, the
first row is $`M,M`$. Otherwise they both reflect into $`R`$
and the ends in $`D`$ come from $`P,R`$.

The three reflected paths for $`x,y,u`$ run from their terminals
to the terminal of $`e_v`$ in $`D`$. The fourth reflected path
misses $`D`$. Thus $`f`$ on any edge separating terminals is
the sum of the marks on either side, using the marks

```math
 x,\ y,\ u,\ uxy
```

in table order. The four terminal paths can be viewed as two
pairs meeting at two junctions, with a path between the
junctions. Allow zero lengths, so this also covers a single
junction or terminals on one another's paths.

On the four individual paths from the terminals to their
junctions the respective changes allowed by the rule are

```math
 y,\ x,\ uxy,\ u
```

or no change. This holds along each whole path, since the
same nonempty $`f`$ applies on every edge. Between junctions
the change is zero or one of $`ux,uy`$, by adding the marks
in a pair and then adding $`xy`$. In particular the change
cannot be $`xy`$.

If the first row has values $`P,R`$, neither can change on
its individual path, since $`P`$ misses $`y`$ and $`R`$
misses $`x`$. This would put $`P,R`$ at the junctions,
impossible. Likewise values $`E,E'`$ in the second row
cannot change there, since $`uxy`$ joins $`U,E'`$ and
$`u`$ joins $`U,E`$. Again the junctions would differ by
$`xy`$.

So the values are $`M,M,U,U`$. If paired by rows, the
junctions have values $`M,U`$, but these pairs force no
change between junctions. With pairs across rows each junction
must have a value accessible from both $`M`$ and $`U`$.
This forces $`P,R`$ in some order, once again impossible.
This proves the reflection gap.

### An obstruction to a direct argument

A sign-preserving reflection between two trees neither of
which has a depth increase need not belong to a terminal
class. For example, at $`N=16`$ take

```math
 p=(11,6,7,4,6,5,8,5,0,0,3,1,1,2,1,0).
```

We can change $`p_{12}`$ from 1 to 3 without changing the
sign. At each tree every strictly deeper position has its
ends on the same side of the corresponding cut. But from
the displayed tree we can reflect length 15 and then make
$`p_{12}=2`$. Thus other reflections must be taken into
account when testing for a terminal class.

## Reaching an extreme leaf by paired reflections

A *paired reflection* reflects two different edges at once about
$`N/2`$, keeping a tree. Neither individual reflection need
be legal. The *full reflection family* of a tree consists of
all trees obtained by reflecting an arbitrary subset. Equivalently
it is the set of trees with the same depth at each length.

**Extreme leaf theorem.** *Keep the second-longest edge fixed,
say at $`\{0,N-1\}`$, for $`N\ge2`$. From any such tree one can
make $`N`$ a leaf, using only*

- *slides strictly increasing depth,*
- *individual reflections and*
- *paired reflections.*

*The total number of moves can be taken to be $`O(N^4)`$.*

This gives a reduction of Kotzig's conjecture. At a least
failure, every component missing the star has a pair of trees
in **different** components, one inside it, differing by a
paired reflection at two lengths at most $`N-2`$. Indeed either
extreme leaf suffices by [induction](staircases.md#token-maps). The two
individual reflections of that pair must both fail, and the
common forest must be locked, with the two lengths offering
exactly the same two joins. Otherwise the completion graph on
three vertices is connected as in the
[two-length test](locks.md#locks-involving-the-unit-edge).

Such a pair cannot always be simulated by ordinary slides.
In the [example on 53 vertices](counterexample.md#other-obstructions)
we can reflect the two leaf edges $`\{8,18\}`$ and $`\{1,44\}`$
together and leave the original component.

### The full family

We use the one-pin reflection theorem [[24, §1]][ref].
For an involution on $`n`$ vertices, give each indexed edge the
two options obtained from one another by the involution. Any two
spanning tree choices agreeing at one index can be connected with
this index fixed, changing one or two choices per step, in at most
$`\lfloor n^2/4\rfloor`$ steps.

Here is a check of the reduction in that argument. It applies
also when some options coincide. We may retain the index bits.
With nothing pinned any specified bit can always be toggled by
changing at most two bits. Indeed in the tree basis the matrix
$`M`$ of the involution has $`M^2=I`$. If $`M_{ii}=0`$, some
$`M_{ij}M_{ji}\ne0`$, giving an invertible principal pair.
Use the [minor test](#four-reflected-paths).

Contract invariant edges, and discard leaves that are fixed
vertices. Otherwise some two-vertex orbit has degree two or
three in total by the degree sum. At degree two its vertices
are leaves and their assignments can be switched together if
needed. At degree three write the incident options as
$`v^\pm p_i^\pm`$, $`i=1,2,3`$. Deleting the orbit leaves two
trees. A local state specifies which side has two edges and
which index is alone on the other side. It works just when the
two neighbors on the double side are separated by the two trees.

- Without a pin here, the two endpoint states can be adjusted
  to have the same lone index. Each has two choices on its
  double side and these sets intersect. Suppress the orbit
  to an edge between the other two neighbors and use induction.
  To lift a step reflecting this new edge, first change the
  lone index to the other possibility on the current side.
  Now the desired opposite-side state with the old lone index
  differs in just one bit. Take that change along with the
  possible change elsewhere.
- With index 1 pinned on the plus side, there are three local
  states, tested by the pairs $`1^+2^+,1^+3^+,2^-3^-`$ of
  neighbors. If exactly one of the first two works, the pair
  $`2^+3^+`$ also works. In the smaller tree we can toggle it
  to $`2^-3^-`$ with at most one further change, by the minor
  test. This reaches the third state with just one local change.
  Conversely from the third we can reach one of the first two
  this way. Hence the endpoint states can be made equal, by
  adjusting both if necessary. Suppress to their common pair
  and pin it in the induction.

Each bit changes at most $`n-1`$ times by induction. In the
degree-three step each local bit changes at most once per
toggle of the new edge, plus at most two endpoint changes.
This also bounds the extra steps by $`n-1`$ when removing two
vertices. Removing a single vertex costs at most one extra step.
These recurrences give the stated bound.

### Two prescribed separations

We will need the following graph lemma. A Laman graph has
$`2n-3`$ edges on $`n\ge2`$ vertices with at most $`2s-3`$
edges on every set of $`s\ge2`$ vertices.

**Separation lemma.** *Given any two pairs of distinct vertices
of a Laman graph, possibly overlapping or equal, partition its
edges into a spanning tree and a spanning forest of two trees
separating both pairs.*

Induct from $`n=2`$, with both vertices isolated in the forest.
For $`n\ge3`$ the minimum degree is at least two. We first
try to remove a vertex of degree two or three outside the
prescribed pairs by an inverse Henneberg step.

At degree two just remove it. Give one edge to each part when
lifting the partition. At degree three remove it and add an
edge between two of its neighbors, keeping a Laman graph.
Subdivide that edge when lifting and give the third edge to the
other part. These operations preserve the separations.

To see that the added edge can be chosen, call a vertex set of
size $`s\ge2`$ tight if it spans $`2s-3`$ edges after deletion.
No tight set contains all three neighbors, since adding back
the deleted vertex would violate sparsity. Two tight sets
meeting in at least two vertices have tight union by counting
on the intersection. If every pair of neighbors were blocked
by a tight set, the three sets would therefore meet pairwise
in just the respective common neighbors, with no triple
intersection. Their edges then already give $`2s-3`$ on
their union of size $`s`$, another contradiction.

If no such unprescribed vertex exists, use

```math
 \sum_v (4-\deg v)=6.
```

At most four vertices can contribute positively. At least two
must have degree two and at least one of these occurs in only
one of the two pairs. Indeed identical pairs would give at
most four in total. Delete this vertex and replace it in
its pair by a neighbor different from its partner. Apply
induction and attach the deleted vertex to this neighbor in
the forest, using its other edge in the tree. This proves
the separation lemma.

### A property of a family with no inward slide

Call a full family *stationary* if **none** of its trees admits
a slide increasing depth. We prove the following stronger
statement.

**Spoke theorem for reflections.** *In a stationary full family
one can prescribe independently, for every depth-zero edge other
than the longest, which extreme it touches.*

Contract $`0,N`$ to a root. The depth-zero edges in question
are spokes. The two options of every other edge are internal.
Write $`\rho(i)=N-i`$.

Suppose some prescription fails. Apply Rado's theorem to
the prescribed spokes and the internal pairs of options.
Some list of lengths has rank less than its size. Consider
the components of the graph of **all** the internal options
on this list, on labels $`1,\ldots,N-1`$. They are permuted
by reflection. Each internal length belongs to a single orbit
of components, as does each spoke on the list, according to
where its nonroot ends lie. Ranks add over these groups,
since they meet at most at the root.

A group with only one component in its orbit loses no rank
on prescribing the spokes. Nor does a group with two components
if both are reached by prescribed spokes, or neither is.
Before the prescriptions each group has rank at least its
size, by the existence of a tree. Thus some deficient group
has two components $`U,\rho U`$ with prescribed spokes only
to $`U`$. Writing $`u=|U|`$, its prescribed rank is
$`2u-1`$, down from $`2u`$, so it has exactly $`2u`$ lengths.

Represent each length of the group on $`U`$ together with the
root by using its option there. Keep track of the actual
extreme at a spoke. The other copy is its reflection. In any
tree of the family the choices on the two copies partition
the represented edges into **two spanning trees**. Each side
is acyclic and has room for at most $`u`$ edges.

Choose a smallest vertex set $`W`$ of size $`s\ge2`$ spanning
$`2s-2`$ represented edges. Let $`K`$ be these edges. They
too split into two spanning trees. There are no parallel edges
except possibly between the root and one label. Deleting any
one edge of $`K`$ leaves a Laman graph, since every proper
subset $`S`$ of at least two vertices has at most $`2|S|-3`$ edges.

### Contracting outside the two trees

Take one tree in the family and contract all its edges except
the $`2s-2`$ lengths of $`K`$. Denote the image of a label by
$`\lambda`$. The two copies of $`W`$ map injectively on each
side, since the path between two vertices of one copy uses
only its selected edges. Their images meet in just one
vertex, by the count $`2s-1`$ after contraction. In particular
**every** partition of $`K`$ into two spanning trees gives a
tree in the original family with these outside choices fixed.

We claim that for every length of $`K`$ **all strictly deeper
pairs become loops** under $`\lambda`$. Otherwise consider a
nonloop. Its path in the contracted tree must connect two
distinct vertices in at least one copy. If it goes from one
copy to the other use the common vertex as one end of this
part of the path. Thus the two vertices to connect inside
the copy are independent of the choice of spanning trees.

Let $`e`$ be the represented edge of this length. In $`K-e`$
apply the separation lemma to the ends of $`e`$ and these two
vertices. Use the two-tree forest plus $`e`$ on this side
and the complementary spanning tree on the other side.
The nonloop now has a path using $`e`$, allowing the strictly
deeper slide. This contradicts stationarity.

### A cycle of right edges

Use the vectors $`v_i`$ of the [balancing lemma](#reflecting-individual-edges)
and let $`P=-A`$ for the map there. Write $`Q`$ for projection
by $`\lambda`$, taking the image of the root as zero. For any
oriented edge vector $`b`$ on the first copy of $`K`$ we have

```math
 Q P b=
 \begin{cases}
 Qb & \text{if the edge is right},\\[2pt]
 Q\rho b & \text{if the edge is left}.
 \end{cases}
```

There are no central edges in the group. The formula follows
by telescoping as in the balancing lemma, since all strictly
inner terms project to zero. Reflection here carries the
orientation along with the edge.

Take a simple cycle in $`K`$, allowing a parallel pair.
Such a cycle exists by the edge count. Orient it cyclically.
Its vectors on the first copy sum to zero, including when two
spokes use different actual extremes. Apply $`QP`$. The
vectors of the two projected copies live in independent
incidence spaces since they share just one vertex. On each
side a proper nonempty part of the cycle is independent.
Thus the edges of the cycle on the first copy must **all**
be left or **all** be right.

Use the right copy of the cycle, reflecting it if necessary.
All its spokes use the same actual extreme $`N`$.
This also rules out a parallel pair, since two different
lengths cannot give the same actual edge. We now have an
ordinary cycle of distinct labels whose reflected labels
have pairwise distinct $`\lambda`$ images.

For each edge $`xy`$ of this cycle put $`t_{xy}=x+y-N>0`$.
At all integer shifts $`0<h<t_{xy}`$ we have

```math
 \lambda(x-h)=\lambda(y-h).
```

But at $`h=t_{xy}`$ the images are
$`\lambda(\rho y),\lambda(\rho x)`$, which differ. Take the
smallest $`t`$ among these thresholds. It cannot occur just
once, since the rest of the cycle equates the two images at
shift $`t`$. Adjacent edges cannot both attain it, since
their other endpoints would be equal. Take two successive
occurrences $`uv,xy`$ in cyclic order. The intervening path
from $`v`$ to $`x`$ gives

```math
 \lambda(\rho u)=\lambda(v-t)=\lambda(x-t)=\lambda(\rho y).
```

This forces $`u=y`$, again giving adjacent edges. The
contradiction proves the spoke theorem.

### Finishing the reduction

Use the one-pin theorem within the starting family, keeping
$`\{0,N-1\}`$. If some member admits an inward slide we can
choose such a member with the pin, by reflecting the whole
tree if necessary. The slide itself cannot affect the pin.
Repeat in the new family. There are at most
$`\sum_{d<N}\lfloor(N-d)/2\rfloor`$ increases of total depth.
In a stationary family prescribe all spokes at 0, including
the pin, and use the one-pin theorem once more. This makes
$`N`$ a leaf within the stated cost.

For example at $`N=10`$ the family of

```math
 (3,4,1,3,0,2,1,1,0,0)
```

is stationary even though lengths 1, 3 and 5 could have larger
depths on other trees. Contract the central even edges and
name each resulting vertex by its distance from the middle.
The five odd edges in increasing length order give
$`12,14,05,34,45`$ in this notation. Reflection does not
affect these pairs. The deeper options of 1 give $`01`$,
those of 3 give $`03,12`$ and those of 5 give $`14,23`$.
None crosses the corresponding cut. All 32 reflection
choices are trees. Thus reaching an extreme leaf here uses
a different stopping condition from centering every edge.

## The determinant of a reflection family

The orientation of the edges in a stationary family is
restricted. Recall that *stationary* means no
tree in the full reflection family admits a slide increasing
depth. The condition applies to every tree in the family,
including those requiring paired reflections to reach.

Here is a structural consequence. Contract the central edges.
The remaining vertices are fixed vertices and pairs exchanged
by $\rho$. Each length has a left option and a right option.
Refer to the options by their original positions throughout
contractions.

Take a smallest nonempty group of lengths for which the rank
of **all** their options equals the number of lengths in the
group. Record the group and contract all its options. Repeat
until no lengths remain. There is always such a group since a
tree uses one option of each remaining length.

**Structure theorem.** *For a stationary family each group,
on the vertices it uses at its step, has the following form.*

- *There are $p$ pairs of vertices and $f\ge1$ fixed vertices.
  On identifying each pair, we get a connected graph $G$ of
  $2p+f-1$ edges, one per length.*
- *Pick one vertex of each pair. The picks can be made so that
  the right options are precisely a copy of $G$ on the picked
  vertices and the fixed vertices. The left options are the
  other copy. The two meet just at the fixed vertices.*
- *Independently for each group, choose one copy of each edge
  to form a spanning tree of the union. All these choices lift
  to trees and give the entire family.*

In particular the pairs at every step are original, uncontracted
label pairs. Only fixed vertices can stand for several labels.

A group with $p=0$ has just one length with a free choice.
For $p=1$ there is just one fixed vertex and two lengths.
We must choose one right and one left, in either order.
Thus if all groups have $p\le1$, the family consists entirely
of independent single choices and synchronized pairs. It
has the minimum size $`2^{\lfloor N/2\rfloor}`$ of
[[24, §4]][ref]. We return below to the possibility $p\ge2$.

### A harmonic polynomial

Let $m$ be the number of noncentral lengths and $t$ the number
of vertex pairs just after contracting all central edges.
Thus $t=k-s$, $m=2t+s$ in the
[reflection count](#reflections-and-signs). Give each right
option an orientation and carry it along when reflecting to
the left. Put $`x_i=1`$ for right and $`x_i=-1`$ for left.
Let $F$ be the multilinear interpolation of the oriented
tree determinant, zero for invalid choices.

In symmetric and antisymmetric coordinates on vertices,
the incidence matrix, with one redundant coordinate dropped,
has the form [[24, §2]][ref]

```math
 B(x)=[U,\mathrm{diag}(x)V],\qquad F(x)=c\det B(x).
```

Here $c$ is a nonzero constant. The $m-t$ columns of $U$ give
incidence on the graph of vertex orbits. Each of the $t$
columns of $V$ uses the difference of the indicators of the
two vertices of a pair, evaluated on the oriented right edges.
In particular $F$ is homogeneous of degree $t$. Work over
the reals.

**Harmonic identity.** *For a stationary family,*

```math
 DF=0,\qquad D=\sum_{i=1}^m \partial_{x_i}.
```

*Equivalently, translating every variable by the same amount
leaves $F$ unchanged.*

First take a sign vector $x$ giving a tree and let $r$
count its right options. For the vector $`x^{(i)}`$ with
bit $i$ flipped write $`w_i=F(x^{(i)})/F(x)`$. In the
[weighted reflection count](#a-binomial-distribution) these
are exactly the weights, including zero for a forbidden
change. Carrying the orientation along reverses the usual
increasing-label orientation on a flip. The weights sum to
$k-r$ on the left and $s-k+r$ on the right. Thus

```math
 2DF(x)/F(x)=\sum_i x_i(1-w_i)=2r-m-(s-2k+2r)=0.
```

The point is to extend this to **all** sign vectors.
Take the inner product by averaging on the sign cube. Then

```math
 0=\left\langle\left(\sum_i x_i\right)F,DF\right\rangle
   =\langle DF,DF\rangle .
```

Indeed each summand of the average is zero by the preceding
calculation or $F(x)=0$. In the product on the left, reducing
$`x_i^2`$ to 1 gives $DF$ in degree $t-1$ and only terms of
degree $t+1$ besides. Distinct squarefree monomials are
orthogonal. This proves the identity.

### Passing to one group

At each step all choices of a tree on the original labels
use a basis on the group. Indeed the rank of a set of lengths
is the rank of the union of its options, at least the size of
the set. Equality means the tree edges there span the same
components as this union. Conversely any choice spanning
these components works with any tree in the contraction.
This proves the product rule. The contraction respects
reflection since the union is invariant.

The determinant $F$ is a constant times the product of the
group determinants in their own variables. To see this,
take coordinates adapted to the successive spans, giving a
block triangular matrix. A common translation fixes every
factor separately. Indeed as a polynomial in the amount
of translation the product has degree zero.

Fix a group. In its incidence space, using a coordinate basis
even if the union is disconnected, write $B,U,V$ for the
corresponding matrices. Use the symmetric and antisymmetric
subspaces as before. We claim that

```math
 \mathrm{col}(V)\subseteq\mathrm{col}(U).
```

Here is a proof of this linear algebra step. Over the field of
rational functions in the variables of the group, put

```math
 L=[0,V] B^{-1}.
```

The directed graph $`i\to j`$ for nonzero $`L_{ij}`$ is
strongly connected. In fact specialize to any permissible
choice of signs. Row $i$ of $L$ expresses the difference of
the two options, divided by 2, in the chosen basis. A proper
nonempty set with no arc out would have both options of all
its members in the span of the chosen ones, contradicting
minimality. This argument works already at the specialization.

Differentiating the inverse and the determinant gives

```math
 \partial_{x_h} L_{ij}=-L_{ih}L_{hj},\qquad
 L_{ii}=\frac{\partial_{x_i}\det B}{\det B}.
```

The first identity makes the arc relation transitive over the
function field. In a group of size greater than one every
off-diagonal entry is therefore nonzero. The second identity
makes the diagonal constant under common translation. By
the first identity so is $`L_{ij}L_{ji}`$. Each entry under
translation is a polynomial in the amount of translation,
since the denominator $`\det B`$ is unchanged. Thus **each
entry** is unchanged.

Differentiating in the common direction gives $`L^2=0`$.
Since $V$ has full column rank, $L$ has image
$`\mathrm{col}(V)`$ and kernel $`\mathrm{col}(U)`$.
This proves the claim.

### Reading the group as a graph

Ignore isolated vertices. The union of the options consists of
a single orbit of connected components, since otherwise ranks
add over those orbits and each would give a smaller group.

Two disjoint components exchanged by reflection are
impossible. Indeed they would give two copies of a graph
on $p$ vertex pairs, with $2p-2$ lengths partitioned into
two spanning trees. At the **first** occurrence of this case
all previous contractions merged vertices into fixed vertices.
So these two components would consist of actual labels.
The [two-tree argument](#contracting-outside-the-two-trees)
applies verbatim, choosing a minimal set with two spanning
trees, and gives the same
[cycle contradiction](#a-cycle-of-right-edges).

Thus the union is connected. Denote its numbers of vertex
pairs and fixed vertices by $p,f$. It has rank $2p+f-1$
and contracts to a single fixed vertex. Since $U,V$ have
respective ranks $p+f-1,p$, the inclusion proves $f\ge1$.
This also establishes inductively the assertion about
uncontracted pairs.

Identify the two vertices of each pair. The graph $G$ obtained
has no loop. A zero row in $U$ would force a zero row in $V$
too. Moreover $G$ has no cut vertex. Otherwise split its edges
into two nonempty connected parts sharing just that vertex.
On each part with $q$ pair vertices and $g$ fixed vertices
the rank is at most $2q+g-1$. The two bounds sum to at most
$2p+f$, whereas both ranks must exceed the respective numbers
of edges. This would require a sum of at least $2p+f+1$.

Take any two edges at a vertex of $G$ representing a pair.
They lie on a common cycle, allowing a parallel pair, since
deleting the vertex leaves the other ends connected or equal.
The signed cycle relation in $U$ holds also in $V$. At the
column for this pair the two contributions must cancel.
Hence both right options use the **same** member of the
pair. This proves the structure theorem.

For completeness, a group of size greater than one cannot
use an edge between two fixed vertices, since that length
alone would have rank one. With just one pair every length
therefore goes to a fixed vertex. Each fixed vertex needs
at least two incident lengths, or removing one length would
drop the rank. Hence $`2f\le f+1`$, giving $f=1$ as claimed.

### A group meeting just one fixed vertex

**Single fixed vertex.** *In a stationary family a group
with $f=1$ must have $p=1$.*

Suppose $p\ge2$. Write $o$ for the fixed vertex.
The $2p$ edges of $G$ partition into two spanning trees,
one used on each side. Deleting any one edge gives a Laman
graph. Indeed a proper subset of $q\ge2$ vertices can have
at most $2q-3$ edges. Equality at $2q-2$ would give a
smaller group of full rank, using both copies on this set.
In particular $G$ is simple.

Contract the edges outside the group in a particular tree.
The $2p+1$ vertices of its two copies of $G$ remain distinct
in this projection, since their union in the tree is connected.
The argument with [two prescribed separations](#two-prescribed-separations)
now works as before. All strictly deeper positions of each
length of the group project to loops. The two spanning trees
can be chosen arbitrarily, so the separation lemma would
otherwise put that length on the path between the projected
ends.

Since $o$ has degree at most $p$, at least $p$ edges avoid it.
They give a cycle on the $p$ remaining vertices. All right
options there use consistent **actual labels** and their
reflected labels are distinct in the projection. The
[minimum threshold argument](#a-cycle-of-right-edges)
excludes this cycle.

There is a useful count. The sum of $f-1$ over all groups
is $s$, since each contraction removes $p$ pairs and $2p+f-1$
lengths and we started with $t$ pairs and $2t+s$ lengths.

### Two kinds of larger group

For $p\ge2$ the graph $G$ is simple. Two edges with the
same ends would give a smaller group of rank two by the
structure theorem. Each pair vertex has degree at least three
and each fixed vertex has degree at least two, as removing
all lengths at one vertex would otherwise lose at least as
much rank as the number removed. No vertex is incident to
every edge since $G$ is simple and has at least as many edges
as vertices. These fixed vertex degrees imply $f\le2p-1$,
as no edge joins two fixed vertices.

Thus for $p=2$ the only possibilities are

- the complete graph on four vertices with the edge between
  the fixed vertices deleted, for $f=2$,
- the complete bipartite graph with parts of sizes 2 and 3,
  for $f=3$.

The [block construction](#terminal-classes-larger-than-a-cube)
below realizes the first graph in a stationary family.

### Prescribing a leaf

**Leaf theorem.** *In a stationary family any one label
$`x\ne N/2`$ can be made a leaf.*

- *If a central edge meets $x$, we keep that edge.*
- *Otherwise consider the group where $x$ first occurs.
  Any length incident with its vertex pair in that group
  can be specified as the length of the leaf edge.*

To see this we first give two rules for prescribing orientations
at a vertex of $G$.

**At a fixed vertex** in a group with $f\ge2$ we can prescribe
all incident options independently. This is immediate for a
single length. Otherwise apply Rado's theorem to the group with
these choices fixed. The only possible rank loss is as in
the [spoke theorem](#a-property-of-a-family-with-no-inward-slide),
treating this vertex as the root. It would require a full-rank
subgroup consisting of two sides joined at this root. By
minimality this must be the whole group, contrary to the
presence of a second fixed vertex.

**At a pair vertex** we can prescribe the options of all its
incident lengths in any way that uses both copies of the vertex.
This holds also for the synchronized pair. For the proof take
any list of lengths of the group. Remove from the list the
lengths incident to our pair $`a^+,a^-`$, and consider the
components of the union of all remaining options away from
these two vertices. Include isolates.

An orbit consisting of two components can be treated separately
with all the lengths attaching it to the pair. By the two-copy
description, one component can attach only to $`a^+`$, the
other only to $`a^-`$. Thus they can never connect these two
vertices. Their contribution to the rank drops by at most one,
from attaching both to attaching only one. The corresponding
lengths form a proper sublist of the group since no fixed
vertex occurs. Hence there was at least one unit of surplus
rank if a drop occurs.

Take the remaining components, each fixed as a set, together
with the remaining attachments. A component that can attach
still does, with a possible loss of just one in total if
$`a^+,a^-`$ cease to be connected. A nonempty proper sublist
again has at least one unit of surplus rank. For the full group
$G$ stays connected on deleting its pair vertex, and a fixed
vertex remains. Thus the two copies away from $`a^+,a^-`$
form one connected graph, and by assumption both vertices
attach. This proves Rado's rank inequalities.

To get the leaf, if $x$ is in a pair vertex at its first
group, assign just the prescribed incident length to its side.
There is at least one other length there, to put on the
other side. Otherwise the central edge already gives degree
one. In each later group meeting the contracted vertex of $x$,
it is fixed. If $f\ge2$, prescribe options missing $x$.
At least one option always misses it since the length is
noncentral and $`x\ne\rho x`$.

For $f=1$ we have just a synchronized pair. Its two right
edges have the same end on the new pair and **different**
actual ends $u,v$ in the fixed vertex. The possible
attachments to that vertex are

```math
 (u,\rho v)\quad\text{or}\quad (v,\rho u).
```

One of these pairs misses $x$. This proves the leaf theorem.

Consequently from an arbitrary graceful tree we can reach
a leaf at **any prescribed nonmiddle label**, using the
three types of moves of the
[extreme leaf theorem](#reaching-an-extreme-leaf-by-paired-reflections).
Use the same walk to a stationary family and release the pin
in its final step of reconfiguration. The cost is still
$`O(N^4)`$.

### The second-longest edge is free

In a stationary family with $`N\ge2`$, the length $N-1$
forms a group by itself. In particular we can reflect it at
**every** member. Indeed the right option is $`\{1,N\}`$.
If 1 still belongs to a vertex pair at this step, all its
incident right options use 1 by the structure theorem.
But a right edge from 1 must go to $N$, so there can only be
one, impossible. Thus the two ends are already fixed, giving
a group of size one.

For $`N\ge3`$ this forces a central edge besides the longest.
Otherwise the only initial fixed vertices are the root and,
for even $N$, the middle label. Before the group of $N-1$
the vertices of 1 and $N$ cannot have merged. To make 1 fixed
separately would require a first group with only the middle
label fixed and at least one vertex pair. This would have
to be a synchronized pair with two distinct attachments at
the middle label, impossible.

The singleton $N-1$ already uses one unit in the count
$`\sum(f-1)=s`$. Thus if $s=1$ the entire family is minimal.
All other groups are synchronized pairs.

There is also a restriction on every right option $xy$ where
$x$ is still in a pair vertex at its step. If $`x>N/2`$, we
must have $`N-x<y<x`$. Indeed for $`y>x`$, make $x$ a leaf
on this edge. Its other neighbor at the same length is
$2x-y$, giving a strictly deeper slide. When both ends are
in pair vertices they therefore lie strictly on opposite
sides of the middle.

## Terminal classes larger than a cube

**Examples.** *At $N=56$ there is a stationary family with two
terminal classes, both with $a=3$. For every $`r\ge1`$ there is a
stationary family at $N=96r-1$ with*

```math
 2^r\ \text{terminal classes, each of size }3^r 2^s,
 \qquad s=46r-1.
```

*The family has $`(3/2)^r`$ times the minimum size. All its
trees can reach the star by ordinary slides.*

Thus the [reflection gap](#excluding-two-bottom-trees) is sharp
and there is no absolute bound on the factor $a$.

### A block of 96 labels

First take $N=95$. For $`-19\le i\le28`$ write

```math
 L_i=19+i,\qquad R_i=95-L_i.
```

Use a pair $`(i,j)`$, $`i\le j`$, to specify the options
$`L_iR_j,L_jR_i`$. Their length is $`57-i-j`$. The strictly
deeper positions are just $`L_tR_{i+j-t}`$ with $`i<t<j`$.

Take the central pairs $`(i,i)`$ except at $0,19$. Contracting
them lets us write just the index for each of these 46 fixed
vertices. Keep both labels at each of the two exceptions.

Use the following two paths on fixed vertices. Each link
specifies one pair, in increasing order.

```math
 A:\ 1,6,9,18 \qquad B:\ 3,8,15,16.
```

Also take all adjacent links within each of the intervals

```math
 [-19,-8],\quad [-7,-5],\quad [-4,-3],\quad [21,22],\quad [23,28].
```

Add the five pairs

```math
 (-8,3),\quad(-6,6),\quad(-3,8),\quad(8,21),\quad(18,23)
```

and the following pendant links.

```text
(-19,4)  (-16,7)  (-14,11)  (-6,5)  (-3,12)  (-2,15)  (-1,18)
 (1,20)   (2,23)   (10,23) (14,24)  (13,26)  (17,28)
```

These are two trees, still called $A,B$, with all 44 choices
free. Finally use the following five pairs in this order.

```math
 (0,1),\quad(0,3),\quad(18,19),\quad(16,19),\quad(0,19).
```

The sums $i+j$ run through $`[-38,56]`$ once each. In particular
we have precisely the required lengths. The two paths and
five last pairs account for all sums congruent to 3 modulo 4
from 3 to 35, together with 1 and 37.

### The five choices

Contract $A$ and $B$. Write $0$ for the first option of a
pair and $1$ for the second. Each option of the fifth pair
joins one of the two labels at 0 to one of the two at 19.
Each of these four vertices has a choice of attachments
to $A$ and $B$ through the first four pairs. This gives the
[case with two pairs and two fixed vertices](#two-kinds-of-larger-group).
Indeed every proper nonempty subset of these five pairs has
rank greater than its size, as one checks on the six vertices.

Testing connectivity on the six vertices gives the following
complete list of trees, together with their bitwise complements.

```text
00011  10001  10011  10010  10110  11010
```

The two middle strings are adjacent and the two strings at
each end attach to the nearer middle string. There are no
other individual reflections on these five bits. This gives
two classes of $`6\cdot2^{44}`$ each, with $s=45$.

### Why every inward slide fails

The indices from 1 to 18 belong to the two trees in the order

```text
AABBAABBAABBAABBAA
```

This palindrome makes every strictly deeper pair for $`(0,19)`$
a loop after contracting $A,B$. The same check at either end
works for the four remaining special pairs. This is the reason
for using the pattern above.

For the six path links we need a finer check. Delete all
the path links from $A,B$. The indices from 1 to 18 now
belong to the trees of the following path vertices in order.

```text
1 18 3 3 6 6 3 8 9 18 3 8 18 18 15 16 18 18
```

For every path link $`(i,j)`$, the two entries at $t,i+j-t$
with $`i<t<j`$ are still connected by the paths with that
one link removed. For example inside $`(8,15)`$ the three
pairs of entries are $`(9,18),(18,18),(3,8)`$.

An adjacent link has no inward position, and for a pendant
link no inward position meets the leaf. For four of the
remaining five links, namely

```math
 (-8,3),\quad(-3,8),\quad(8,21),\quad(18,23),
```

the branch cut off the paths misses the open interval of
indices between the ends. For $`(-6,6)`$ this branch meets
the open interval precisely in $`-5,5`$, paired with each other.
This proves stationarity throughout the full family.

### Joining the blocks

For $N=96r-1$ use $r$ blocks, replacing $`L_i`$ by
$`48b+19+i`$ and $`R_i`$ by $`N-L_i`$ in block
$`0\le b<r`$. The offsets $`h=N-d`$ of the lengths $d$
of a block are $`96b,\ldots,96b+94`$. Fill each gap by
linking the last index of one block to the first of the next
using either orientation. These are adjacent links. They
give a path on the blocks and have no inward positions.

Every block must give a tree, and all choices multiply.
No inward position for an edge of a block leaves that block.
Thus stationarity persists. We have $46r$ central edges and

```math
 (6\cdot2^{44})^r 2^{r-1}=3^r 2^{46r-1}
```

trees per class, proving the counts.

### Ordinary slides to the star

Here is a short check that these classes all lie in the star
component. Work first on one block with $N=95$, using local
offsets $`h=95-d`$. Start with `00011` and take the first option
on all free pairs. Set the lower endpoint of offset 33 to 1.
Then in the following order set the lower endpoint of each
listed offset $h$ to $`\lfloor h/2\rfloor`$.

```text
45 41 77 23 53 29 59 35 55 65 43 33 51
63 76 61 38 47 37 49 57 79 67 71 73 83
```

Each change leaves a tree, and the result has maximum depth
at every length. All these edges still go from the first
half to the second half of the labels, so the same slides
work in any block. Use the reflected sequence for the other
class. We have reached $`W_1`$ of the
[band theorem](midpoint-bands.md#a-band-of-edge-midpoints).

The [checker](../../scripts/graceful-sliding/check_blocks.py)
verifies every slide and the tests for all 32 bit strings.
It also gives the smaller example at $N=56$. To specify
that family use first positions $`\lfloor h/2\rfloor`$
except at the following offsets, with second positions given
by reflection.

```text
 h   7  9 10 13 15 17 19 21 23 25 27 29
 p   0  3  0  5  4  6  1  8  4 11  2  5
 h  31 33 35 37 39 43 45 48 49 51 53 55
 p   3 13  9 14 13 16 21 21 15 12 17 22
```

The five special offsets in bit order are $`11,13,47,45,29`$.
Here $s=26$ and we have 25 free choices. As before, contract
the central edges to test the 32 strings and all their
inward positions. The free choices have the same ends in the
contraction in either orientation, so these tests suffice.

```sh
uv run scripts/graceful-sliding/check_blocks.py
```

[ref]: references.md
