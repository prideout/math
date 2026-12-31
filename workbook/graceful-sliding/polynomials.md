# Signed counts and polynomial tests

- [Overview](#overview)
- [Signed counts in adjacent boxes](#signed-counts-in-adjacent-boxes)
- [Detecting the first obstruction](#detecting-the-first-obstruction)
- [Changing one coefficient of a geometric
  sum](#changing-one-coefficient-of-a-geometric-sum)
- [Testing with ordinary roots of unity](#testing-with-ordinary-roots-of-unity)
- [Paths in the coefficient formula](#paths-in-the-coefficient-formula)
- [Pairing trees within a component](#pairing-trees-within-a-component)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

A [polynomial approach](#signed-counts-in-adjacent-boxes) gives a signed count
of $`N!`$ by the Combinatorial Nullstellensatz. On a box with two adjacent
choices for each length below $`N`$, the signed count is the same in every
layer after alternating signs. In a first counterexample even the [parity by
layer](#an-equivalent-parity-test) must fail for some box when counting only
trees in one slide component. At any order [two layers per
stage](#detecting-the-first-obstruction) suffice to detect the first prefix
with completions both in and outside a component. At that stage all layer
polynomials are linearly independent, even modulo 2. For one split prefix we
get [algebraic independence](#an-irreducible-determinant) after homogenizing.
The proof uses a recurrence on the contracted word to show the unweighted
determinant is absolutely irreducible.

A [finite test](#changing-one-coefficient-of-a-geometric-sum) uses the
reciprocal roots obtained by changing just one coefficient of $`[N]`$ from 1
to $`6/5`$. Allowing slides of the longer edges gives a test using only
[ordinary roots of unity](#testing-with-ordinary-roots-of-unity). In fact the
first split is the earliest possible [position of
1](#the-position-of-1-in-a-permutation) in a permutation of the roots giving a
nonzero signed sum. For a [Boolean
encoding](#paths-in-the-coefficient-formula), this position is one more than
the loss in weighted degree. The missing variables in a leading monomial form
an increasing path. One can also [test just the unit
cut](#testing-just-the-unit-cut) using the indicator polynomial of its side
missing the extremes.

A different [signed count](#pairing-trees-within-a-component) works within
each component. It pairs opposite signs by actual slides, with one survivor in
each of $`2^{N-1}`$ classes. Every survivor reaches a double star.

**Builds on** the [projection theorem](projection.md#the-longest-free-edge),
the [first
obstruction](first-obstruction.md#a-sublinear-bound-on-the-first-obstruction),
[token maps](staircases.md#token-maps) and [double
stars](near-stars.md#double-stars).

## Signed counts in adjacent boxes

There is a polynomial test for a first counterexample. Its easiest
specialization counts trees with signs. The full test compares the
numbers of trees of each sign **in one component**, even when the
slides joining them leave the box.

Orient each edge from its smaller endpoint to its larger one. Write
$`D_N(p)`$ for the determinant with rows indexed by lengths and columns
by $`1,\ldots,N`$. Row $`d`$ has a $`+1`$ at $`p_d+d`$ and a $`-1`$
at $`p_d`$ if positive. This is zero off the trees, and on a tree it
is $`\pm1`$ by leaf removal. In particular the star at 0 has sign
$`+1`$.

### A coefficient of a Vandermonde determinant

**Signed count.** *Put $`a_d=N-d`$ and $`|p|=\sum_d p_d`$. Then*

```math
 \sum_{T\text{ a tree in }\mathcal S_N}
 D_N(p)(-1)^{|p|}\prod_{d=1}^N\binom{a_d}{p_d}=N!.
```

Apply the coefficient formula of the Combinatorial Nullstellensatz
[[17, Theorem 3.3]][ref] to

```math
 P(X)=\det\big((X_d+d)^j-X_d^j\big)_{d,j=1}^N .
```

Its degree is at most $`M=\sum_d a_d`$. On the grid
$`\prod_d[0,a_d]`$ the matrix is the incidence matrix above times
$`(i^j)_{i,j=1}^N`$. Thus $`P(p)=D_N(p)\prod_{j=1}^N j!`$.
Taking the top degree in each column gives

```math
 (N!)^2\prod_{i<j}(X_j-X_i).
```

The coefficient of $`\prod_d X_d^{a_d}`$ is therefore
$`(-1)^M(N!)^2`$. Interpolation gives the same coefficient as

```math
 \sum_p P(p)
 \prod_{d=1}^N\frac{(-1)^{a_d-p_d}}{p_d!(a_d-p_d)!}.
```

Equating them proves the count.

### Shifting a subset of the edges

Take **any** position vector $`s`$ for $`[0,N-1]`$, including one
that gives a cycle. A corner of its box on $`[0,N]`$ is obtained by
adding $`\{0,N\}`$ and shifting a subset $`B\subseteq[1,N-1]`$ of the
edges one step to the right. Write $`s+B`$ for this position vector,
including the last position 0. Put $`[j]_z=1+z+\cdots+z^{j-1}`$.

**Box identity.** *For every $`s`$,*

```math
 \sum_B D_N(s+B)(-z)^{|B|}=D_{N-1}(s)[N]_z .
```

In particular, if $`s`$ gives a tree, **every** layer of its box has
an odd number of trees. A cyclic $`s`$ gives even counts throughout.

Expand on the last row of the determinant. This identifies
$`0,N`$ and leaves the incidence vectors on the $`N`$ labels
$`0,\ldots,N-1`$, expressed by omitting coordinate 0 in the space
of vectors with coordinate sum zero. Let $`R`$ rotate the labels by
one modulo $`N`$. Shifting a row replaces its vector $`v`$ by $`Rv`$.
By multilinearity the left side is the determinant after applying
$`I-zR`$ to every row. On the full coordinate space this operator
has determinant $`1-z^N`$, and on the quotient by the space of
coordinate sum zero it acts by $`1-z`$. This gives the identity.

### Recovering every corner

For any array $`f`$ on the full position grid define

```math
 G_s(f;z)=\sum_B f(s+B)(-z)^{|B|}.
```

**Interpolation lemma.** *All the polynomials $`G_s(f;z)`$ together
determine $`f`$. This holds over any field.*

Regard $`f`$ as a linear functional on polynomials in
$`x_1,\ldots,x_{N-1}`$ of individual degrees at most $`N-d`$ in
$`x_d`$, by setting $`f(x^p)=f(p)`$. Then $`G_s(f;z)`$ is its
value on

```math
 x^s\prod_{d<N}(1-zx_d).
```

Choose $`N`$ distinct nonzero scalars $`t_1,\ldots,t_N`$, extending
the field if necessary. For each permutation $`\pi`$ form

```math
 H_\pi(x)=\prod_{d<j\le N}(1-t_{\pi(j)}x_d).
```

These $`N!`$ polynomials form a basis. Indeed at
$`x_d=1/t_{\sigma(d)}`$ only $`H_\sigma`$ survives. At the first
difference $`d`$ between $`\pi,\sigma`$, the value $`\sigma(d)`$
must occur later in $`\pi`$, giving a zero factor. Each $`H_\pi`$
is a linear combination of the displayed test polynomials with
$`z=t_{\pi(N)}`$, by taking out the factors for $`j=N`$. This
proves the lemma.

Keeping the parameters formal gives a refinement of the signed count.
Let $`e_k`$ be the elementary symmetric polynomial of degree $`k`$,
with $`e_0=1`$. Iterating the box identity from $`N`$ down to 1 gives

```math
 \sum_p D_N(p)(-1)^{|p|}
 \prod_{d<N} e_{p_d}(z_{d+1},\ldots,z_N)
 =\prod_{j=2}^N [j]_{z_j}.
```

Indeed choosing $`z_N`$ in some of the factors on the left marks the
subset of shifted edges. The products on the left are the standard
elementary monomials in reversed variable order [[18, Propositions
3.3–3.4]][ref]. The basis argument above also proves their independence.
At all ones we recover the factorial. More generally, prescribe any
$`k_j\in[0,j-1]`$ for each $`j`$. Start with the edge of length 1.
At stage $`j`$ shift exactly $`k_j`$ of the earlier edges and insert
$`\{0,j\}`$. There are an odd number of histories ending in a tree,
counting even those that pass through cycles.

### An equivalent parity test

Suppose $`\mathcal S_{N-1}`$ is connected. Then the following are
equivalent.

1. $`\mathcal S_N`$ is connected.
2. For each component $`C`$ and each $`s`$, the polynomial
   $`G_s(D_N 1_C;z)`$ is divisible by $`[N]_z`$ over the rationals.
3. In each box the parity of the number of trees belonging to $`C`$
   is independent of the layer, for every component $`C`$.

The box identity gives the second statement from the first. Since the
degree is at most $`N-1`$, divisibility says all coefficients agree,
giving the third. For the converse take a component $`C`$ missing the
star at 0. Its count in layer zero is always zero, since there $`N`$
is a leaf and the smaller tree can reach the star. Thus the third
statement gives $`G_s(1_C;z)=0`$ over $`\mathbb F_2`$ for every
$`s`$. The interpolation lemma makes $`C`$ empty.

Over the rationals it even suffices to show vanishing at any $`N-2`$
distinct nontrivial $`N`$th roots of unity for each such $`C`$.
The constant term and the coefficient of $`z^{N-1}`$ both vanish,
since the two [extreme leaf families](staircases.md#token-maps) are joined.
The additional roots then force the whole polynomial to vanish.

**Why the box alone does not suffice.** At $`N=5`$ take
$`s=(0,2,0,0)`$. Encode $`B`$ by $`\sum_{d\in B}2^{d-1}`$.
The tree corners split under slides inside the box into two paths

```math
 0\longleftrightarrow1\longleftrightarrow9,\qquad
 7\longleftrightarrow15.
```

Their separate polynomials are $`-1-z-z^2`$ and $`-z^3-z^4`$.
The proof sought would have to account for connections outside
the box. Even knowing the parity after summing over all components
does not give that information.

## Detecting the first obstruction

It suffices to compare **two** layers at a time, even just
their parities. No connectivity assumption at smaller orders
is needed. The variables for all later stages stay indeterminate.

Assign a weight in a field to each slide component. Let $`c(p)`$
be the weight of the component of a tree, and put

```math
 H(z)=\sum_{p\text{ a tree}} c(p)D_N(p)(-1)^{|p|}
                  \prod_{d<N} e_{p_d}(z_{d+1},\ldots,z_N).
```

At stage $`j\in[2,N]`$ put $`z_2=\cdots=z_{j-1}=0`$ and
$`z_j=z`$, obtaining $`F_j(z)`$. Write $`L_{j,k}`$ for its
coefficient of $`z^k`$, a polynomial in $`z_{j+1},\ldots,z_N`$.
In the [history interpretation](#recovering-every-corner) there
are no shifts before stage $`j`$ and exactly $`k`$ shifts at
that stage.

**Detection theorem.** *Let $`m`$ be least such that some fixed
positions for all lengths above $`m`$ leave completions of two
different weights. Take $`m=\infty`$ for constant weights.*

- *For $`j<m`$ all $`j`$ layer polynomials $`L_{j,k}`$ are equal.*
- *For finite $`m`$ the $`m`$ layer polynomials at that stage
  are linearly independent, even together with the common layer
  polynomial $`\prod_{\ell>m}[\ell]_{z_\ell}`$ for weight 1.*

Thus the first unequal pair can always be taken to be layers
0 and 1. With a single component marked over $`\mathbb F_2`$
this asks only whether the counts have equal parity at every
choice of later layer sizes. Over the complex numbers it also
suffices to test $`F_j(\zeta_j)=0`$ for **one** nontrivial
$`j`$th root of unity at each stage, or $`F_j(1)=j F_j(0)`$,
comparing layer zero to the average. Each test by itself finds
the same first failure.

For connectivity, test components missing the star. The [bound on the first
obstruction](first-obstruction.md#a-sublinear-bound-on-the-first-obstruction)
shows that it suffices to do this at the first $`O(\sqrt N)`$ stages. A single
stage can still have many choices of later layer sizes.

### Isolating a prefix

Work at a stage $`m`$ up to and including the first minimum.
Fix a prefix $`P`$ of positions for lengths $`d>m`$. We need
only consider forests. For every position $`i`$ of length $`m`$
with a completion, **all** its completions have the same weight
$`c_i`$. This is by minimality, or by the unit slides if $`m=2`$.
Put $`c_i=0`$ for positions without a completion.

Write $`t=N-m`$ and

```math
 Q(X)=\prod_{\ell>m}(1-z_\ell X)=\sum_{i=0}^t q_i X^i.
```

After removing from the summand in $`H`$ the signed elementary
factors for $`d>m`$, the sum for $`P`$ is symmetric in the
$`t`$ later variables. A linear relation on layers, including
the one for constant weights, must hold **separately** for
these sums. Indeed the removed products for all position vectors
of the longer lengths are linearly independent over the field
of symmetric rational functions in these variables. Evaluating
them at all permutations of the later variables gives the
invertible coefficient matrix of the
[interpolation lemma](#recovering-every-corner) with $`t`$
in place of $`N`$.

We may treat all $`q_i`$ as independent. The elementary symmetric
polynomials $`q_1,\ldots,q_t`$ with their signs are algebraically
independent. The sums below are homogeneous of degree $`m`$ in
the $`q_i`$, so an identity for $`q_0=1`$ holds identically.

### The matrix of short edges

Use the word $`a_0\ldots a_N`$ of the contracted prefix. Write
$`v_a`$ for the coordinate vector of symbol $`a`$ with one fixed
coordinate omitted. Put

```math
 w_h=v_{a_{h+1}}-v_{a_h},\qquad
 K_j=\sum_{i=0}^t q_i w_{i+j}\quad(0\le j<m),\qquad
 b=\sum_{i=0}^t q_i c_i \sum_{j=0}^{m-1}w_{i+j}.
```

Use the $`K_j`$ as columns of $`K`$. Up to one sign depending on
$`P`$ the sum for the prefix is

```math
 \det(K_0-zK_1,\ldots,K_{m-2}-zK_{m-1},b)
 =\sum_{j=0}^{m-1} z^{m-1-j}\det K[j\gets b].
```

Here $`K[j\gets b]`$ replaces column $`j`$ by $`b`$. To see this,
contract the prefix forest in the incidence determinant, now
written with edges as columns. This costs just a fixed sign by
eliminating its edges one at a time. For $`d<m`$ the weights
of its positions are the coefficients of $`(1-zX)Q(X)`$.
Its weighted column is the sum of $`K_j-zK_{j+1}`$ for
$`0\le j<d`$. Take successive differences of these columns.
The final column is $`b`$, since for each length-$`m`$ position
we can sum over all shorter positions, with cycles contributing
zero. Expanding gives the formula.

If all completions of $`P`$ have one value $`c`$, then
$`b=c\sum_j K_j`$ since a position without completions is a
loop. We get $`c[m]_z\det K`$, up to sign, which gives identical
layers. This deals with all stages before the first failure.

### Colors in the word

Take a prefix at the first failure with at least two weights.
By the [projection theorem](projection.md#the-longest-free-edge) the
length-$`m`$ edges on its symbols are connected and the
weights are constant on blocks of the graph of **all** lengths
up to $`m`$. Each block contains an edge of length $`m`$, as
is seen using a spanning tree of these edges. Color the blocks
by their weights.

The incidence spans of the colors form a direct sum. Indeed
expand in the spanning tree basis using monochromatic paths.
Choose coordinates respecting this splitting. Each nonzero
$`w_h`$ has one color. Every window of $`m`$ consecutive steps
uses just one color whenever there is a nonzero step, since the
symbols in it form a clique. In particular

- steps of different colors have indices at distance at least $`m`$,
- different colors of rows of $`K`$ use disjoint sets of $`q_i`$, and
- in each row $`b`$ is the row sum of $`K`$ times its color.

For the last claim, even when a window has equal end symbols
its contribution to both sides is zero.

### An irreducible determinant

We prove a stronger local statement. Write

```math
 M=\det K,\qquad F_j=\det K[j\gets b]\quad(0\le j<m).
```

**Prefix theorem.** *For any one prefix as above with at least
two weights, $`M`$ is absolutely irreducible. The $`m+1`$
polynomials $`M,F_0,\ldots,F_{m-1}`$ in $`q_0,\ldots,q_t`$
are algebraically independent over the ground field.*

We have homogenized by keeping $`q_0`$ free. On setting
$`q_0=1`$, the $`m`$ ratios $`F_j/M`$ are still algebraically
independent, by homogeneity. The assertion about the full
sum over prefixes will only need linear independence.

Work over an algebraic closure. Use $`n=t+1`$ parameters $`q_i`$.
For a nonzero column $`u`$ of size $`m`$, let $`a,b'`$ be
the numbers of initial and final zeros of $`u`$, respectively.
Let $`r`$ count the symbols absent from $`[a,N-b']`$.

**Rank formula.** *The linear map $`q\mapsto K(q)u`$ has rank
$`m-r`$. If $`a+b'>0`$, then $`r\le a+b'-1`$.*

Indeed a linear functional on incidence vectors is given by a
function $`f`$ on symbols, up to adding a constant. Put
$`s_h=f(a_{h+1})-f(a_h)`$. The functional kills the image exactly
when

```math
 \sum_{j=a}^{m-1-b'} u_j s_{i+j}=0\qquad(0\le i\le t).
```

There are $`m-1`$ consecutive zero steps between two successive
nonzero steps of different colors, possibly with further zeros.
Clipping the ends of the step word by $`a,b'`$ leaves a run of
at least $`m-1-a-b'`$ zeros. The recurrence has this order
and both end coefficients are nonzero. Propagating in both
directions gives zero throughout the clipped word, also immediate
for order zero. Thus $`f`$ is constant on the symbols of
$`[a,N-b']`$, giving exactly $`r`$ dimensions of freedom.
For the inequality, the two extremes carry the same symbol.
If just one is clipped, its symbol still occurs. If both are
clipped, they account for at most one missing symbol.

**The singular matrices.** Normalize the first nonzero entry of
$`u`$ to 1. For $`K(q)u=0`$ the total number of algebraically
independent parameters in $`q,u`$ is at most

```math
 (m-1-a-b')+(n-m+r)=n-1-a-b'+r.
```

Indeed the first term bounds the number for $`u`$, and over
the field generated by its entries the rank formula leaves at
most the second number free in $`q`$. In particular $`M`$
is nonzero, by taking all $`n`$ parameters independent.

Take any irreducible factor $`p`$ of $`M`$. Use a generic zero
of $`p`$, meaning the coordinate classes in the fraction field of
the polynomial ring modulo $`p`$. Their transcendence degree
is $`n-1`$, since all but one variable can be chosen freely by
leaving out a variable occurring in $`p`$. The bound forces
**every** kernel vector to have nonzero first and last entries
unless it is zero. Hence the kernel is a line. Its generator
with $`u_0=1`$ has $`m-1`$ algebraically independent remaining
entries, again by the bound.

In particular the relation ideal of $`q`$ is independent of
the factor chosen. Indeed with this generic $`u`$, use a fixed
nonzero maximal minor of the map $`q\mapsto K(q)u`$ to solve
for $`m`$ of the $`q_i`$. The remaining $`n-m`$ entries must
be algebraically independent over the field of $`u`$. These
same rational formulas in independent parameters therefore give
the generic zero for every factor. Its relation ideal is $`(p)`$,
so all factors are associates.

Finally $`M`$ has a nonzero derivative there. The adjugate at
a matrix of rank $`m-1`$ has the form $`u v^T`$ for a nonzero
left kernel vector $`v`$. The derivative in direction $`q'`$
is $`v^T K(q')u`$, nonzero for some $`q'`$ by the rank
formula. Thus the factor has multiplicity one.

### Independence on the singular matrices

There is no constant column $`x`$ satisfying $`Kx=b`$ identically.
For a color $`c`$ let $`d_c`$ be the number of rows of that
color. If $`x\ne c\mathbf 1`$, the image of

```math
 q\longmapsto K(q)(x-c\mathbf 1)
```

vanishes on all $`d_c`$ rows. The rank formula requires at least
$`d_c+1`$ entries of $`x`$ equal to $`c`$ at the two ends
combined. If $`x`$ is constant with all entries $`c`$, apply
the same argument to a different color. Otherwise sum the
requirements over the colors. The disjoint end runs would
need more than $`m`$ entries.

Put $`F=(F_j)_j`$. At the generic zero of $`M`$, we have

```math
 F=(\mathrm{adj}\,K)b=u(v^Tb)\ne 0.
```

Indeed vanishing would make each $`F_j`$ divisible by $`M`$.
Both have degree $`m`$ when nonzero, so $`F/M`$ would be
constant, contrary to $`K F=M b`$ and the preceding paragraph.

Thus on $`M=0`$ we realize the generic direction $`u`$ with
the weighted layers. No nonzero homogeneous polynomial in
$`F`$ alone vanishes there, since the last $`m-1`$ coordinates
of $`u`$ are algebraically independent and $`u_0=1`$.
In any polynomial relation among $`M,F_0,\ldots,F_{m-1}`$
take a nonzero homogeneous part, possible since all have the
same positive degree. Divide out the largest common power
of the variable for $`M`$. Setting $`M=0`$ would now give
just such a forbidden relation. This proves the prefix theorem.

In particular there is no linear relation even after setting
$`q_0=1`$. Isolation of the prefix proves the detection theorem.

### A sparse test on the zero set

For a fixed split prefix one can test the weighted layers at
points where the unweighted layers all vanish. This works over
a finite field of size greater than $`m^2+m+1`$, passing to an
extension if necessary. The field size depends only on $`m`$.

**Grid test.** *For every nonzero row $`\lambda`$ of length
$`m`$ there is a choice of $`q`$ with*

```math
 q_0=1,\qquad M(q)=0,\qquad \lambda F(q)\ne0,
 \qquad |\{i:q_i\ne0\}|\le 2m+1 .
```

*In particular the possible vectors $`F(q)`$ at these sparse
zeros span the entire space.*

Use the generic $`u`$ with $`u_0=1`$ from the preceding proof.
Solve $`K(q)u=0`$ for $`m`$ coordinates using a nonzero minor
$`\Delta`$ of size $`m`$. Clear this denominator in **all**
coordinates, obtaining a vector $`Q`$. Its entries are linear
in the free parameters and have degree at most $`m`$ in $`u`$,
by Cramer's rule. The polynomial

```math
 (\lambda u)\, Q_0\, F_0(Q)
```

is nonzero. Indeed all three factors are nonzero at the generic
point. For the middle one use irreducibility of $`M`$ and
$`m>1`$, so that $`M`$ cannot divide the coordinate $`q_0`$.

Keep just the free parameters occurring in a nonzero monomial
and set the others to zero. This keeps at most $`m+1`$ free
parameters and hence at most $`2m+1`$ coordinates of $`Q`$.
The polynomial has degree at most $`m^2+m+1`$ in $`u`$ and at
most $`m+1`$ in the free parameters. By the grid form of the
Combinatorial Nullstellensatz [[17]][ref] it is nonzero at
some choice in the field. Indeed one may use arbitrary lists
larger than those degree bounds in the respective variables.

We still have $`K(Q)u=0`$ by a polynomial identity. The
nonzero minor $`F_0(Q)`$ gives rank at least $`m-1`$ for
$`K(Q)`$, hence exactly $`m-1`$. Thus $`F(Q)=F_0(Q)u`$.
Rescale $`Q`$ by its first entry to finish.

This gives another sufficient target for connectivity. For
each slide component, at each possible first split and for
each prefix there, it suffices to prove that a fixed difference
of two weighted layers vanishes on the sparse zeros above.
This is a statement about cancellation **within** the component.
The unweighted identity alone gives no such cancellation.

### Binary substitution can hide a difference

Take $`N=12,m=4`$ and fix positions
$`(0,0,0,4,0,2,1,0)`$ for lengths 5 through 12.
The word of least labels in the trees is

```math
 (0,0,0,3,0,0,0,0,8,0,10,11,0).
```

Within this prefix mark just the completions in which length 4
attaches 3. These form a union of components with the prefix
fixed, since the contacts of 3 are in a separate block. We are
not assuming separation under unrestricted slides.

In the sum for this one prefix the difference of layers 0 and 1
over $`\mathbb F_2`$ is

```math
 q_3 q_7 q_8(q_7+q_8).
```

This nonzero polynomial vanishes for every binary substitution.
One must keep the variables formal or use a large enough field.

## Changing one coefficient of a geometric sum

There is a finite test using roots of very particular polynomials.
We can keep the unweighted determinant zero throughout. We only
need one of the $`m-1`$ equalities inside a run of $`m`$ identical
symbols, though the proof does not specify which one.

Use the [notation of the detection theorem](#detecting-the-first-obstruction)
with binary weights 0 and 1 over $`\mathbb Q`$, and a split prefix
at the first failure $`m`$. Write $`t=N-m`$ and choose $`g`$ with

```math
 a_g=a_{g+1}=\cdots=a_{g+m-1},\qquad 1\le g\le t.
```

For example take the gap between consecutive nonzero steps of
different colors. For $`g\le j\le g+m-2`$ put

```math
 V_j(T)=[N]_T+\tfrac15 T^j .
```

**One-coefficient test.** *For at least one such $`j`$ there
is a factorization $`V_j=UQ`$ over $`\mathbb C`$ with constant
terms 1 and $`\deg U=m-1,\ \deg Q=t`$ such that*

```math
 M(Q)=0,\qquad
 \sum_{i=0}^{m-1} F_i(Q)T^i=\alpha U(T),\qquad \alpha\ne0 .
```

Here $`M=\det K`$ and $`F_i=\det K[i\gets b]`$ use the
coefficients of $`Q`$. In fact $`M(Q)=0`$ for **every**
factorization of these degrees. Indeed, for the coefficient
vector $`u`$ of $`U`$ we have

```math
 K(Q)u=\sum_{h=0}^{N-1} [T^h]V_j(T)\,w_h
       =\sum_h w_h+\tfrac15 w_j=0.
```

The last equality uses $`a_0=a_N`$ and the chosen run.

This gives a test on the **whole component**. Take
$`\zeta_m=\exp(2\pi i/m)`$. At stage $`m`$, set $`z_m=\zeta_m`$,
all earlier variables to 0, and take the $`t`$ later variables
from the reciprocal roots of $`V_j`$ without replacement. Some
ordering gives a nonzero weighted sum, while the sum over all
trees vanishes. Indeed the contribution before the long factors
for the given prefix is, up to sign,

```math
 \alpha\zeta_m^{m-1}U(1/\zeta_m)\ne0 .
```

The absolute value of $`[N]_{1/\zeta_m}`$ is either zero or at
least 1 by the sine formula. So $`1/\zeta_m`$ is not a root of
$`V_j`$. The [interpolation lemma](#recovering-every-corner)
isolates this contribution by permuting just the reciprocal
roots belonging to $`Q`$. The unweighted sum vanishes by its
product formula. Thus it suffices for connectivity to prove
vanishing within a component at these specializations, testing
all possible stages and indices.

The roots are simple. Otherwise by reciprocation we have a
multiple root $`x`$ of modulus at most 1 for a polynomial of
the same form with some exponent $`1\le j\le N-2`$. Multiplying
by $`1-x`$ gives $`|x|^N\ge3/5`$, whereas differentiation gives
$`N|x|^{N-1}\le(2j+1)/5`$. This is impossible.

### Interpolation at the reciprocal roots

Choose coordinates using a spanning tree of the length-$`m`$
graph rooted at $`a_g`$, orienting its edges away from the
root. Then $`v_a`$ is the indicator of the path to $`a`$.
Let $`C`$ be the diagonal projection onto the coordinates of
color 1. Use the vector of Laurent polynomials

```math
 G(X)=\sum_{i=1}^{g-1}v_{a_i} X^{i-1}
        +\sum_{i=g+m}^{N}v_{a_i} X^{i-1-N}.
```

Its $`m`$ entries have coefficients 0 and 1 and are linearly
independent over every field. Indeed the coefficients include
the path vectors of all nonroot symbols, a triangular basis.
The steps before the gap have exponents $`h`$, those after
the gap have exponents $`h-N`$, in

```math
 (1-X)G(X)=\sum_{h<g} w_h X^h+
             \sum_{h\ge g+m-1} w_h X^{h-N}.
```

Use any of the $`V_j`$, or $`[N]`$ itself. Write $`\Omega`$ for
its reciprocal roots. For a subset $`S\subset\Omega`$ of size
$`m-1`$ take $`U(T)=\prod_{x\in S}(1-xT)`$. Put

```math
 D_x=\prod_{y\in S\setminus\{x\}}(x-y),\qquad
 \beta_x=\frac{x^{m-1}}{(x-1)D_x},\qquad
 \gamma=1/U(1).
```

For $`i<g`$ read $`q_i`$ from the low end of the product
$`UQ`$, and for $`i\ge g`$ from the high end. This gives

```math
 q_i=\begin{cases}
 \gamma+\sum_{x\in S}\beta_x x^i & i<g, \\[3pt]
 \gamma+\sum_{x\in S}\beta_x x^{i-N} & i\ge g .
 \end{cases}
```

The first formula is partial fractions of $`1/((1-T)U(T))`$.
For the second, reverse the product and use
$`T^{m-1}U(1/T)`$ in place of $`U`$, taking coefficient
$`t-i`$. Only coefficients of $`UQ`$ outside the gap enter.
These formulas even give 0 for the padding indices
$`1-m\le i<0`$ and $`t<i\le N-1`$, respectively, by Lagrange
interpolation of powers of degree at most $`m-2`$ at the $`m`$
points $`S\cup\{1\}`$.

Thus in $`K_k=\sum_h q_{h-k}w_h`$ the constant term cancels and

```math
 K_k=\sum_{x\in S} \beta_x x^{-k}(1-x)G(x),\qquad
 b=C\sum_k K_k=-\sum_{x\in S}\frac{[m]_x C G(x)}{D_x}.
```

By the Vandermonde determinant the span of the $`K_k`$ is the
span of the $`G(x)`$ for $`x\in S`$. The test succeeds on this
subset precisely when the following $`m`$ vectors are independent.

```math
 G(x)\quad(x\in S),\qquad
 \sum_{x\in S}\frac{[m]_x C G(x)}{D_x}.
```

Indeed that gives rank $`m-1`$ and a nonzero vector of replaced
determinants in the kernel of $`K`$. Conversely dependence makes
all the replaced determinants zero.

### A linear test for failure

Write $`E(X)=[m]_X C G(X)`$. If the test fails on every
subset, there is a vector polynomial $`P`$ of degree at most
$`m-3`$ with

```math
 G(x)\wedge(E(x)-P(x))=0 \qquad (x\in\Omega).
```

The wedge here just lists the two-row minors. A negative degree
bound requires the zero polynomial.

Indeed, put $`r=t+1-g`$. The exponents in $`G`$ lie in
$`[-r,g-2]`$, of width $`t-1`$. Thus the values at the
$`N-1`$ points span, by independence of the entries. Use
$`m`$ of the values as a basis. In coordinate $`i`$ interpolate
$`E`$ at the $`m-1`$ basis points other than point $`i`$.
Failure on that subset says the coefficient of degree $`m-2`$
in the interpolant is zero. This gives coordinate $`i`$ of
$`P`$. We have the required dependence at every basis point.

At any other point $`x`$ use it with any $`m-2`$ basis points.
Subtracting $`P`$ does not affect the divided difference.
After the subtraction each basis point contributes a multiple
of its own vector. Hence the minor on the two unused coordinates
of $`G(x),E(x)-P(x)`$ vanishes. This proves the claim, including
when $`G(x)=0`$. Conversely such a polynomial ensures failure,
since either the first $`m-1`$ vectors are dependent or the
remaining vector belongs to their span.

The homogeneous map $`P\mapsto G\wedge P`$ is injective even
for $`\deg P\le m-2`$, over any field. Otherwise all $`m`$
entries of $`G`$ would be a common rational function times
polynomials in a space of dimension $`m-1`$.

### Comparing the different indices

Suppose all $`m-1`$ choices of $`j`$ fail. Put $`h=N-1-j`$,
which runs from $`r`$ to $`r+m-2`$. The linear test gives

```math
 G\wedge E-G\wedge P_h=([N]_X+\tfrac15 X^h)D_h
```

with Laurent polynomial vectors $`D_h`$, by simplicity of the
roots and reciprocation. All these identities may be taken over
$`\mathbb Q`$ by linear elimination. Write $`I=[-r,g+m-5]`$.
The exponents of $`G\wedge P_h`$ lie in $`I`$. The exponents
in $`D_h`$ lie in

```math
 [-2r,2g+m-5-(N-1)]=[-2r,g-3-r].
```

Consequently $`X^hD_h`$ is supported on $`I`$ too. Subtract
two identities. The product $`[N](D_h-D_{h'})`$ is supported
on $`I`$, of width less than $`N-1`$, so all $`D_h`$ coincide.

Call this vector $`D`$. Its coefficients are integers. Indeed
read the coefficients of $`[N]D`$ outside $`I`$ from the two
ends, using the integral coefficients of $`G\wedge E`$. This
determines all of $`D`$ since any undetermined part would give
a multiple of $`[N]`$ supported on $`I`$. Moreover if $`D`$ is
nonzero some entry has an extreme coefficient $`\pm1`$.
That entry of $`[N]D`$ extends beyond $`I`$ on at least one
side. On that side the extreme coefficient agrees with the
one from $`G\wedge E`$, a signed product of $`[m]`$ and two
indicator polynomials.

Multiply the identities by 5. The matrix of
$`P\mapsto G\wedge P`$ on the allowed coefficients has an
invertible maximal minor modulo 5 by injectivity. Solving with
that minor shows $`5P_h`$ has denominators prime to 5.
Reducing $`-5P_h`$ gives a vector $`R_h`$ over $`\mathbb F_5`$
with

```math
 G\wedge R_h=X^h D .
```

In particular $`R_{h+1}=X R_h`$, using injectivity through
degree $`m-2`$. All $`m-1`$ successive vectors have degree at
most $`m-3`$. They must be zero. Thus $`D`$ vanishes modulo 5,
which forces $`D=0`$ over the rationals by the extreme
coefficient observation.

### Excluding an identity of Laurent polynomials

We are left with $`G\wedge(E-P)=0`$ identically, so some
rational function $`H`$ satisfies

```math
 ([m]_X C-H I_m)G=P .
```

We show this is impossible. For a Laurent polynomial its
degree is its highest exponent. If both colors have an entry
of $`G`$ of degree at least $`-1`$, the two rational functions
$`H,[m]-H`$ both have degree at most $`m-2`$ at infinity.
Their sum rules this out.

Exchange colors if necessary so every entry of color 1 has
degree at most $`-2`$. Then $`[m]-H`$ vanishes at 0, so
$`H(0)=1`$. Every entry of color 0 must therefore be an
ordinary polynomial. Let the two colors have $`a,b`$ entries,
respectively, with $`a+b=m`$. Write $`H=L/B`$ in lowest terms
with $`B(0)=1`$ and put $`z=\deg B`$.

All $`a`$ entries of color 0 are divisible by $`B`$.
Their quotients are independent, so at least one quotient
has degree at least $`a-1`$. Multiplying by $`L`$ gives
degree at most $`m-3`$, whence $`\deg L\le b-2`$. Let
$`k`$ be the largest pole order at 0 among the entries of
color 1. Multiplying those entries by $`X^k`$ gives $`b`$
independent polynomials of degree at most $`k-2`$, again
divisible by $`B`$. Hence $`k\ge z+b+1`$. The equation on an
entry of pole order $`k`$ gives

```math
 B\equiv\frac{(1-X)L}{1-X^m}\pmod {X^k}.
```

On the right we have repetitions of a block of degree at
most $`b-1<m`$, with constant coefficient 1. The last nonzero
coefficient of $`B`$ is followed by at least $`b`$ zeros in
this expansion. Thus $`B`$ consists of whole blocks. More
explicitly, if $`z=qm+i`$ with $`0\le i<m`$, the nonzero
coefficient forces $`i\le b-1`$, and the subsequent zeros
force all coefficients of the block past $`i`$ to vanish.
So

```math
 B=(1-X)L(1+X^m+\cdots+X^{qm}).
```

But $`B(1)=0`$ is impossible for a divisor of a nonzero
polynomial with coefficients 0 and 1 over the rationals.
This proves the one-coefficient test.

### When ordinary roots suffice

If the nonzero steps before the gap all have one color and
those after it all have the other, the **undeformed** $`[N]`$
already gives a factorization with nonzero weighted layers.
Indeed the two sets of entries of $`G`$ use only exponents in
$`[0,g-2]`$ and $`[-r,-1]`$, respectively. Thus $`G\wedge E`$
is supported on $`[-r,g+m-4]`$. Together with $`G\wedge P`$
this is still too narrow for a nonzero multiple of $`[N]`$.
The same impossible rational identity would follow.
The specialization $`z_m=1`$ works for the weighted sum in
this case since $`U(1)\ne0`$. The unweighted sum vanishes since
$`z_N`$ is a nontrivial $`N`$th root.

The [computations](#computational-checks) suggest this last
factorization test may work for every split, with any number
of changes of color. We [prove it](#testing-with-ordinary-roots-of-unity)
for at least one prefix at the first split.

### What could defeat the ordinary roots?

**Necessary shape.** *Suppose the test with $`[N]`$ fails on
all subsets for a binary split. Each color
has incidence rank at least two. If there are at least three
changes of color, the graph of contacts at distances at most
$`m`$ consists of two cliques meeting in one symbol. With two
changes only, the middle color is still a clique, and the
vertices of the other color lie in at most two cliques,
both containing the extreme symbol.*

A change means consecutive nonzero steps of different colors.
At every change the $`m-2`$ step positions up to and including
the earlier step span its entire color, using just the steps of
that color. The same holds starting at the later step and going
forward. Here step positions are read cyclically. In particular
the ordinary roots suffice if $`m\le3`$.

Use the linear test above with the nontrivial $`N`$th roots.
Within a single color $`c`$ the relation
$`G_c\wedge P_c=0`$ holds identically, since the exponents of
these minors lie in the short interval $`I`$ of the comparison
argument. Subscripts denote coordinate groups. Thus $`P_c`$
is zero or its entries are independent, being the same nonzero
rational multiple of the corresponding entries of $`G_c`$.

We first rule out a zero group. Call such a group red, exchanging
colors to make it color 0. Let the numbers of red and blue
coordinates be $`a,b`$, respectively. Identify the ends of
all blue edges to get $`a+1`$ red classes of symbols, and vice
versa. Each original symbol belongs to one class of each kind.
Draw it as an edge between its two classes. The resulting
bipartite graph is connected with $`m+2`$ vertices and $`m+1`$
edges, hence a tree. At most one red class is adjacent to all
blue classes.

Consider any nonadjacent pair of classes, with red indicator
$`f`$ and blue indicator $`l`$ on the labels. Their supports
are disjoint, and every distance between them exceeds $`m`$.
Indeed a red contact keeps the blue class and a blue contact
keeps the red one. Work cyclically on $`0,\ldots,N-1`$ with

```math
 F=\sum_i f_i X^{i-1},\qquad L=\sum_i l_i X^{i-1}.
```

These represent the corresponding linear functionals on $`G`$
at the nontrivial roots. Subtract the value of the indicator at
the reference symbol to get a linear functional in the specified
color. The subtracted constant makes no difference there.
Let $`P_l`$ denote the blue functional on $`P`$. The mixed
minor says that $`F([m]L-P_l)`$ vanishes at the nontrivial
roots. All coefficients of $`F`$ are real, so the same holds
with $`F(X^{-1})`$ in place of $`F(X)`$. Thus

```math
 F(X^{-1})([m]L-P_l)\pmod {X^N-1}
```

has constant coefficients, meaning that all $`N`$ coefficients
are equal.

**Both ends must contain the red class.** Suppose $`f`$
misses the first $`m`$ labels. Then the coefficient at 0
is zero. In the first term the distance test kills every
pair except possibly comparisons wrapping past 0, and those
require $`f`$ in the first $`m`$ labels. The second term only
uses $`f`$ there. If $`f`$ misses the last $`m`$ labels, use
the coefficient at $`m-1`$ instead.

In either case all coefficients would be zero. Put $`S`$ equal
to the cyclic support of $`F(X^{-1})`$. The left product
$`F(X^{-1})[m]L`$ has support containing a translate of
$`S+[0,m-1]`$ by nonnegativity. The right product with $`P_l`$
has support in $`S+[0,m-3]`$, empty for $`m=2`$. The first
set is strictly larger since $`S`$ has a gap of at least $`m`$
labels around a reflected occurrence of the blue class.
This contradiction proves the assertion.

If the blue polynomial group also vanished, both classes of
a nonadjacent pair would have to meet the first $`m`$ labels,
impossible. Thus the blue group has rank $`b\le m-2`$.
So $`a\ge2`$, and at least $`a`$ red classes meet each end
interval. Each of these intervals forms a clique on its symbols,
necessarily red.

**Counting dimensions at the first end.** For an indicator $`f`$
let $`W_f=(1-X)F`$ modulo $`X^N-1`$, the step sequence of $`f`$.
Use $`W_l`$ similarly. For *all* red and blue functionals the
same argument at roots gives

```math
 W_f(X^{-1})\big([m] W_l-(1-X)P_l\big)=0
       \pmod {X^N-1}.
```

At 1 this holds automatically. The coefficient at 0 from the
first product vanishes because steps of different colors are
at least $`m`$ apart, and any comparison across the ends would
require a blue step among the last $`m-1`$ steps. Thus the
$`b`$ independent coefficient vectors of $`(1-X)P_l`$ are
orthogonal to the red step sequences on the first $`m-1`$
steps. They are also orthogonal to the all-ones vector.
The step sequences span at least $`a-1`$ dimensions since
at least $`a`$ red classes occur there. Their span misses the
all-ones vector since there are at most $`a+1<m`$ classes,
so some class repeats. This requires $`a+b`$ dimensions in
$`m-1`$, impossible.

**The two cliques.** Both polynomial groups are now independent
within their respective colors, so $`a,b\ge2`$. Write $`W_c`$
for the vector of steps of color $`c`$, taking zero at steps
of other colors. We have

```math
 W_c\wedge P_c=0\pmod {X^N-1}
```

since $`W_c=(1-X)G_c`$ cyclically. At the first step $`k`$
after a color change there are at least $`m-1`$ preceding
zeros. The steps at $`k,\ldots,k+m-3`$ span the entire
color space, reading indices modulo $`N`$.
Otherwise take a nonzero linear functional $`u`$ on the color
annihilating them, and let $`j`$ be the least exponent in
$`uP_c`$. Compare coefficients at $`k+j`$ in

```math
 W_c (uP_c)=(uW_c)P_c .
```

The first side is nonzero, the second zero. Use the reversed steps and
$`X^{m-3}P_c(1/X)`$ for the claim on the other side.

Each run of a color between two changes gives a clique whose
incidence space is the whole color space. Indeed the $`m-2`$
positions starting with its first nonzero step are within
the word, with no other color, by the gap at the next change.
All edges of that color have both ends in the clique, since an
outside endpoint would contribute a new coordinate in the full
incidence space. This gives both cliques when there are at least
three changes. They meet in just one symbol by connectedness and
the dimension count. With two changes, the exterior color is
spanned in a cyclic interval of $`m-2`$ steps containing no other
color, by the gaps. If it wraps, the two portions each give a
clique, both containing the extreme symbol. Again their union contains
every vertex of this color by the spanning assertion.

## Testing with ordinary roots of unity

For any binary marking of the components we can dispense with
the perturbation. The point here is to be free to change the
split prefix while keeping the same stage and the same marking.

**Ordinary roots theorem.** *Suppose the weights are 0 and 1,
both used, and $`m`$ is the [first split](#detecting-the-first-obstruction).
Put*

```math
 z_2=\cdots=z_{m-1}=0,\qquad z_m=1.
```

*For some ordered list $`z_{m+1},\ldots,z_N`$ of distinct
nontrivial $`N`$th roots of unity, the weighted sum $`H`$ is
nonzero.*

The unweighted sum is always zero on this grid, by its last
factor. Thus connectivity is equivalent to vanishing on these
grids for all components and stages $`2\le m<N`$. For a
component missing the star it suffices to use the first
$`O(\sqrt N)`$ stages as in the detection theorem.

Suppose the conclusion fails. For **every** split prefix the
[linear test](#a-linear-test-for-failure) must have a solution
for the ordinary roots. Indeed any detecting subset would
contribute a nonzero multiple of $`U(1)`$ for that prefix, and
some ordering would then work by interpolation. We use the
[necessary shape](#what-could-defeat-the-ordinary-roots)
to change the prefix by slides. This will give two symbols
with particularly simple label sets. We then use the equations
for those two symbols to contradict the rank of the whole word.

### Two colors of symbols

In each split prefix the graphs of the two colors on their
incident symbols are connected and meet in a single symbol
$`v`$. This follows also in the two-change case since the
exterior cliques have a common vertex and the ranks add to
$`m`$. Give every symbol except $`v`$ its incident color.
Each color has at least two symbols. Labels of opposite colors
are at distance greater than $`m`$. At least two changes occur
in reading the word without $`v`$.

**Contacts.** Each colored symbol has contacts to $`v`$ at
all three distances $`m-2,m-1,m`$. Indeed between two changes
all the symbols of that color occur within the first $`m-2`$
labels after the separating run, by the step spanning property.
Each can reach back into the run at all three distances. For
the exterior color with two changes use the $`m-2`$ positions
ending just before the first separating run or starting just
after the last. If neither fits, both exterior intervals are
already short enough.

Use coordinates with origin $`v`$ and a separate basis vector
for each colored symbol. These coordinates respect the color
projection. Write $`F_A`$ for the entry of $`G`$ for symbol
$`A`$, identifying a symbol with its set of labels, and take
$`P_A`$ to be its entry of the polynomial solution with sign
chosen so that for opposite colors

```math
 [m] F_A F_B \equiv F_A P_B + F_B P_A \pmod{[N]} .
```

Thus we negate the entries of color 0. At the ordinary roots
$`F_A`$ is just the indicator sum with exponents $`i-1`$,
using each label once modulo $`N`$. For one color we have

```math
 F_A P_D=F_D P_A .
```

This holds cyclically modulo $`X^N-1`$, and even as a Laurent
identity with the exponents cut at a separating run as before.
Here all $`P_A`$ are nonzero of degree at most $`m-3`$.
The identity restricts to any one internal run of the color
between two changes. Indeed the $`m`$ intervening copies of
$`v`$ at either end leave the products from this run disjoint
from the others. For the restricted identity take ordinary
exponents $`i-1`$.

### Getting two progressions by slides

Choose a split prefix and two oppositely colored symbols
$`A,B`$ missing both extremes, minimizing $`|A|+|B|`$. There is
a choice since there are at least two symbols of each color.

We claim each set is a singleton or a full residue class with
step greater than $`m`$. Take $`A`$ red and use its unit
contacts, meaning labels in $`A`$ with a neighbor outside $`A`$.
Suppose an edge of length $`h`$ in its prefix tree separates
two unit contacts, and there is a length-$`h`$ pair from
$`A`$ to some other symbol $`W`$. We can slide to this pair
in two completions with opposite weights.

Indeed take a red and a blue length-$`m`$ edge to $`v`$,
neither using $`A`$. If $`W`$ is blue avoid it as well.
For each choice we need a path between the proposed endpoints
through the edge to be moved. From the part of $`A`$ opposite
the proposed endpoint in $`A`$, take a unit edge to another
symbol. Reach $`W`$ from there via $`v`$, using at most two
edges of lengths $`m-2,m-1`$, by the contacts above. Take
a simple path, using the chosen length-$`m`$ edge in place
of a parallel step if necessary. Otherwise it can be added
to this path without a cycle since it is incident to $`v`$
and the path on symbols outside $`A`$ is a star path through
$`v`$ or a single vertex. The
[extension lemma](projection.md#extending-a-few-prescribed-edges) applies.

The new prefix still splits. Its common symbol for the two
colors contains the old $`v`$ by the two retained edges.
In particular all the old separating runs are still in that
symbol. The slide has moved a nonempty proper part of $`A`$
to $`W`$. We show the following.

1. Every symbol still consisting of just one old color keeps
   that color.
2. A symbol mixing the two old colors is impossible.

For the first assertion compare such a symbol with the retained
representative of the putative new color, the noncentral
endpoint of its length-$`m`$ edge. That representative consists
of labels of its old color and contains at least one whole
symbol of that color. If there were at least three changes
before the slide, take an internal run of the putative color.
The representative occurs there and the switching symbol does
not. This contradicts the restricted polynomial identity for
the new prefix.

In case of a mixture there were a red part and a whole blue
symbol $`W`$. With at least three changes $`W`$ touches the
retained blue representative, since the blue graph was a
clique. So the mixture must be blue. Compare it with that
unchanged blue representative on an internal blue run.
The ratio of their new polynomials is forced to be the old
ratio since the indicators there have not changed. The
identity on the whole word, cut at the same separating run,
then forces the whole indicator of $`W`$ to be unchanged.

For exactly two changes the old colors are separated by more
than $`m`$ even cyclically, since the middle color has a
separating run on each side. In either assertion compare again
with the retained representative of the new color. In the
cyclic identity the portion of the indicator from the opposite
old color times the polynomial of the representative has
support disjoint from all the other terms. It cannot be zero.
Indeed cut at an old separating run to multiply without wrap.
This proves both assertions.

Consequently $`B`$ stays intact, and the remaining part of
$`A`$ contradicts minimality. Thus every edge in the subtree
spanning the unit contacts has length a period of membership
in $`A`$. The [residue class argument](unit-edge.md#the-residue-class)
now gives the claim, and likewise for $`B`$. The steps exceed
$`m`$ since they are prefix lengths.

### The mixed equation on a circle

Write $`a=|A|, b=|B|`$. On the $`N`$ cyclic positions set

```math
 \Phi=[m] F_A F_B
   =\lambda [N]+P_A F_B+P_B F_A\pmod {X^N-1}.
```

The constant background $`\lambda`$ accounts for testing only
the nontrivial roots. Every pair $`u\in A,w\in B`$ contributes
a 1 on each of $`m`$ consecutive positions starting at
$`u+w-2`$. On the right a label $`u\in A\cup B`$ has a block
$`[u-1,u+m-4]`$ of length $`m-2`$. These blocks are disjoint
with gaps, except possibly the first and last across the seam.
In particular $`\lambda`$ is a nonnegative integer.

If $`\lambda=0`$, all the length-$`m`$ intervals must fit into
the joined first and last blocks. Write $`d`$ for the circular
spacing from the last label back to the first. We must have
$`d\le m-2`$, and all the starts fit in an interval of width
$`d-2`$. Varying either member of a pair is impossible since
the least circular spacing is $`d`$. Thus both are singletons.

For two singletons with labels $`u<w`$ in $`A,B`$ respectively,
cut the Laurent exponents at a separating run between the
labels. Then $`F_A,F_B`$ are monomials with
exponents $`u-1,w-1-N`$, respectively. The equality

```math
 P_A/F_A+P_B/F_B=[m]
```

holds modulo $`[N]`$. The exponents involved range from
$`1-u`$ to $`N-w+m-2`$, of width less than $`N-1`$ since
$`w-u>m`$. Hence this is an identity. The same-color ratios
give the
[impossible rational identity](#excluding-an-identity-of-laurent-polynomials)
on the whole word. We can therefore assume $`\lambda>0`$
and $`a+b\ge3`$.

Write $`\alpha=\min A,\ \beta=N-\max A`$, and use
$`\gamma,\delta`$ for the corresponding parameters of
$`B`$. We claim that, after exchanging the sets if needed,

```math
 d=\gamma+\delta\le m-2 .
```

Otherwise both end sums are at least $`m-1`$. Multiply the
cyclic equation by $`X^{2+\beta-\alpha}`$, replacing $`F_A`$
by $`F_A(1/X)`$ by symmetry of a progression. At any index

```math
 \max(0,m-1-\alpha)\le t\le\min(m-1,\beta)
```

the reflected left side is zero. Ordinary comparisons fail
by separation. A comparison crossing the ends would require
$`t\ge\beta+\gamma`$ or $`m-1-t\ge\alpha+\delta`$. Also
$`F_A(1/X)P_B`$ is zero there by the degree bound.

If $`\alpha\le m-1`$, take $`t=m-1-\alpha`$. A contribution
from the remaining shifted blocks would require a label of
$`B`$ at one of the first $`m-2`$ positions cyclically after
$`\max A`$. Without wrap this violates separation from
$`\max A`$, and with wrap it violates separation from $`\min A`$.
This contradicts $`\lambda>0`$. Reflection of the original
word handles $`\beta\le m-1`$ as well. Equivalently replace
$`X`$ by $`1/X`$ and reverse the polynomials of degree at most
$`m-3`$ in that degree. If both exceed $`m-1`$, all $`m`$
indices must be covered by the shifted blocks of $`B`$.
This is impossible since $`\gamma+\delta\ge m-1`$ leaves
a gap even between the last and first blocks.

### Reading the blocks of a progression

Now $`b\ge2`$. Write $`w_i=\gamma+iq`$ for the labels of
$`B`$, with $`0\le i<b`$ and $`N=(b-1)q+d`$. Every label
of $`A`$ lies strictly between $`w_0+m`$ and $`w_{b-1}-m`$.
For any cyclic index $`z`$ let $`L(z)`$ count labels of
$`A`$ in $`[z-m+1,z]`$. For $`-1\le t\le m-2`$ we have

```math
 \Phi_{w_i-1+t}=\sum_{j=0}^{b-1} L((i-j)q+1+t).
```

The term for $`i=j`$ vanishes. For $`i-j=l>0`$, every label
that contributes at any $`t`$ already contributes at $`t=-1`$.
Indeed the window cannot reach a label beyond $`w_l`$ by
separation, and the possible labels are

```math
 lq-m+s,\qquad 1\le s\le\gamma-1 .
```

Similarly for $`j-i=l>0`$ all possible labels contribute
at $`t=m-2`$, and are of the form

```math
 N-lq+m-s',\qquad 1\le s'\le\delta-1 .
```

At $`t=-1`$ for $`i=1,\ldots,b-1`$ the right side of the
mixed equation has just the background. These successive
partial sums are all $`\lambda`$. Since the first window
contains at most one label, $`\lambda=1`$. There is a single
contributor for $`l=1`$ and none for larger $`l`$. The same
holds from the other end at $`t=m-2`$ for $`i=b-2,\ldots,0`$.
Denote the two labels found by

```math
 x=q-m+s,\qquad x'=N-q+m-s',\qquad
 \rho=s+s'\le d-2 .
```

They give the entire displayed sum. The first contributes
for $`i>0,\ t\le s-2`$, the second for
$`i<b-1,\ t\ge m-s'-1`$.

Now consider positions $`u-1+t`$ for $`u\in A`$, in the same
range of $`t`$. The pairs of $`u`$ with the two ends of $`B`$
cover respectively the intervals in $`t`$

```math
 [\gamma-1,m+\gamma-2],\qquad [-\delta-1,m-\delta-2].
```

At $`t=-1,m-2`$ there is exactly one contribution since the
background there is 1. No other interval of length $`m`$
can meet the intervening positions without hitting one of
these two. Thus

```math
 P_B=X^{\gamma-1}[m-d].
```

Subtracting $`F_A P_B`$ just merges the two intervals for
each $`u`$ into one of length $`m+d`$, counting the overlap
once. These merged intervals and the remaining length-$`m`$
intervals have counting function $`[N]+F_B P_A`$.

### Ruling out three or more labels

Suppose $`b\ge3`$. Reading the block of an interior $`w_i`$
gives

```math
 P_A=-X^{s-1}[m-\rho] .
```

The negative intervals at the last and first labels of $`B`$
cannot overlap, so $`d\ge m-\rho`$. At the first label take
$`t=s-2`$. The count is zero there but the negative interval
has not started, so the preceding one must cover it. This
gives $`d\le m-\rho`$. Thus $`d=m-\rho`$.

We have a tiling of the circle. There is a hole of length
$`d`$ starting at each $`w_i+s-2`$, with the last and first
holes touching. The $`b-1`$ intervening stretches of length
$`q-d`$ are tiled by the merged and remaining intervals above.
The number of merged intervals in each stretch equals the
number of labels of $`A`$ between the corresponding two labels
of $`B`$. Indeed each merged interval contains $`u-1`$, which
lies in the indicated stretch by separation.

These numbers differ by at most one since $`A`$ is a full
progression, also clear for a singleton. They are all equal
since each number times $`d`$ is congruent to $`q-d`$ modulo
$`m`$. Write the common number as $`n\ge1`$. Then
$`a=n(b-1)\ge2`$. Let $`p`$ be the step of $`A`$. Counting
the lengths in the tiling gives

```math
 q-d=n((b-1)m+d).
```

The last label in the first stretch is $`x`$ and the first
in the last stretch is $`x'`$, by their distances from the
neighboring labels of $`B`$ and the spacing in $`A`$. Thus

```math
 ((b-3)n+1)p=x'-x=(b-3)q+m+2d.
```

Eliminating gives

```math
 q-np=m+\frac{(n-1)(m-d)}{(b-3)n+1}\ge m.
```

But $`\alpha=x-(n-1)p=p+(q-np)-m+s>p`$, impossible for
a full residue class.

### The two-label case

Let $`b=2`$. Then $`x'=m+d-s'`$ is the first label of $`A`$
and $`x=N-m-d+s`$ the last, possibly the same label. Again
this follows from separation. The merged intervals tile the
region between their centers $`u-1`$ with multiplicity one,
since neither block of $`B`$ meets this region. Hence if
$`a>1`$ the step of $`A`$ is $`m+d`$.

The only uncovered interval goes from $`s-\delta-2`$ up to
but excluding $`\gamma+m-s'-2`$, across the seam. Reading
$`F_B P_A`$ there gives the ordinary polynomial identity

```math
 (1+X^d)P_A=-X^{s-1}[m+d-\rho].
```

Indeed the whole comparison fits in $`m-2+d<N`$ consecutive
positions after starting at $`-\delta-1`$. Thus
$`m+d-\rho=2kd`$ for a positive integer $`k`$, by evaluation
at a primitive $`2d`$th root. In particular

```math
 -P_A=X^{s-1}[d]\sum_{j=0}^{k-1}X^{2dj}.
```

This case really needs the other symbols. For example,
$`N=44,m=10`$, $`A=\{14,30\}`$, $`B=\{3,41\}`$ satisfies
the mixed equation with $`P_A=-X[6]`$, $`P_B=X^2[4]`$.

All blue labels lie outside the interval spanned by $`A`$
since the spacing there is less than $`2m`$. By separation
from the ends of $`A`$ they lie in

```math
 [0,d-s'-1]\ \cup\ [N-d+s+1,N].
```

All red labels lie between the two labels of $`B`$ at
distance greater than $`m`$ from each. Cut at the separating
run between the first blue group and the red labels. The
two exponents of $`F_B`$ then differ by $`d`$ and the
exponents of $`F_A`$ keep their ordinary spacing.

Each blue symbol $`D`$ has at least two labels even cyclically.
In $`F_D P_B=F_B P_D`$ use a primitive $`2d`$th root. Here
$`F_B`$ vanishes and $`P_B`$ does not since
$`m-d\equiv\rho\pmod{2d}`$. A single monomial cannot vanish.
There are fewer than $`2d`$ available cyclic labels, hence
fewer than $`d`$ blue symbols.

For a red symbol $`D`$ use $`F_D(-P_A)=F_A(-P_D)`$. Each
label of $`D`$ contributes a translate of the support of
$`-P_A`$ without cancellation. This support spans $`m-\rho`$
positions with gaps of at most $`d`$ missing positions. The
right side is confined to blocks of length $`m-2`$ separated
by $`d+2`$ missing positions. Thus each translate fits into
one block, and every block receives at least one translate
from $`D`$ since $`P_D\ne0`$. There are only $`\rho-1`$
possible starts per block. The red symbols use disjoint
labels, so there are at most $`\rho-1`$ such symbols.

In total this gives fewer than $`d+\rho\le m`$ colored
symbols, contradicting the required $`m`$. This proves the
ordinary roots theorem.

### The position of 1 in a permutation

We can remove the zero arguments too. Take a permutation
$`z=(z_1,\ldots,z_N)`$ of **all** the $`N`$th roots of unity.
Here $`H`$ ignores $`z_1`$. Put $`j(z)`$ equal to the position
of 1 in this list.

**Permutation test.** *For a nonconstant binary marking,*

```math
 m=\min\{j(z):H(z)\ne0\}.
```

*For constant weight 1 the minimum is $`N`$. Hence connectivity
is equivalent to $`H`$ being supported on permutations ending
in 1 for each component.*

Indeed suppose first that $`j=j(z)<m`$. Hold the positions
of all lengths above $`j`$ fixed. The weight is constant over
completions. Contract the longest edge and represent incidence
vectors on the resulting circle by polynomials modulo $`X^N-1`$,
with $`X^i`$ representing label $`i`$. Summing a column of
length $`d\le j`$ gives

```math
 (X^d-1)\prod_{\ell>d}(1-z_\ell X).
```

All $`j`$ such columns vanish at 1 and at the $`N-j`$ distinct
points $`1/z_\ell`$ for $`\ell>j`$. They lie in a space of
dimension at most $`j-1`$, so the determinant vanishes.

Next take the successful list from the ordinary roots theorem.
We can fill the earlier slots. Indeed the dependence of $`H`$
on $`z_2,\ldots,z_{m-1}`$ is just a factor

```math
 \prod_{\ell=2}^{m-1}[\ell]_{z_\ell}.
```

To see this hold positions at and above $`m`$ fixed. The
weight is constant again. Up to a common polynomial factor
the first $`m-1`$ columns are

```math
 [d]_X\prod_{d<\ell<m}(1-z_\ell X),\qquad 1\le d<m .
```

At zero arguments they give a basis of determinant 1 through
degree $`m-2`$. The determinant in general is the stated
product, by the [box identity](#recovering-every-corner)
at order $`m-1`$ in the basis of successive unit steps.
Assign the unused roots to slots $`m-1,m-2,\ldots,1`$ in
that order. At slot $`i`$ there are $`i`$ choices and at
most $`i-1`$ zeros to avoid. This proves the formula. The
same choice with 1 at the end works for constant weight 1
by the product formula.

### A cyclic extension

The permutation test has a Fourier interpretation. Set
$`f(p)=c(p)D_N(p)`$, with zero on nontrees. There is a unique
extension of this array from the usual grid of positions to
$`(\mathbb Z/N)^N`$ using only characters with all frequencies
distinct. Explicitly it is

```math
 \widehat f(p)=
 \sum_z
 \frac{H(z)}{\prod_{d<\ell}(1-z_\ell/z_d)}
 \prod_{d=1}^N z_d^{-p_d}.
```

The sum uses the same permutations as above. Indeed the
characters restricted to the grid and the products in the
[interpolation lemma](#recovering-every-corner) give dual
bases up to the displayed diagonal factors. There are
$`N!`$ characters and $`N!`$ grid points.

Thus $`m`$ is the first coordinate in which summing the
extension over all translates gives a nonzero array. The
sum in coordinate $`i`$ retains exactly the terms with
$`z_i=1`$. Consequently connectivity is equivalent to

```math
 \widehat f(p_1+1,\ldots,p_{N-1}+1,p_N)
       =(-1)^{N-1}\widehat f(p)
```

for every component on the whole cyclic grid. Indeed the
product of all $`N`$th roots is $`(-1)^{N-1}`$. The
simultaneous shift on the left acts on each summand by
$`(-1)^{N-1}z_N`$.

For the unweighted determinant the extension has a simple
description. Ignore $`p_N`$ and take the determinant of
cyclic incidences from $`p_d`$ to $`p_d+d`$ for $`d<N`$,
omitting coordinate 0. It agrees on the grid, and evaluating
the columns at the nontrivial roots and expanding gives
distinct frequencies. For a component the difficulty is
to control the extension at positions outside the original
grid. There is no assumption that the entries there still
count trees.

The extension is always integral for integer weights. Write
$`S_i`$ for forward translation in coordinate $`i`$, and
$`h_r`$ for the sum of all monomials of degree $`r`$ in
its arguments. For $`2\le i\le N`$ we have

```math
 h_{N-i+1}(S_1,\ldots,S_i)\widehat f=0 .
```

On any character this follows by taking coefficient
$`N-i+1`$ in

```math
 \prod_{j\le i}(1-T/z_j)^{-1}
      =\frac{\prod_{j>i}(1-T/z_j)}{1-T^N}.
```

The term $`S_i^{N-i+1}`$ has coefficient 1. For
$`p_i>N-i`$ we can thus reduce $`p_i`$, changing only
earlier coordinates along the way. Reduce starting with the
last coordinate and take indices modulo $`N`$. The first
coordinate already has its full range.

## Paths in the coefficient formula

There is a version of the Combinatorial Nullstellensatz test
in which the first split is read off from the degree of a
multilinear polynomial. The leading terms have a restriction
on **which** variables they miss. We can also work with just
the forests missing length 1.

Mark a nonempty union of slide components. Put $`f=cD_N`$ as
above, and use $m$ for the first split, setting $`m=N`$ when
all trees are marked. Take **any** ordering $z$ of the $N$th
roots with $`z_1=1`$. Use one bit $`b_{dj}`$ for each
$`(d,j)\in E`$, where $`E=\{(d,j):1\le d<j\le N\}`$. Encode
an ordinary position vector by the row sums

```math
 p_d=\sum_{j>d} b_{dj}.
```

Let $`P_z`$ be the multilinear polynomial whose value on each
bit vector is

```math
 f(p)\prod_{d<j} z_j^{b_{dj}}.
```

Give variable $`X_{dj}`$ weight $`j-d`$. The product of all
variables has weight $`W=\binom{N+1}3`$.

**Path coefficient theorem.** *For $`N\ge2`$,*

```math
 \max_{z:\,z_1=1}\deg_{\mathrm{wt}} P_z=W-(m-1).
```

*Every monomial with nonzero coefficient at this weight is
the product of all variables except those of an increasing
path from 1 to $m$. Each such path works for at least one
ordering. In particular we can use a single missing variable
$`X_{1m}`$.*

Thus the ordinary degree, maximized over the orderings, is
always $`\binom N2-1`$. The weights recover the first split.

### The leading terms

Use the [cyclic extension](#a-cyclic-extension). For an
ordering $w$ put $`\Delta(w)=\prod_{d<j}(1-w_j/w_d)`$.
On the Boolean cube, and hence by multilinearity, we have

```math
 P_z(X)=\sum_w\frac{H(w)}{\Delta(w)}
  \prod_{d<j}\left(1+(z_j/w_d-1)X_{dj}\right).
```

Write $`w_d=z_{\pi(d)}`$. All pairs
$`(d,\pi(d))`$ with $`\pi(d)>d`$ must be absent from any
monomial in this summand. The weight missing is at least

```math
 \sum_{\pi(d)>d}(\pi(d)-d)
 =\sum_{\pi(d)<d}(d-\pi(d))
 \ge\pi^{-1}(1)-1\ge m-1
```

when $`H(w)\ne0`$, by the [permutation test][pmt]. Equality
forces $`\pi(m)=1`$ and no other decrease. Thus the only
nontrivial cycle consists of an increasing path $L$ from 1
to $m$ followed by the step back to 1. Exactly the variables
of $L$ are absent.

For a given path there is just one possible permutation.
The coefficient of $`\prod_{e\notin L}X_e`$ is therefore

```math
 \frac{H(w)}{\Delta(w)}
 \prod_{(d,j)\notin L}(z_j/w_d-1).
```

Every factor in the product is nonzero. Take a successful
$w$ from the permutation test, with $`w_m=1`$. For **any**
prescribed path define $z$ by $`z_{\pi(d)}=w_d`$. This
gives $`z_1=1`$ and proves the theorem.

[pmt]: #the-position-of-1-in-a-permutation

### Testing just the unit cut

Fix the bits of a path $L$ arbitrarily. By the coefficient
formula [[17, Theorem 3.3]][ref], the coefficient above is

```math
 \sum_{b\text{ extending the fixed bits}}
 (-1)^{\sum_{e\notin L}(1-b_e)} f(p)\prod_{d<j} z_j^{b_{dj}}.
```

Indeed any strict multiple of the monomial has too much
weight. Thus the sum is **the same** on all $`2^{|L|}`$
faces, and for some ordering it is nonzero on all of them.

For each forest $F$ missing length 1 let $B$ be its side
missing 0 and $N$. Write $`s_F`$ for the sign of a completion
by a unit edge pointing into $B$ from the left. This sign is
independent of the edge, by contracting $F$. Form

```math
 R_z(Y)=\sum_{F\text{ marked}} s_F
 \left(\sum_{v\in B}Y^{v-1}\right)
 \prod_{d=2}^{N-1}(-1)^{p_d} e_{p_d}(z_{d+1},\ldots,z_N).
```

To mark a forest we may use any unit completion.

**Unit cut test.** *The first $`j\ge2`$ with
$`R_z(z_j)\ne0`$ for some ordering is exactly $m$. Thus
connectivity is equivalent to $`R_z`$ being a scalar multiple
of $`[N]_Y/(Y-z_N)`$ for every component and ordering.*

In fact omit just $`X_{1j}`$, setting that bit to 0. The
coefficient vanishes for $`j<m`$ and can be nonzero for
$`j=m`$. Up to a common sign the unit weights in this sum
are the coefficients of

```math
 \prod_{k\ne 1,j}(1-z_k T)=\frac{[N]_T}{1-z_jT},
```

so position $p$ gets $`[p+1]_{z_j}`$, including 0 for the
weight at $`p=N-1`$. The determinant at this position is
$`s_F(1_{p+1\in B}-1_{p\in B})`$. Summing gives
$`-s_F\sum_{v\in B}z_j^v`$, as required. Finally $`R_z`$ has
degree at most $`N-2`$ and the proposed $`N-2`$ zeros are
distinct.

### How many paths work together?

For some **one** ordering at least
$`2^{m-2}\exp(-O(\sqrt m))`$ of the leading coefficients
are nonzero. For prime $N$ we can get **all** $`2^{m-2}`$.

Indeed use a successful $w$ as above, keeping its tail
after $m$ fixed. Write $`r=m-1`$. The $r$ remaining nontrivial
roots form a set $S$. In assigning them to the first $r$
slots of $w$, the only restrictions are $`w_j^j\ne1`$.
This follows from the factor $`\prod_{j=2}^r[j]_{w_j}`$
in the [permutation test][pmt]. For each path the map
$`w\mapsto z`$ is a bijection of the unrestricted assignments
onto the orders of $S$ in slots 2 through $m$ of $z$. Average
over these orders. For prime $N$ there are no restrictions.

We give the count for composite $N$. The total number of
forbidden pairs of slots and roots is at most

```math
 \sum_{x\in S} r/\mathrm{ord}(x)\le 2r^{3/2}.
```

Indeed there are at most $h$ roots of each order
$`h\le\sqrt r`$, and at most $r$ roots of higher orders
in all. Each root is forbidden in at most $`r/2`$ slots.

Only a bounded number of slots forbid more than $`r/4`$
roots. Divide the range of indices into 50 intervals of width
$`r/50`$. Any two slots in one interval forbid at most
$`r/50`$ roots in common, by their index difference. Five
large forbidden sets there would have union of size greater
than $r$, by subtracting the ten pairwise overlaps.

Fix these exceptional slots as in the successful assignment.
This costs a factor of at most $`r^{200}`$. Among the remaining
bijections let $`a_k`$ count those with exactly $k$ forbidden
pairs in use. For sufficiently large $r$,

```math
 k a_k\le 10\sqrt r\,(a_{k-1}+a_{k-2})\qquad(k\ge1),
```

with $`a_{-1}=0`$. Indeed choose an offending slot and swap
with any slot making both new pairs allowed. There are at
least $`r-200-r/2-r/4\ge r/5`$ choices. In reverse the old
offending pair determines the swap.

Thus $`A(t)=\sum_k a_kt^k`$ has
$`A'(t)\le10\sqrt r(1+t)A(t)`$ on $`[0,1]`$. Integration
gives $`A(1)\le e^{15\sqrt r}A(0)`$. Including the fixed
slots, the fraction of successful assignments is at least
$`\exp(-O(\sqrt r))`$, which proves the bound.

The [checker][pathcoef] interpolates directly on the Boolean
cube for the full determinant through $`N=6`$. It checks
31,026 coefficients of weight at least $`W-(N-1)`$ over
finite fields containing all the roots. It also checks 2,560
faces for local splits with $`2\le m\le5`$. Here take
$`N=2m+2`$ and set all positions above $m$ to 0 except
$`p_{N-1}=1`$. Mark just the completions where length $m$
attaches $`N-1`$. This singleton has no contact with any
of the other singletons $`2,\ldots,m`$ at distances through
$m$, so the marking is invariant with the prefix fixed.
Use zero off the prefix. The tests include both vanishing
and nonvanishing path coefficients.

```sh
uv run scripts/graceful-sliding/check_path_coefficients.py
```

[pathcoef]: ../../scripts/graceful-sliding/check_path_coefficients.py

## Pairing trees within a component

For the signed count by degrees at the two extremes there is an
explicit product formula [[19, Theorem 1]][ref]. We give a refinement
by slide components and individual edge positions. Its proof uses a
pairing by short paths in $`\mathcal S_N`$. The
[sign](#signed-counts-in-adjacent-boxes)
of a tree is $`D_N(p)`$.

Call a length $`d`$ *short* here if $`2d<N`$. A position is on the
boundary if its edge touches 0 or $`N`$. The *profile* of a tree
records

- the exact position of every edge that is not short,
- the exact position of every short boundary edge, and
- for every other edge, the fact that it is interior and the
  residue of $`p_d`$ modulo $`d`$.

A [double star](near-stars.md#double-stars) uses only boundary positions. Call a
profile *compatible* with a double star if the exact positions agree
and the remaining positions of the star have the specified residues.
There is at most one such star. Indeed $`e_{N-d}`$ forces which
boundary position $`e_d`$ must occupy. They have to be based at
the same extreme.

**Pairing theorem.** *In any profile with $`r`$ short interior edges,
the trees can be paired with opposite signs, except for one tree
if the profile is compatible with a double star, and none otherwise.
A pair is joined by at most $`2r-1`$ slides. The exceptional tree
reaches the prescribed double star in $`r`$ slides. Only the $`r`$
edges move, each preserving its residue throughout, with boundary
positions allowed on the way.*

In particular every profile has signed sum zero within **each**
component missing the star at 0. Even with all the recorded exact
positions and all the residues held fixed, only the component of the
prescribed double star can have an odd count.

### The pairing

Process the short interior edges in increasing order of length.
When length $`d`$ is reached, the earlier short edges all occupy
boundary positions. Hence every label in
$`[0,d-1]\cup[N-d+1,N]`$ is joined to 0 by edges we keep at
this step. Indeed, inductively the interior positions of
$`e_{N-j}`$ join two labels already in this tree and would give
a cycle. So $`e_{N-j}`$ uses a boundary position, and $`e_j`$,
when on the boundary, must attach the other one of $`j,N-j`$.
This also forces $`e_{N-d}`$ to the boundary.

Fix the other edges and remove $`e_d`$. Look along the arithmetic
progression of its residue in $`[0,N]`$. The first and last labels
are on the side containing 0. List the crossing positions in
increasing order. There are evenly many, and the signs alternate
because the incidence row crosses the cut in alternating directions.
Pair the first with the second, the third with the fourth, and so on.

At most one crossing position can be on the boundary, since the
other would close a cycle with $`e_{N-d}`$ and $`e_N`$. Pair two
interior positions immediately by their slide. If an interior
position is paired with a boundary one, slide to the boundary
and continue to the next length. This gives a bijection between
the remaining trees and **all** trees for the new profile with
this boundary position prescribed. The inverse uses the same
list of crossings and goes from the boundary to its mate.

If the first interior-to-interior pair occurs at the $`j`$th step,
undo the preceding bijections on the new tree in reverse order.
The two original trees are thus joined by $`2j-1`$ slides, each
reversing the sign. If there is no such step, every short edge
ends up on the boundary. The preceding argument forces all the
other edges to be there too, including length $`N/2`$ for even
$`N`$. Conversely the inverse bijections from a compatible
double star give exactly one survivor.

### A product for the signed counts

There are $`2^{N-1}`$ profiles with odd counts. Choose a double
star, then choose which short edges to record as interior with
the same residues. For each complementary pair $`d,N-d`$ there
are two choices of extreme and two choices of record. A middle
length, when present, has just the two choices of extreme.

Give $`p_d=0`$ weight $`A_d`$ and $`p_d=N-d`$ weight $`B_d`$
for $`d<N`$. Give each short interior position weight
$`X_{d,p_d\bmod d}`$, and each other interior position any
weight. Give $`e_N`$ weight 1. In the component of the stars the
sum of signs times products of weights is

```math
 M\prod_{1\le d<N/2}
 \left((A_d-X_{d,0})A_{N-d}
      -(B_d-X_{d,N\bmod d})B_{N-d}\right)
```

where $`M=1`$ for odd $`N`$ and
$`M=A_{N/2}-B_{N/2}`$ otherwise. In every other component it is
zero. Indeed changing the extreme of a complementary pair in a
double star exchanges the two columns and reverses both row signs.
Changing the extreme of the middle edge just reverses its row sign.
Each interior record reverses the sign once more by the pairing.

In particular take all $`A_d=a`$, all $`B_d=b`$ and all interior
weights 1. Writing $`C_0`$ for the component containing the stars
gives the following component version of the formula in [[19]][ref].

```math
 \sum_{T\in C}D_N(p)\,a^{\deg_T(0)-1}b^{\deg_T(N)-1}
 =
 1_{C=C_0}(a-b)^{\lfloor N/2\rfloor}
           (a+b-1)^{\lfloor(N-1)/2\rfloor}.
```

### A limitation of the pairing

The exceptional tree can reach the prescribed double star by the
stated moves. Other trees of the same profile need not be able to
do this. For $`N=7`$ take

```math
 p=(1,4,1,3,0,1,0),\qquad
 p^{\mathrm{star}}=(6,0,4,3,0,1,0).
```

Contract the fixed edges of lengths 4 through 7. The free labels
are $`2,4,6`$. Under the residue restrictions length 1 can
attach 2 at either neighbor, length 2 joins 4 to 6, and length 3
attaches 4 at 1 or 7. These four trees are closed under the
allowed moves. Length 2 cannot leave 6, and moving length 3 to
attach 6 would change its residue. Reaching the prescribed star
requires leaving these restrictions. A hypothetical extra global
component could consist entirely of pairs.

## Computational checks

The [box checker][boxes]
finds signs by rooting trees at 0 and checks both signed counts.
At $`N=9`$, 33,480 boxes contain trees. Slides confined to the
box give more than one component in 25,564 cases, and a component
with unequal signed layer sums in 19,292 cases.

```sh
uv run scripts/graceful-sliding/check_boxes.py --max-length 9
```

The [layer checker](../../scripts/graceful-sliding/check_layers.py)
sums the formal polynomials modulo 2 by choosing positions in
decreasing order of length. For every prefix partition with a
split projection, it tries every nonconstant binary coloring of
the blocks up to exchanging colors. It checks independence by
row reduction and compares evaluations with the matrix formula.
All 5,359 cases on 15 vertices pass, as do the smaller orders.
It also checks all 512 substitutions in the
[binary example](#binary-substitution-can-hide-a-difference).

```sh
uv run scripts/graceful-sliding/check_layers.py --max-vertices 15
```

The [singular evaluations](../../scripts/graceful-sliding/check_singular.py)
are checked separately over $`\mathbb F_{101}`$. For each coloring
the program samples kernel vectors and solves for sparse $`q`$.
It checks the resulting layer polynomials by summing the original
incidence columns and evaluating at $`m`$ distinct field elements.
On 16 vertices it found a full basis for each of 15,308 colorings,
40,331 vectors in all. The largest number of trials for one basis
was 179.

```sh
uv run scripts/graceful-sliding/check_singular.py --max-vertices 16
```

The [root checker](../../scripts/graceful-sliding/check_roots.py)
tests the [linear equations](#a-linear-test-for-failure) for the
ordinary nontrivial $`N`$th roots of unity. It computes cyclic
products on the original labels, which give the same residues
modulo $`[N]`$ as the Laurent polynomials. The homogeneous part
has full column rank in every characteristic, since the exponent
interval of $`G\wedge P`$ has width less than $`N-1`$ and the
map on that interval is injective. Thus inconsistency modulo 101
proves inconsistency over the complex numbers too. This gives
a detecting subset for all 44,327 binary splits on 17 vertices,
and for all the smaller orders tested.

```sh
uv run scripts/graceful-sliding/check_roots.py --max-vertices 17
```

As a separate check of the
[mixed equation](#the-mixed-equation-on-a-circle), the
[progression checker](../../scripts/graceful-sliding/check_circle.py)
tries all pairs of widely separated full residue classes in
$`[1,N-1]`$ as above, allowing one singleton. It does not
require the sets to come from a prefix. For $`m\ge4`$ through
$`N=55`$ there are 3,003,966 pairs counted with their parameters
$`N,m`$. All 551 solutions have the stated form with two labels
in one set. The largest size of the other set is four.

```sh
uv run scripts/graceful-sliding/check_circle.py 55
```

The [pairing checker](../../scripts/graceful-sliding/check_residues.py)
constructs the [involution](#the-pairing) and checks the reverse
path and the list of survivors. At $`N=10`$ the 155,632 trees
occupy 22,076 profiles, of which 512 have one survivor each.
The longest pairing path uses seven slides.

```sh
uv run scripts/graceful-sliding/check_residues.py --max-length 10
```

[boxes]: ../../scripts/graceful-sliding/check_boxes.py
[ref]: references.md
