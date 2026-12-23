# Heights in a four-braid lift

- [The problem](#the-problem)
- [Rank-one matrices](#rank-one-matrices)
- [Restrictions at one](#restrictions-at-one)
- [A gap criterion](#a-gap-criterion)
- [Few nonzero powers](#few-nonzero-powers)
- [An integral conjugacy](#an-integral-conjugacy)
- [The remaining orbit question](#the-remaining-orbit-question)
- [A finite calculation](#a-finite-calculation)
- [References](#references)

## The problem

The [single-power case][single] asks about four-braids whose fold
identifying the two outer generators is conjugate to
$`F^\kappa\sigma_1^m`$, where $`F=(\sigma_1\sigma_2)^3`$.
Assume that the closure is a knot with Jones polynomial one. After
mirroring, the remaining pairs $`(\kappa,m)`$ are

```math
(0,1),\qquad (1,-3),\qquad (1,-5).
```

Put $`T=\sigma_1`$, $`U=\sigma_3`$,
$`Y=\sigma_2 TU^{-1}\sigma_2^{-1}`$ and let $`\Delta`$ be the four-strand
half twist. Consider the reduced form

```math
\beta=\left(\prod_{i=1}^n D_{\epsilon_i}^{p_i} Y^{\epsilon_i}\right)
\Delta^\kappa,\qquad D_+=U,\quad D_-=T,\quad \sum_i p_i=m.
```

Each sign $`\epsilon_i`$ is $`\pm1`$. Set
$`\epsilon_0=(-1)^\kappa\epsilon_n`$. Reduction means that
$`p_i\ne0`$ whenever $`\epsilon_{i-1}\ne\epsilon_i`$. Write $`k`$ for the
number of agreements. The [previous argument][single] covers the case
without $`Y`$ and all $`k\le3`$, allowing any number of sign changes.

**Theorem (computer-assisted).** The knot is trivial if $`n\le10`$ or if
at most four powers $`p_i`$ are nonzero, at arbitrary $`n`$. There is no
bound on $`|p_i|`$.

Here we use the integer heights of a walk with steps $`\epsilon_i`$.
They also give restrictions for arbitrary $`n`$, including a test based
on the gaps between heights. The most rigid case is $`\kappa=1`$. There
the trace condition determines the entire normalized Burau matrix
up to **integral unitary conjugacy**. To get unknot detection by
this route, one still needs to control the conjugating matrix.

## Rank-one matrices

Write $`q=-t`$, $`C=1+q+q^{-1}`$ and $`h=C^2-1`$. In the
[basis for the lift][blocks] multiply the third basis vector by $`C`$.
Use the involution $`\bar q=q^{-1}`$ and the form
$`\langle v,w\rangle=\bar v^T J w`$ where
$`J=\mathrm{diag}(1,1,-h)`$. With $`P`$ swapping the first two
coordinates, the matrices are

```math
A(U)=\mathrm{diag}(q,1,1),\qquad
A(Y)=Z=\begin{pmatrix}-C&0&-h\\[2pt]0&1&0\\[2pt]1&0&C\end{pmatrix}P,
\qquad A(\Delta)=-q^2P.
```

All preserve the form over $`\Lambda=\mathbb Z[q,q^{-1}]`$.
Define

```math
R_d=Y^d U Y^{-d},\qquad u_d=Z^d e_1,\qquad d\in\mathbb Z.
```

In particular $`R_1=T`$ and consecutive $`R_d`$ commute.
The action of $`A(R_d^a)`$ on $`w`$ is

```math
w\longmapsto w+(q^a-1)u_d\langle u_d,w\rangle.
```

We have $`P u_d=u_{1-d}`$ since $`P Z P=Z^{-1}`$ and $`Z e_1=e_2`$.
The pairings are

```math
\langle u_i,u_j\rangle=f_{j-i},\qquad
f_r=\frac{q^r+q^{-r}-q-q^{-1}}{2-q-q^{-1}}.
```

Indeed $`Z`$ has characteristic roots $`1,q,q^{-1}`$. The expression
satisfies the resulting recurrence with initial values
$`f_{-1}=0,f_0=1,f_1=0`$. For $`r\ge2`$ it equals

```math
-q^{1-r}(1+q+\cdots+q^{r-2})(1+q+\cdots+q^r).
```

In particular $`f_r(1)=1-r^2`$ for every integer $`r`$.

## Restrictions at one

Move the powers of $`Y`$ to the right. The resulting braid is

```math
\left(\prod_{i=1}^n R_{d_i}^{p_i}\right)Y^s\Delta^\kappa,\qquad
s=\sum_i\epsilon_i,\quad
d_i=\sum_{j<i}\epsilon_j+[\epsilon_i=-1].
```

The bracket in this formula is one if its condition holds and zero
otherwise. For $`\kappa=0`$ the trace must equal $`C`$. At $`q=1`$
every powered factor is the identity. The derivative of the term
$`\mathrm{tr}\,Z^s=1+q^s+q^{-s}`$ vanishes there. The derivative of
the whole trace is therefore

```math
0=\sum_i p_i\langle u_{d_i},Z^s u_{d_i}\rangle\big|_{q=1}
=m(1-s^2).
```

**Hence $`s=\pm1`$ for $`\kappa=0`$.** Conjugate by $`\Delta`$ if
necessary to take $`s=1`$. For $`\kappa=1`$, $`n`$ and $`s`$ are even by
the knot permutation. Conjugate by $`Y^{-s/2}`$ on the left, replacing
each $`d_i`$ by $`d_i-s/2`$ and the final $`Y^s\Delta`$ by $`\Delta`$.

After removing the scalar $`(-q^2)^\kappa`$ we have a matrix $`M`$
with the following data.

| $`\kappa`$ | Final factor $`S`$ | $`S u_d=u_{\tau(d)}`$ | Required trace |
| ---: | --- | --- | --- |
| 0 | $`Z`$ | $`\tau(d)=d+1`$ | $`C`$ |
| 1 | $`P`$ | $`\tau(d)=1-d`$ | $`1`$ |

In both rows the required trace equals $`\mathrm{tr}\,S`$. Expand
the other factors as identity plus rank one. The exact equation is

```math
0=\sum_{\varnothing\ne I\subseteq\{1,\ldots,n\}}
\prod_{i\in I}(q^{p_i}-1)
\prod_{j=1}^{|I|} f_{d_{i_{j+1}}-d_{i_j}}, \qquad (1)
```

where $`i_1<\cdots<i_{|I|}`$ list $`I`$ and the last next height
means $`\tau(d_{i_1})`$.

For $`\kappa=0`$ the singletons vanish identically. The quadratic
coefficient at one, divided by 24, gives

```math
\sum_{i<j}p_i p_j\binom{d_j-d_i+1}{4}=0,
```

using the polynomial definition of the binomial for negative inputs.
Indeed $`f_r(1)f_{1-r}(1)=(r+1)r(r-1)(r-2)`$.

**For $`\kappa=1`$ two linear equations hold.** With
$`b_i=d_i(d_i-1)`$ they are

```math
\sum_i p_i b_i=0,\qquad \sum_i p_i b_i^2=0. \qquad (2)
```

The derivative of (1) gives the first equation, since
$`f_{1-2d_i}(1)=-4b_i`$. To see the second, unitarity over the
fraction field gives $`\mathrm{tr}\,M^{-1}=1`$. Together with
$`\det M=-q^m`$ this gives

```math
\det(XI-M)=(X-1)(X^2-q^m). \qquad (3)
```

At one, $`M=P`$. The compression of $`M'(1)`$ to the plane fixed by
$`P`$ must be singular. Indeed the quadratic coefficient of
$`\det(I-M)=0`$ is twice the determinant of that compression, using
a basis of eigenvectors of $`P`$.

By direct substitution or the recurrence for $`Z`$,

```math
u_d(1)=\left(1-d^2,2d-d^2,\frac{d(d-1)}2\right)^T.
```

In the basis $`e_1+e_2,e_3`$ of the plane the projected vectors are
$`w_i=((1-2b_i)/2,b_i/2)^T`$. The compression is
$`(\sum_i p_i w_i w_i^T)\,\mathrm{diag}(2,-8)`$. Since $`w_i`$ is an
invertible linear change of $`(1,b_i)^T`$, singularity gives

```math
m\sum_i p_i b_i^2-\left(\sum_i p_i b_i\right)^2=0.
```

Now $`m\ne0`$ proves (2). For example, if the nonzero powers away from
heights zero and one have a common sign, (2) rules out every such
power. Only $`U,T`$ remain before $`\Delta`$ and the
[destabilizations][single] prove the knot trivial.

## A gap criterion

Omit the zero powers in the height expression. Let $`\ell`$ be the
remaining length, retaining the notation $`d_i,p_i`$ for these entries.
Set

```math
g_i=d_{i+1}-d_i\quad(i<\ell),\qquad
g_\ell=\tau(d_1)-d_\ell,\qquad g_0=(-1)^\kappa g_\ell.
```

Call $`i`$ straight if $`g_{i-1}g_i>0`$. Here the gaps count changes
in height between successive **nonzero** powers, so can be large.

**Proposition.** Suppose $`|g_i|\ge2`$ throughout. If the trace condition
holds, then for each $`\delta=\pm1`$ there must be

- a gap of length two incident to a straight position of power
  $`\delta`$, or
- a gap of length three with both ends straight and both powers
  $`\delta`$.

In particular gaps all at least four rule out the trace condition at
any length. So do gaps all at least two with every $`|p_i|\ge2`$.

*Proof.* Take $`q=Q^\delta`$ and let $`Q`$ grow. Diagonalize $`Z`$ over the
fraction field with eigenvalues $`Q^j`$ for $`j=1,0,-1`$. As basis take
the three projections of $`e_1`$ to these lines. They are nonzero by
the coefficients of $`f_r`$ above. In this basis $`e_1`$ has entries
all one, and the functional $`\langle e_1,\cdot\rangle`$ has entries

```math
c_1=c_{-1}=\frac{-Q}{(Q-1)^2},\qquad
c_0=\frac{Q^2+1}{(Q-1)^2}.
```

Since $`P`$ reverses the eigenvalue indices and sends $`e_1`$ to
$`Z e_1`$, it acts by the reversal followed by $`Z`$. Cycle the initial
$`Z^{d_1}`$ to the end in the trace. We now have a product of
$`A(U)^{p_i} Z^{g_i}`$ followed by the reversal to power $`\kappa`$.

Expand the trace as a sum over indices $`j_i\in\{-1,0,1\}`$ with
$`j_0=(-1)^\kappa j_\ell`$. At step $`i`$ the factor is

```math
\left([j_{i-1}=j_i]+(Q^{a_i}-1)c_{j_i}\right) Q^{g_i j_i},
\qquad a_i=\delta p_i.
```

Its degree at infinity is

```math
\max(a_i,0)-1+g_i j_i+[j_i=0]+b_i(j_{i-1},j_i)
```

where $`b_i`$ is zero off the diagonal. On a nonzero diagonal index
it is $`1`$ for $`a_i<0`$, $`-1`$ for $`a_i=1`$ and zero otherwise.
At $`(0,0)`$ it is $`-1`$ for $`a_i<0`$ and zero otherwise. These
values follow by substituting the three $`c_j`$.

Compare with the term taking $`j_i=\mathrm{sgn}(g_i)`$ throughout.
Its degree is at least $`\ell`$, above the target trace degree
($`\ell=1`$ is impossible for $`\kappa=0`$ under the gap hypothesis).
Changing an index to its opposite costs $`2|g_i|`$ in the linear term
and can improve the corrections $`b`$ by at most one at each end.
Changing it to zero costs $`|g_i|-1`$ including the zero bonus. At an
end incident to a zero, the new correction is nonpositive. A gain is
therefore possible only at a straight end with $`a_i=1`$ and is at most
one. These upper bounds also apply to simultaneous changes, since
counting a possible gain at both changed indices only overestimates it.
If neither of the two stated configurations occurs, every change has
strict net cost. The comparison term is then the unique leading term,
a contradiction. $`\square`$

## Few nonzero powers

The gap criterion makes a finite calculation possible with unbounded
heights. Work directly with

```math
R_{d_1}^{p_1}\cdots R_{d_\ell}^{p_\ell} B,\qquad
B=Y\ \text{or}\ \Delta,
```

according as $`\kappa=0`$ or $`1`$. We allow arbitrary integer heights.
Conjugating the first factor to the end sends its height through
$`\tau`$. Merge consecutive equal heights and drop zero powers. Swap
neighbors at distance one whenever this allows a merger. Take a word
of minimal length under these operations.

For $`\kappa=1`$ and $`\ell\le2`$, (2) forces all $`b_i=0`$. Indeed two
distinct nonzero values would give an invertible system, and just
one nonzero value would force the sum of the powers there to vanish.
Only $`U,T`$ remain. For $`\kappa=0`$ and $`\ell=2`$, (1) requires
$`f_r f_{1-r}=0`$ with $`r=d_2-d_1`$. Thus $`r=-1,0,1,2`$. For zero
or one we can merge, using a cyclic shift for one. Interchanging
the factors at gap $`-1`$ gives gap one. Gap two becomes $`-1`$ on
cycling. With one factor, translate its height to zero to get
$`UY`$. The [destabilizations][single] give the unknot in each case.

For $`\ell=3,4`$ either a gap has absolute value one or the gap
criterion gives a gap of absolute value two or three. Cycle this
gap to the first position. For $`\kappa=1`$ conjugating by $`\Delta`$
negates the gaps, so we may take the first gap positive. For
$`\kappa=0`$ translate all heights so $`d_1=0`$ by conjugating by a
power of $`Y`$. Test both signs of the gap in this case.

Run (1) through the [affine equation solver][solver] with
modulus 16. The last power is determined by the sum, and the second
height by the first gap. Clear the denominator
$`(2-q-q^{-1})^\ell`$ and cancel common factors of $`1-q`$ in the
coefficients with the same linear part. Exclude zero gaps and powers.
For a first gap of absolute value one also exclude
$`d_3=d_1`$ and $`d_\ell=\tau(d_2)`$, which would allow a merger after
swapping the first two factors. In the other cases exclude all gaps
of absolute value one.

Run `uv run scripts/0005/check_sparse_lifts.py`. The [checker][sparse]
finds no remaining solution in any of the 24 cases. This proves the
assertion for four nonzero powers at arbitrary height. $`\square`$

## An integral conjugacy

**Proposition.** In the second row, (3) forces
$`M=G A(U)^m P G^{-1}`$ for some $`G\in\mathrm{GL}_3(\Lambda)`$
preserving $`J`$.

*Proof.* Take a primitive eigenvector $`v`$ for eigenvalue one, meaning
that its entries have no common irreducible factor. Use unique
factorization in $`\Lambda`$. Modulo $`h`$ each powered factor fixes
$`e_3`$ and acts diagonally on the quotient by that line. On the
quotient $`M`$ is therefore antidiagonal, with square $`q^m I`$.
Consequently $`h`$ divides the first two entries of $`(1-q^m)v`$.
Since $`h=q^{-2}(q^2+1)(q+1)^2`$ and $`m`$ is odd, it divides the
first two entries of $`v`$ itself. Write

```math
v=(hx,hy,z)^T,\qquad
N=z\bar z-h(x\bar x+y\bar y).
```

The eigenspace projection is

```math
\Pi=\frac{M^2-q^m I}{1-q^m}
=\frac{v(-\bar x,-\bar y,\bar z)}{N}.
```

The second equality follows by orthogonality of the eigenlines over
the field with $`q^{1/2}`$ adjoined. The involution inverts all three
eigenvalues. Thus distinct eigenlines are orthogonal and none is
isotropic, since the form is nondegenerate.

Both factors of the numerator on the right are primitive, so
$`N\mid 1-q^m`$. Also $`N=\bar N`$. For $`m=-3,-5`$ the only possibilities
up to sign are one and the symmetric associate of the cyclotomic
polynomial of order $`|m|`$. The simple factor $`q-1`$ is impossible
since a symmetric Laurent polynomial vanishing at one has zero
derivative there. At $`q=-1,i`$ we have $`h=0`$ and $`N>0`$ by the
divisibility. The nonconstant candidates $`1+q+q^{-1}`$ and
$`1+q+q^{-1}+q^2+q^{-2}`$ change sign between these two points.
Thus $`N=1`$ and $`\Pi`$ is integral.

Adjoin $`s`$ with $`s^2=q`$ for the rest of the proof, using $`s`$ here
as a formal variable. Choose a primitive eigenvector $`u`$ over
$`\mathbb Z[s,s^{-1}]`$ for eigenvalue $`s^m`$. Its row $`\bar u^T J`$
is primitive too. Otherwise an irreducible divisor of $`h`$ divides
the first two entries of $`u`$ after applying the involution. Reducing
the eigenvector equation modulo this divisor gives $`s^m=1`$ since
$`M`$ fixes $`e_3`$ there. This is impossible by the factors of $`h`$.

Now the projection onto $`u`$ satisfies

```math
\frac{u\bar u^T J}{\langle u,u\rangle}
=\frac{(I+s^{-m}M)(I-\Pi)}2.
```

Hence $`\langle u,u\rangle`$ divides two. It is symmetric and positive
where $`C=0`$ and $`J=I`$, so it is one or two. The vector $`u(-s)`$
belongs to the other eigenline, so $`\langle u(s),u(-s)\rangle=0`$.
Modulo two the vectors coincide. This proves $`\langle u,u\rangle=2`$.

Write $`u=a+s b`$ over $`\Lambda`$. Taking even and odd parts of the
last two inner products shows $`a,b`$ are orthonormal. Both are
orthogonal to $`v`$. Moreover $`Ma=q^{(m+1)/2}b`$ and $`M^2a=q^m a`$.
The columns $`a,Ma,v`$ thus give $`G`$ preserving $`J`$. Its determinant
times its conjugate is one, so it is invertible over $`\Lambda`$.
In this basis $`M`$ has the asserted form. $`\square`$

## The remaining orbit question

It suffices to reach the line of $`v`$ from $`e_3`$ using just

```math
A(U),\quad A(T),\quad Z,\quad P
```

and their inverses. Indeed, conjugate by such a word. The resulting
matrix fixes $`e_3`$ and acts on the first two coordinates by a
two-dimensional integral unitary matrix. Each column there has just
one nonzero entry, a signed power of $`q`$. To see this, the constant
coefficient of its squared norm is the sum of the squares of all
integer coefficients in the column.

At one, $`v(1)=\pm e_3`$. In fact $`P v(1)=v(1)`$ gives $`x(1)=y(1)`$
and $`N(1)=1`$ gives $`z(1)^2-16x(1)^2=1`$. A conjugating word in
the indicated generators specializes to $`Z(1)^r P^j`$. Preserving
the third line forces $`r=0`$ since the third entries of both
$`u_r(1)`$ and $`u_{r+1}(1)`$ must vanish. Thus the conjugated matrix
still specializes to $`P`$ and the signs are positive. Restoring the
scalar gives the matrix of $`U^a T^{m-a}\Delta`$ for some $`a`$.
Here $`P`$ in the conjugator lifts to $`\Delta`$ up to a scalar.

By the Burau faithfulness result [[1]][ref] this would be a conjugacy
of braids, giving an unknot as before. The proposition supplies a
unitary conjugator. Membership of the line in the specified orbit
remains open in this argument.

## A finite calculation

Run `uv run scripts/0005/check_lift_heights.py`. The [checker][script]
solves (1) for $`5\le n\le10`$ and $`k\ge5`$. It keeps one sign sequence
up to cyclic shift and the normalization of $`s`$. For $`\kappa=1`$ the
shift flips the sign moved through $`\Delta`$ and simultaneous negation
is allowed. For $`n=5`$ five agreements would force $`|s|=5`$.

After imposing the sum and, where applicable, (2), the free
variables $`v`$ are integers. Unit pivot coefficients are checked
explicitly. Exclude the linear forms that would make a power at a
sign change zero.

For each sign pattern, expand (1) into terms $`c_j q^{a_j(v)}`$ with
affine $`a_j`$. Grouping by linear part, the checker first divides out
$`(q+1)^2(q^2+1)`$ and also $`q^2+q+1`$ for $`\kappa=0`$. It checks
each division exactly. Use the [residue test][residue] modulo 16.
Within each bucket of exponents equal modulo 16, every exact solution
must satisfy **all** the moment equations

```math
\sum_{j\text{ in the bucket}} c_j a_j(v)^r=0,\qquad r\ge0.
```

This holds because the terms must cancel at each exact exponent.
Use degrees zero and one first. Then try degrees two, three and four,
multiplying earlier equations by coordinates to raise their degree.
Use an extra coordinate equal to one to homogenize. If the rational
span of these rows contains a product of excluded forms, a nonzero
constant, or the sum of the squares of the excluded forms, the
bucket conditions are inconsistent with reduction.
This is an exact linear algebra test on the coefficients of the
polynomials. The script stores each coefficient divided by the number
of distinct orderings of the monomial's indices.

| $`n`$ | Sign and fold cases | After degree one | After degree four |
| ---: | ---: | ---: | ---: |
| 6 | 2 | 0 | 0 |
| 7 | 1 | 18 | 0 |
| 8 | 16 | 1,536 | 0 |
| 9 | 7 | 11,052 | 0 |
| 10 | 78 | 280,368 | 0 |

The residue counts use the [C++ filter][filter] during lifting.
The `--python` option defers the linear equations until the final
modulus. No residue survives the moment tests. Together with the
argument for $`k\le3`$ this proves the theorem. $`\square`$

## References

1. Vasudha Bharathram, Joan S. Birman and Tara E. Brendle, “The Burau
   representation of the braid group is faithful for $`n=4`$,”
   [arXiv:2607.05283v2][burau].

[ref]: #references
[sparse]: ../scripts/0005/check_sparse_lifts.py
[solver]: ../scripts/0005/twist_lattices.py
[single]: jones-unknot-conjecture.md#lifts-of-a-single-power
[blocks]: jones-unknot-conjecture.md#blocks-for-alternating-stretches
[script]: ../scripts/0005/check_lift_heights.py
[filter]: ../scripts/0005/twist_residues.cpp
[residue]: jones-braid-powers.md#covering-the-solutions
[burau]: https://arxiv.org/abs/2607.05283v2
