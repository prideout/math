# Writhe five and the folded braid

- [The earlier approach](#the-earlier-approach)
- [The signature](#the-signature)
- [Alternating powers at writhe five](#alternating-powers-at-writhe-five)
- [Three pairs of powers](#three-pairs-of-powers)
- [Lifting the folded braid](#lifting-the-folded-braid)
- [Beyond the unitary arc](#beyond-the-unitary-arc)
- [References](#references)

## The earlier approach

The [tenth-root argument](jones-unknot-conjecture.md#a-tenth-root-of-unity)
excludes every four-braid of writhe five closing to a knot with Jones
polynomial $`1`$. This appendix records what can be proved by the earlier
strategy of first constraining the folded three-braid. Several of these
tests, including the lift criterion, also apply at other writhes.

1. Signatures and exact trace tests exclude the six candidates in [1].
   A mixed fold must have at least three alternating pairs of powers.
   For exactly three pairs the discriminant leaves just $`34`$ classes up
   to cyclic rotation and reversal, with no assumed word length bound.
2. A signature jump eliminates ten of these classes. An exact criterion
   for a lift with $`V_K(-1)=1`$ eliminates another fifteen. The remaining
   nine each pass the trace inequality on the whole unitary arc and have
   such a lift.
3. Following an eigenline beyond the arc eliminates one more class. The
   other eight illustrate why it helps to test both matrices together
   at a single root of unity.

### Notation

Use the [two traces](jones-unknot-conjecture.md#the-two-traces) of a
four-braid of writhe $`w`$ closing to a knot $`K`$. Write $`A`$ for its
reduced Burau matrix and $`B`$ for that of its fold, obtained by replacing
$`\sigma_3`$ with $`\sigma_1`$. The $`j`$th generator of $`A`$ replaces
row $`j`$ of the identity by the corresponding row below.

```math
(-t,1,0),\qquad(t,-t,1),\qquad(0,t,-t).
```

For $`x=e^{i\theta}`$, set $`t=x^2`$, $`d=x+x^{-1}`$, $`g=d^2-1`$ and
$`f=d^4-3d^2+1`$. We use the trace formula

```math
d V_K(t)=x^w(f+g\operatorname{tr} A+\operatorname{tr} B). \qquad (1)
```

On $`0<\theta<\pi/4`$, $`A`$ is unitary in a basis with Gram matrix
$`G`$ having diagonal $`d`$, adjacent entries one and other entries zero.
Thus for $`z=\operatorname{tr} A`$ and $`u=\det A=(-t)^w`$ we have

```math
D(z,u)=|z|^4-8\operatorname{Re}(\bar u z^3)+18|z|^2-27\le0. \qquad (2)
```

The same test applies after multiplication by a unit scalar, with the
trace and determinant adjusted accordingly.

## The signature

Suppose now that $`w=5`$ and $`V_K=1`$. We first show that the signature
$`\sigma(K)`$, the signature of a symmetrized Seifert matrix, is zero.

Let $`a=\operatorname{tr} A`$ and $`b=\operatorname{tr} B`$. Since
$`b=-t^5\bar b`$, combining (1) with its complex conjugate eliminates
$`b`$. The reduced Burau formula [1, (2.4)] then gives the symmetric
Alexander polynomial

```math
\Delta_K(t)=\frac{1-a-t^5\bar a+t^5}{t(1+t+t^2+t^3)}
 =1-(2-t-t^{-1})(2-t^2-t^{-2}).
```

In particular $`\Delta_K(-1)=1`$, so the symmetrized Seifert matrix is
even and unimodular. Its signature is divisible by eight [2]. On the
other hand $`|\sigma(K)|\le\mathrm{span}\,\Delta_K=6`$. To see this,
for a Seifert matrix $`S`$ follow the Hermitian form
$`(1-t)S+(1-\bar t)S^T`$ along the upper unit semicircle from $`1`$ to
$`-1`$. Its signature starts at zero since $`S-S^T`$ is nonsingular and
skew-symmetric. Away from $`1`$ the signature can change only at roots of
$`\Delta_K`$, by at most twice the multiplicity. At most three roots lie
on the open upper semicircle by conjugation. Thus $`\sigma(K)=0`$.

The closure of the folded braid has signature within one of $`\sigma(K)`$.
Here we use the checkerboard argument of Feller [3, Sec. 3]. Color the
unbounded region white. The Goeritz matrix is the signed Laplacian of
the white regions joined across crossings, with the unbounded region
deleted. Folding identifies the innermost region with the unbounded one,
so it deletes one more row and column. The correction to the matrix
signature is the same signed count of outer generators before and after
folding. This argument allows negative letters too, since switching a
crossing reverses the corresponding signs on both sides. Interlacing gives
the claimed bound.

### An exact test at writhe five

**Theorem.** At writhe five, $`V_K=1`$ implies $`|b(-1)|\ge184`$.

*Proof.* Put $`F=(\sigma_1\sigma_2)^3`$, $`L=\sigma_1`$ and
$`R=\sigma_2^{-1}`$. By the three-braid normal forms in [4, Sec. 2],
the folded braid is conjugate to $`F^k W`$ for a word $`W`$ in $`L,R`$.
The periodic forms have writhe divisible by two or three, so are absent.
If the letter counts are $`p,q`$ then $`6k+p-q=5`$.

For $`p,q>0`$, Erle's signature formula [4, Theorem 2.6] gives
$`q-p-4k=2k-5`$, so $`k=2`$ or $`3`$. For a single letter type the
signature is still $`2k-5`$ for odd $`k`$, and for even $`k`$ one adds
$`\operatorname{sgn}(5-6k)`$. Only $`F^3R^{13}`$ survives in this case.

In the reduced Burau representation $`F`$ acts by $`t^3 I`$. At
$`t=-1`$ the matrices of $`L,R`$ are

```math
\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
\begin{pmatrix}1&0\\1&1\end{pmatrix}.
```

Thus $`|b(-1)|`$ is the trace of the product for $`W`$. It is at least
$`2+pq`$, since expanding each factor as identity plus a matrix unit gives
a contribution of one for every mixed pair. This makes the search up to
trace $`184`$ finite.

For each word, evaluate $`b`$ and use (1) to predict
$`a=(t^{-2}+t^{-3}-f-b)/g`$. Discard the word if $`D(a,-t^5)>0`$.
The [exact calculation](../scripts/0005/check_four_braids.py) counts
words up to cyclic rotation. The columns give the numbers left after
successive tests at $`s=t+t^{-1}`$.

| $`k`$ | Initial | $`s=4/3`$ | $`s=1/2`$ | $`s=12/7`$ |
| :---- | ------: | --------: | --------: | ---------: |
| 2     |      78 |        10 |         6 |          2 |
| 3     |      41 |         6 |         5 |          0 |

All arithmetic uses rational pairs $`r+vt`$ with $`t^2=st-1`$. The two
survivors are $`L^2RLR^7LR^3`$ and $`L^2R^3LR^7LR`$. Both give trace
$`184`$, proving the bound. $`\square`$

The six words listed after (4.31) of [1] have traces at $`-1`$ equal to
$`-122,22,28,-26,-8,-8`$ in order. This excludes even other folded braids
with those same traces.

## Alternating powers at writhe five

Write a mixed folded word, up to cyclic rotation, as

```math
F^k W=F^k L^{a_1}R^{b_1}\cdots L^{a_j}R^{b_j},
\qquad a_i,b_i>0.
```

The trace bound leaves infinitely many words. We can exclude two infinite
families by using different parts of the unit circle.

**Theorem.** Under the same hypotheses, $`j\ge3`$. If $`k=3`$, at least
one exponent in $`W`$ is at least $`21`$.

### A short interval

Keep $`t=e^{2i\theta}`$, and put $`\phi=\pi/2-\theta`$,
$`r=2\cos\phi`$ and $`im=x^{-5} b`$. We first need the inequality

```math
m>1\quad\text{if}\quad
4\pi/11\le\phi\le3\pi/8. \qquad (3)
```

It follows from (2) by a polynomial sign check. On this interval
$`3/4\le r\le6/7`$. As before, $`u=-x^{-5}`$ and
$`gz=du^2+fu-im`$. For easy replication, write

```math
d^2=4-r^2,\qquad U_0=r^4-3r^2+1,\qquad V_0=r^5-5r^3+5r.
```

Then $`2x^5=dU_0+iV_0`$, and $`P=(2g)^4D(z,u)`$ is a polynomial in
$`r,m`$ of degrees at most $`44,4`$. Substitute
$`r=(3/4+6s/7)/(1+s)`$ and $`m=1-h`$. All $`225`$ coefficients of
$`(1+s)^{44}P`$ in $`s,h`$ are positive. The
[verification](../scripts/0005/check_folded_powers.py) uses exact
interpolation on $`0\le s\le44`$, $`0\le h\le4`$ at integers. Thus
$`m\le1`$ would give $`D>0`$, including at the upper endpoint by the
leading coefficients.

### Excluding one or two pairs of powers

Multiply the Burau matrices of $`L,R`$ by $`i/x,-ix`$, respectively, to
obtain determinant-one matrices $`U,V`$. Then

```math
\operatorname{tr}U=\operatorname{tr}V=r,\qquad
\operatorname{tr}(UV)=r^2-1,\qquad
m=(-1)^{k+1}\operatorname{tr} W(U,V).
```

Suppose $`W=L^aR^bL^cR^e`$, allowing zero exponents for one pair. Write
$`p=a+c`$, $`q=b+e`$, $`N=p+q`$, $`C_n=\cos(n\phi)`$,
$`A_0=1/(2\sin^2\phi)`$, $`B_0=2-A_0`$. Then

```math
(-1)^{k+1}m=B_0 C_N + A_0 C_{q-p}
 -A_0 B_0(C_{a-c}-C_p)(C_{b-e}-C_q). \qquad (4)
```

This follows by substituting
$`U^n=C_n I+\sin(n\phi)(U-C_1 I)/\sin\phi`$ and likewise for $`V`$.
Equivalently, both sides obey the same second-order recurrence in each
exponent, so it suffices to check exponents zero and one.

- If $`k=2`$, then $`q-p=7`$. If $`N\phi`$ is a multiple of $`2\pi`$,
  then $`C_p=C_q`$ with absolute value $`H=|\cos(7\phi/2)|`$. Bounding
  the product in (4) by $`(1+H)^2`$ gives
  $`m\le2-(B_0-A_0 H)^2\le1`$, since $`H\le-C_2`$ throughout (3).
  Hence the interval in (3) contains no $`2\pi l/N`$ for integer $`l`$.
  In particular $`N<176`$.
- If $`k=3`$, then $`q-p=13`$. If any exponent $`n`$ has
  $`n\phi\in\pi\mathbb Z`$, one factor in the product vanishes, giving
  $`m\le B_0+A_0 C_{13}\le1`$, since $`C_{13}\le C_2`$ throughout (3).
  This excludes a single pair. Every exponent in two pairs must be below
  $`88`$.

For the two cosine comparisons, at $`\phi=4\pi/11`$ equality holds.
From there $`|\cos(7\phi/2)|`$ decreases while $`-C_2`$ increases, and
$`2\phi\le13\phi-4\pi\le\pi`$.

The same script checks the finite remainder. Swapping $`a,c`$ or $`b,e`$
does not affect (4). After the exclusions above there are $`11\,271`$
and $`4\,091`$ cases for $`k=2,3`$, respectively. Every one violates
(2) at one or more of the following rational values of $`r`$.

```math
3/4,\quad 6/7,\quad 2/3,\quad 1,\quad 6/5,\quad
9/10,\quad 13/10,\quad 4/5,\quad 1/2.
```

### A signature jump

For the second assertion we use Yanagida's formula for jumps of the
Levine–Tristram signature [5, Theorem B]. This is the signature of the
Hermitian form used above as $`t`$ traverses the upper semicircle.

Here $`\Delta_K=1-d^2(4-d^2)^2`$. Its two simple roots on this arc
correspond to the two positive roots of $`d^3-4d+1=0`$. Both have
$`t^4\ne1`$. Up to a positive factor and a diagonal change of basis,
$`-i\Omega`$ in [5, (4.4)] is our tridiagonal Gram matrix $`G`$.
For a simple eigenvalue $`e^{i\psi}`$ of $`A`$ passing through $`1`$,
with eigenvector $`v`$, the half-jump thus has sign

```math
-\operatorname{sgn}(\psi')\operatorname{sgn}(v^*Gv).
```

Indeed the jump form in [5] is $`v^*\Omega A'v`$. Differentiating the
eigenvector equation cancels the terms in $`v'`$ since $`A`$ preserves
$`\Omega`$. Derivatives here use increasing $`\theta`$.

At the first root $`G`$ is positive definite. At $`\theta=0`$ the
eigenvalues are $`i,-1,-i`$ since the braid permutes the strands in a
four-cycle. Until the first root, the eigenangles in $`(0,2\pi)`$ sum to
$`3\pi+10\theta`$ by the determinant. The root occurs after
$`\theta=\pi/10`$ and before $`\pi/4`$. Thus the sum exceeds $`4\pi`$
when one angle reaches an endpoint. It must reach $`2\pi`$ from below,
and simplicity gives $`\psi'>0`$. The jump is negative. Since the
ordinary signature is zero, the second jump must be positive.

**Claim.** At the second root, $`m<2`$. Put $`E=ix^5`$. One eigenvalue
is $`1`$. The others have product $`E^2`$, so write their sum as $`E h`$.
By (1),

```math
gh+m=(f+g)\sin(5\theta)-d\sin(10\theta).
```

Here $`0.254<d<0.255`$, by substitution in the cubic. Thus
$`0.127<\phi<0.128`$. Both sines are positive and $`f+g=d^2(d^2-2)<0`$.
If $`m\ge2`$, then $`-1<g<0`$ gives $`h>2`$. The other two eigenvalues
are then $`E`$ times distinct positive reciprocal numbers. Their eigenvectors
are isotropic for $`G`$ and span a plane of signature $`(1,1)`$. Since
$`G`$ has signature $`(2,1)`$, the eigenline at $`1`$ is positive.

Differentiate $`\det(I-A)=x^5d(d^2-2)\Delta_K`$ at this root. Canceling
$`x^5`$ gives

```math
\psi'(2\operatorname{Re}E-h)=d(d^2-2)\Delta_K'.
```

Both the parenthesis and the right side are negative, so $`\psi'>0`$.
This would give another negative jump, proving the claim.

### A long power is necessary

Suppose $`k=3`$, so $`m=\operatorname{tr}W(U,V)`$. Evaluate at the
second root. The trace of a word in two determinant-one matrices depends
only on the three traces above, by Cayley–Hamilton. We can therefore use
the following real matrices, which have those traces. Choose $`h>1`$
with $`h+h^{-1}=1/\sin\phi`$ and put

```math
J=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
U=\begin{pmatrix}\cos\phi&h\sin\phi\\-\sin\phi/h&\cos\phi\end{pmatrix},
\qquad V=JUJ.
```

Each pair $`U^aV^b`$ is $`(U^aJ)(U^bJ)`$. For $`1\le n\le20`$,
$`U^nJ`$ takes the cone of positive first coordinate and slope in
$`[-1/2,9/4]`$ strictly inside itself. Indeed, writing $`c=\cot(n\phi)`$,
the new slope of a vector of slope $`s`$ is

```math
\frac{c-s/h}{h+cs}.
```

Here $`h>7.7`$ and $`-1.6<c<8`$, since $`0.127<\phi<0.128`$ and
$`\pi-20\phi>0.58`$. These bounds give positive denominator and new
slope strictly between $`-1/2`$ and $`9/4`$.

If every exponent were at most $`20`$, the product would have strictly
positive entries in the basis of the two boundary rays. Its determinant
is one, so its diagonal entries have product greater than one and its
trace exceeds two. This contradicts the claim. $`\square`$

## Three pairs of powers

We can classify the next case without a length assumption. The issue is
that the higher powers oscillate too rapidly for a fixed grid of angles.
For long words we instead test angles spaced in proportion to $`1/p`$,
where $`p`$ counts the occurrences of $`L`$.

**Theorem.** Write

```math
W=L^a R^b L^c R^d L^e R^f,\qquad
p=a+c+e,\quad q=b+d+f=p+\ell,\quad \ell=6k-5.
```

Take positive exponents and $`k=2,3`$. Up to cyclic rotation and reversal,
exactly $`24`$ and $`10`$ words, respectively, pass (2) on the whole
unitary arc. For $`k=3`$ every exponent in this list is at most $`14`$,
so the signature jump rules out this entire case.

The [checker](../scripts/0005/check_three_pairs.py) uses a
[C++ helper](../scripts/0005/three_pairs.cpp) for the large finite searches.
Run `uv run scripts/0005/check_three_pairs.py`. The proof has three steps.

1. When $`p\ge2000`$, some two or four large powers have nearly the same
   exponent. A finite subdivision proves this for all lengths at once.
2. Shorten those powers together until one disappears. On a fine grid
   the trace stays unchanged. A quantitative version of the two-pair
   argument gives a contradiction between grid points.
3. For $`p<2000`$, sieve the exponents modulo powers of two. Certify the
   surviving words on the whole arc by polynomial sign checks.

### Two tests for the trace

Identify determinant-one unitary matrices of size two with unit
quaternions, whose trace is twice the real part. We may take

```math
U=\cos\phi+\mathbf i\sin\phi,\qquad
V=\cos\phi+(\mathbf i\cos\alpha+\mathbf j\sin\alpha)\sin\phi,\qquad
\cos\alpha=1-\frac1{2\sin^2\phi}.
```

These give the required traces of $`U,V,UV`$. A power multiplies $`\phi`$
in the sine and cosine while leaving the axis fixed. Reversing the word
preserves its trace, since reflection in the $`\mathbf i,\mathbf j`$ plane
reverses the order of quaternion multiplication and fixes both factors.

Here are the two tests used for long words. They follow by the same
positive-coefficient check as (3), with $`r=2\cos\phi`$.

| Interval for $`r`$ | Necessary bound |
| :--- | :--- |
| $`[0.750,0.875]`$ | $`m>1`$ |
| $`[1.230,1.415]`$ | $`m<0.60`$ |

### Covering the long words

Normalize the three $`L`$ exponents by $`p`$ and the three $`R`$ exponents by
$`q`$, keeping the six coordinates in their original order. Call the result
$`v`$. Each triple lies in the unit simplex. The subdivision proves one of
the following alternatives for every word passing (2) with $`p\ge2000`$.

- Two opposite coordinates, three places apart, are both at least $`15/16`$.
- The four coordinates outside an opposite pair are all at least $`31/64`$.

To check this, fix the six exponents modulo eight. At the base angles
$`\phi_0=3\pi/8,\pi/4`$ these residues determine the product. Indeed, we
recover $`f`$ from the exact writhe after choosing representatives for the
first five exponents. Changing one representative by eight also changes
$`f`$ by eight up to sign, so the two scalar factors cancel. The same
argument works modulo $`M`$ at any multiple of $`\pi/M`$.

Test angles $`\phi=\phi_0+h/p`$ with $`h=i\pi/8`$. For the first base use
$`-240\le i\le36`$, for the second $`0\le i\le440`$. The angles stay in
the respective test intervals. Each phase changes from its base value
by $`h v_j`$ at an $`L`$ position or $`h(1+\ell/p)v_j`$ at an $`R`$ position.

Subdivide each simplex into four triangles by joining its edge midpoints,
and repeat. At level $`s`$ put $`n=2^s`$. In either triple the distance
from any point to its triangle's centroid is at most $`4/(3n)`$ in the
sum of absolute coordinate differences. This follows by checking the
three vertices.

Use the two centroids for $`v`$, the midpoint $`\ell/4000`$ for
$`\ell/p`$, and the base axis for $`V`$. The computed trace differs from
the true value of $`m`$ by at most

```math
2|h|\left(\frac{4(2+\ell/4000)}{3n}+
           \frac{\ell}{4000}+\frac{C}{2000}\right),
\qquad C=2,\ 6
```

for the two bases respectively, before rounding. Indeed, on the two
intervals of test angles $`|\alpha'|`$ is bounded by $`2/3`$ and $`2`$,
respectively, by differentiating the formula for $`\cos\alpha`$. There
are three $`V`$ factors. Changing a phase or an axis angle changes a unit
quaternion by at most the angular change. Telescoping the product adds
these bounds, and taking the trace costs a factor of two.

Discard a cell if any test fails even with this error allowance. Stop
also if the coordinate minima throughout the cell already give one of
the two alternatives. Otherwise subdivide both triangles. At depth
$`11`$ no undecided cell remains.

| $`k`$ | Initial classes mod $`8`$ | Cells excluded | Cells to shorten |
| :--- | ---: | ---: | ---: |
| 2 | 848 | 7,696,314 | 1,274 |
| 3 | 782 | 8,571,700 | 1,357 |

### Shortening the powers

In the indicated set of two or four positions let $`J`$ be the smallest
**original** exponent. Subtract $`J`$ at all those positions. This preserves
$`q-p`$. At every multiple of $`\pi/J`$, the removed powers are equal scalar
matrices whose product is the identity. A zero exponent lets us combine
neighbors cyclically, leaving at most two pairs.

Write $`N'`$ for the shortened length and $`m_*`$ for its normalized trace.
The alternatives give, respectively,

```math
J\ge15p/16,\quad N'\le p/8+\ell,\qquad\text{or}\qquad
J\ge31p/64,\quad N'\le p/16+\ell.
```

Thus $`J\ge969`$ and $`(N'+8)/J<0.152`$. On the unitary arc,
$`|m_*''|\le2(N'+8)^2`$. Indeed, differentiating the axis gives
$`|\alpha'|\le2`$ and $`|\alpha''|\le8`$. For a power $`V^b`$ the first
and second derivative norms are at most $`b+4`$ and $`(b+4)^2`$, since
the second costs at most $`b^2+4b+12`$. For $`U^a`$ they are $`a,a^2`$.
Use the product rule and the fact that at most two $`V`$ powers remain.

Between consecutive grid points, linear interpolation of $`m_*`$ has
error at most

```math
\frac18\left(\frac{\pi}{J}\right)^2\,2(N'+8)^2<0.06.
```

We find a violation by more than $`0.06`$ at an interior angle such that
the same trace bound applies at both neighboring grid points. This is
impossible since $`m_*=m`$ at those points.

- For $`k=2`$ and $`N'\ge400`$, choose $`0.371\pi\le\phi\le0.376\pi`$ with
  $`N'\phi\in2\pi\mathbb Z`$. The estimate from (4) gives
  $`m_*\le2-(B_0-A_0 H)^2<0.94`$ since $`A_0<0.60`$ and $`H<0.60`$.
- For $`k=3`$ and any remaining exponent $`b\ge200`$, take $`b\phi`$
  divisible by $`\pi`$ on the same interval. Then
  $`m_*\le2-A_0(1-C_{13})<0.94`$, since $`A_0>0.58`$ and $`C_{13}<-0.84`$.

In both cases $`0.759<r<0.790`$. A step of $`\pi/J`$ changes $`r`$ by
less than $`0.0066`$, so the lower bound $`m>1`$ applies at the neighbors.
For the finite remainder, the checker tries multiples of $`\pi/1024`$.
It uses the two test intervals and five more verified the same way,
always reserving $`0.0066`$ at both ends of the interval in $`r`$ and
$`0.06`$ in the trace. It finds a violation for all $`681\,153`$ and
$`1\,335\,152`$ cases respectively, including zero exponents.

### The finite search

Start again with the classes modulo eight. Double $`M`$ successively up to
$`8192`$. At each step lift the first five residues in all $`32`$ ways and
recover the sixth from the writhe. Use the least **positive** representative
of each residue to check that the two sums can still be below $`2000`$ and
$`2000+\ell`$, respectively. Test the seven intervals at the new angles
$`i\pi/M`$ on the unitary arc. Once $`M\ge2048`$, each residue has at most
one possible exponent. The last two doublings add test angles.

| $`k`$ | Mod $`2048`$ | Mod $`8192`$ | After symmetries | Whole arc |
| :--- | ---: | ---: | ---: | ---: |
| 2 | 234 | 190 | 186 | 24 |
| 3 | 51 | 50 | 50 | 10 |

The checker rejects each remaining failure at a rational $`r`$ of
denominator at most $`16`$. For each success it proves positivity of
$`-(2g)^4D`$ over $`0\le r^2\le2`$. For length $`N`$ here this is a
polynomial of degree at most $`2N`$ in $`r^2`$ by (2) and the recurrence
for the folded trace. Substitute $`r^2=2s/(1+s)`$ and clear
$`(1+s)^{2N}`$. Where the coefficients are not yet all positive, halve
the interval and repeat. At most six halvings suffice. $`\square`$

### Arithmetic of the check

The polynomial tests are exact. For the grid and the subdivision the
checker uses integers scaled by $`S=2^{26}`$. Here are the rounding bounds
so that the exclusions can be reproduced.

- The sine table reduces to $`[0,\pi/2]`$ and uses the Taylor polynomial
  through degree $`19`$. The next term is below $`10^{-15}`$. Truncating
  $`\pi`$ and the successive terms at $`15`$ decimal places adds less
  than $`10^{-13}`$ overall, since each recurrence multiplier is below
  $`1/2`$. Each scaled sine is therefore within one unit. The grid checks
  allow two units in $`r`$.
- The scaled axis coordinates are within four and five units respectively
  by the formula for $`\cos\alpha`$ and the integer square root. Each
  factor then has norm error below $`12/S`$, and truncating a product
  costs at most $`2/S`$. The trace error is at most
  $`2((1+14/S)^6-1)<0.0001`$, the grid allowance.
- In the subdivision we also round each of the three $`R`$ phase shifts
  by less than $`\pi/49152`$. The resulting total trace error, including
  arithmetic, is below $`0.001`$. The code rounds all exclusion thresholds
  outwards and uses $`22/7`$ as an upper bound on $`\pi`$.

## Lifting the folded braid

One can solve the realization problem exactly at $`t=-1`$. Fix a
three-braid of odd writhe $`w`$. By a *lift* we mean a four-braid
folding to it. Write $`B=B(-1)`$ for its two-dimensional matrix, and put

```math
D=2-\operatorname{tr}B,\quad
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad
Q(u)=u B J u^T,\quad \eta=(-1)^{(w-3)/2}.
```

**Theorem.** There is a lift closing to a knot with $`V_K(-1)=1`$ if and
only if some integral row $`u=(x,y)`$ satisfies

```math
Q(u)\equiv\eta-D\pmod{2D}. \qquad (5)
```

For $`D=0`$ read the congruence as equality.

*Proof.* Use the basis $`e_1,e_2,e_1+e_3`$ and set $`s=t+1`$. Write
$`e=(1,1)^T`$. The last column to first order and the other columns to
constant order take the form

```math
A=
\begin{pmatrix}
 B+O(s)&s((I-B)e-2BJ u^T)+O(s^2)\\[2pt]
 u+O(s)&1-s(2z+ue)+O(s^2)
\end{pmatrix}.
```

Indeed the three generators give $`(u,z)=(0,0),(0,0),((0,-1),1)`$
from the rows above. Multiplication gives the rule

```math
(B,u,z)(C,v,h)=(BC,uC+v,z+h+uC J v^T).
```

It follows that $`z`$ is odd exactly when $`u\ne0`$ modulo two. Over
$`\mathbb F_2`$ the indicator of a nonzero row is $`x+y+xy`$, which is
invariant under invertible matrices and has polar form $`J`$.

Conversely, all such pairs occur. Lifting with only the first two
generators gives $`(u,z)=(0,0)`$. Append braids that fold to the identity.
The braid $`\sigma_1^{-1}\sigma_3`$ gives $`u=(0,-1)`$, and conjugation by
a half twist gives the other coordinate up to sign. Their commutator
changes $`z`$ by two up to sign while fixing $`u`$.

Expanding the block determinant gives

```math
\det(I-A)=2s(Dz+Q(u))+O(s^2)
```

since $`\operatorname{adj}(I-B)B=B-I`$. For a knot this coefficient
is $`2\eta V_K(-1)`$. Indeed, the Burau formula gives
$`\det(I-A)=t^{(w-3)/2}(1+t)(1+t^2)\Delta_K`$, and the symmetric
Alexander and Jones polynomials agree at $`-1`$ by their skein relations.

The matrix $`B`$ modulo two is a transposition in
$`\mathrm{SL}_2(\mathbb F_2)\cong S_3`$ by odd writhe. Thus $`D`$ is
even. If $`Dz+Q(u)=\eta`$, then $`uB,u`$ are independent modulo two.
In particular $`u`$ is nonzero, so $`z`$ is odd. Also $`A(-1)^2`$ is
nonidentity modulo two by its bottom row. The matrices at $`-1`$ modulo
two are the same as at $`1`$, where they represent permutations.
Thus the braid permutation has order greater than two and, being odd,
is a four-cycle. Hence the equation gives a knot. Solving it for an odd
$`z`$ gives exactly (5). $`\square`$

### Examples

The two trace-$`184`$ words satisfy (5) with $`u=(5,-3),(3,3)`$,
respectively. The [explicit lifts](../scripts/0005/check_lifts.py)
given by the proof have $`V_K(-1)=1`$ and $`V_K(4)\equiv70,8\pmod{101}`$,
respectively. Thus matching the value at $`-1`$ alone is insufficient.

For $`F^2 LR^4L^2RL^2R^7`$ the coefficient check above verifies (2)
on the whole arc, using $`(1+s)^{54}`$ to clear denominators. Yet

```math
B=\begin{pmatrix}317&43\\258&35\end{pmatrix},
\qquad D=-350,\qquad Q(u)\equiv2(x+3y)^2\pmod5.
```

This cannot equal $`-1`$ modulo five. Thus the lift condition detects an
obstruction invisible to the unitary trace test.

More generally, a mixed word $`W`$ cannot be a proper power. Otherwise
$`W=H^n`$ with $`n>1`$ odd by writhe. Let $`C`$ be the matrix of $`H`$
at $`-1`$, so $`\operatorname{tr} C>2`$. Put $`E=(-1)^k C`$, so that
$`B=E^n`$. Writing $`n=2j+1`$, the matrix

```math
E^{-j}+\cdots+I+\cdots+E^j
=\left(1+\sum_{i=1}^j\operatorname{tr}(E^i)\right)I
```

is an integer scalar of absolute value greater than one, since the
absolute traces grow by a factor greater than two at every step.
Multiplying by $`E^j(E-I)`$ gives $`B-I`$, so this scalar divides
both $`D`$ and every $`Q(u)`$. That contradicts (5).

### The nine three-pair folds passing the lift test

Of the $`24`$ three-pair classes with $`k=2`$ passing (2), fifteen fail
(5) already modulo $`5`$, $`7`$ or $`19`$. The checker above enumerates the
residues for these small primes and gives the following witnesses for
the rest. The middle column lists the exponents in $`L^aR^bL^cR^dL^eR^f`$.

| $`\operatorname{tr}B`$ | $`(a,b,c,d,e,f)`$ | $`u`$ |
| ---: | :--- | :--- |
| 184 | $`(1,1,2,3,1,7)`$ | $`(0,3)`$ |
| 244 | $`(1,2,1,3,2,6)`$ | $`(3,-1)`$ |
| 274 | $`(1,3,2,4,1,4)`$ | $`(9,-2)`$ |
| 1504 | $`(1,7,6,1,2,8)`$ | $`(1,11)`$ |
| 2308 | $`(2,1,3,4,4,11)`$ | $`(24,-11)`$ |
| 2368 | $`(1,7,8,1,2,10)`$ | $`(9,-5)`$ |
| 2848 | $`(2,1,3,7,4,8)`$ | $`(21,-8)`$ |
| 4264 | $`(1,4,8,4,2,10)`$ | $`(29,21)`$ |
| 5368 | $`(1,7,13,1,2,15)`$ | $`(24,7)`$ |

Cyclic shifts conjugate the braid. Reversing the word exchanges the
diagonal entries of $`B`$ at $`-1`$ and leaves the off-diagonal entries
fixed, as is seen by transposing and interchanging the coordinates.
Thus $`(x,y)\mapsto(-x,y)`$ preserves solvability of (5). In particular
the two trace-$`184`$ words above represent a single row.

Even the longest of these words has only $`39`$ letters outside $`F^2`$.
This bounds the length of the **fold** in this case. The kernel of folding
still permits arbitrarily long lifts.

## Beyond the unitary arc

**Proposition.** The trace-$`2308`$ row cannot come from a four-braid
with $`V_K=1`$. This leaves eight classes under the tests in this appendix.

At $`\theta=\pi/4`$ the Gram matrix $`G`$ acquires a one-dimensional
kernel. For larger $`\theta`$ its signature is $`(2,1)`$. Each generator
still preserves the form, by the same matrix identity as before.
We follow the eigenline that is the kernel at $`t=i`$.

Write $`a=\operatorname{tr}A`$ as predicted by (1) and put

```math
F(v)=\frac{\det(e^{2iv}I-A)}{2x^5e^{3iv}}
=\cos(3v-5\theta)-\operatorname{Re}(ax^{-5}e^{iv}).
```

The characteristic polynomial formula holds by continuation. For
$`\pi/4<\theta\le\arccos(2/3)`$ we have

```math
F(0)=d(d^2-2)\Delta_K/2>0,\qquad F(\theta/2)<0.
```

The first inequality uses $`\Delta_K=1-d^2(4-d^2)^2<0`$. The second
is a polynomial test given below.

On $`0<v\le\theta/2`$ we have

```math
\frac{d^2}{dv^2}\frac{F(v)}{\sin v}
=2F(0)\frac{\cos v}{\sin^3 v}-8\sin(5\theta-2v)>0
```

since $`\pi<4\theta\le5\theta-2v<2\pi`$. This strictly convex function
starts at $`+\infty`$ and ends negative. Thus there is precisely one
zero, and it is simple.

At $`t=i`$ this row gives $`m=0`$ and eigenvalues $`1,i,-1`$. The zero
just found must tend to $`v=0`$, since there is no other eigenvalue
on $`0\le2v\le\pi/4`$. Its eigenline therefore tends to the kernel
of $`G`$, fixed by every generator. The other two eigenlines span a
positive plane at $`t=i`$, so the distinguished line is negative just
afterwards. It stays negative. A simple unit eigenvalue of a matrix
preserving a nonsingular Hermitian form has a nondegenerate eigenline,
since that line is orthogonal to the other generalized eigenspaces.

At $`d=4/3`$, however, the discriminant (2) is **positive**. A negative
eigenline would have a positive definite invariant orthogonal complement,
forcing all three eigenvalues to have modulus one. This is a contradiction.

**Polynomial checks.** Write $`m=rH(r^2)`$, an odd polynomial from the
trace recurrence. Put $`C_j=\cos((2j+1)\theta/2)/\cos(\theta/2)`$, so
$`C_0=1`$, $`C_1=d-1`$ and $`C_{j+1}=dC_j-C_{j-1}`$. By (1),

```math
\frac{g F(\theta/2)}{\cos(\theta/2)}
=gC_3-dC_9+fC_4-(2-d)H(4-d^2).
```

For $`W=L^2RL^3R^4L^4R^{11}`$ the checker verifies $`H(2)=0`$.
Substituting $`d=(4/3+17s/12)/(1+s)`$ and multiplying by $`(1+s)^{25}`$
gives all negative coefficients. This covers $`4/3\le d\le\sqrt2`$.
Finally the checker evaluates the discriminant polynomial from the
unitary test at $`r^2=20/9`$, giving $`22<(2g)^4D<23`$. $`\square`$

## References

1. Dmitriy Korzun, Elena Lanina, and Alexey Sleptsov, "Closed 4-braids and the
   Jones unknot conjecture," *Annales de l'Institut Henri Poincaré D* **13**(4)
   (2026), 711–746.
   [arXiv:2402.02553](https://arxiv.org/abs/2402.02553).
2. Stanislav Jabuka, "The signature of an even symmetric form with vanishing
   associated linking form,"
   [arXiv:1204.4965](https://arxiv.org/abs/1204.4965).
3. Peter Feller, "A sharp signature bound for positive four-braids,"
   [arXiv:1508.00418](https://arxiv.org/abs/1508.00418).
4. Dieter Erle, "Calculation of the signature of a 3-braid link,"
   *Kobe Journal of Mathematics* **16**(2) (1999), 161–175.
   [Full text](https://doi.org/10.24546/E0003685).
5. Koki Yanagida, "Blanchfield pairings from the Burau representation and
   the topological slice genus of positive 3-braid knots,"
   [arXiv:2612.02280](https://arxiv.org/abs/2612.02280) (2026).
