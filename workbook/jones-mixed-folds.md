# Mixed folds at writhe three

- [A finite list of folds](#a-finite-list-of-folds)
- [The trace test](#the-trace-test)
- [Bounding the powers](#bounding-the-powers)
- [The last six exclusions](#the-last-six-exclusions)
- [Reproducing the calculation](#reproducing-the-calculation)

## A finite list of folds

Fold a four-braid to a three-braid by identifying the two outer generators.
Write $`F=(\sigma_1\sigma_2)^3`$, $`L=\sigma_1`$ and $`R=\sigma_2^{-1}`$.
Consider the last of the
[four mixed cases](jones-unknot-conjecture.md#restrictions-on-the-fold).

**Theorem.** Suppose a four-braid of writhe three closes to a knot with
Jones polynomial one. Suppose its fold is conjugate to $`F^2W`$, with
$`W`$ a word in both $`L`$ and $`R`$.

1. $`W=L^pR^{p+9}`$ is impossible for every positive $`p`$.
2. If $`W=L^a R^b L^c R^e`$ with positive exponents, the tuple must be
   among the following nineteen, up to cyclic rotation and reversal.

```text
 1   4   1   7        1   4   2   8        1   5   2   7
 2   4   3  10        1   4   5  11        1   7   5   8
 2   8   5   8        1   7   8  11        2   5   7  13
 2   8   7  10        4   7   5  11        1   4   9  15
 2   5   9  15        5   4   6  16        2   8  10  13
 5   8   7  13        2   5  12  18        5   4   9  19
10   8  15  26
```

The bound concerns the fold. It allows arbitrary four-braid lifts.
The list gives necessary conditions only. We have no length bound on
$`W`$ with three or more pairs of powers.

The main step is to bound the exponents before starting a finite search.
At angles where one power acts by a scalar, the two-pair trace becomes a
one-pair trace. Two intervals of angles give incompatible constraints on
the residues of the word length modulo twice each large exponent.

## The trace test

Use the [Jones trace formula](jones-unknot-conjecture.md#the-two-traces)
with $`x=e^{i\theta}`$, $`t=x^2`$, $`d=x+x^{-1}`$ and $`g=d^2-1`$.
Write $`A,B`$ for the reduced Burau matrices of the four-braid and its
fold, of sizes three and two. Put

```math
\phi=\pi/2-\theta,\quad r=2\cos\phi,\quad
m=-i x^{-3}\,\mathrm{tr}\,B,\quad y=m/g.
```

Initially $`\pi/4<\phi<\pi/2`$, so $`0<r<\sqrt2`$ and $`g=3-r^2`$.
Normalize the matrices of $`L,R`$ to determinant one by multiplying by
$`i/x,-ix`$ respectively, obtaining $`U,V`$. Then
$`\mathrm{tr}\,U=\mathrm{tr}\,V=r`$ and $`\mathrm{tr}(UV)=r^2-1`$.
The word has $`p`$ copies of $`L`$ and $`p+9`$ copies of $`R`$ by writhe.
Since $`F`$ acts by $`t^3 I`$, we get $`m=\mathrm{tr}\,W(U,V)`$.

The condition $`V_K=1`$ gives
$`\mathrm{tr}(-t^{-1}A)=1+i x y`$ by the trace formula. The normalized
matrix $`-t^{-1}A`$ has determinant one. Apply the
[unitary discriminant](jones-unknot-conjecture.md#the-discriminant) to get

```math
D(r,y)=y^4-2r(7-2r^2)y^3+11(4-r^2)y^2-8ry-16\le0. \qquad (1)
```

Write $`C_j=2\cos(j\phi)`$ and $`N=2p+9`$. For one pair we have

```math
m=\frac{g C_N+C_9}{1+g}. \qquad (2)
```

For two pairs put $`a+c=p`$ and $`b+e=p+9`$. Then

```math
m=\frac{g C_N+C_9}{1+g}
-\frac{g(C_{c-a}-C_p)(C_{e-b}-C_{p+9})}{(1+g)^2}. \qquad (3)
```

These are the
[two-pair identities](jones-writhe-five.md#excluding-one-or-two-pairs-of-powers)
with the new central power and writhe. They also follow by the recurrence
$`C_{j+1}=rC_j-C_{j-1}`$ and $`U^2=rU-I`$, $`V^2=rV-I`$.
The same recurrence shows that $`m`$ is a polynomial in $`r`$ of degree
at most $`N`$, odd by the length of $`W`$.

### Two forbidden intervals

Whenever (2) holds, each of the following combinations contradicts (1).

| $`\phi/\pi`$ | $`\cos(N\phi)`$ |
| --- | --- |
| $`[3/10,7/20]`$ | $`\le-1/2`$ |
| $`[27/100,38/100]`$ | $`\le-\sqrt3/2`$ |

Here and below we use this [exact check](../scripts/0005/check_mixed_folds.py).
For the two rows take $`c_0=-1/2,-43/50`$ respectively and set

```math
u=2c_0 g+r^9-9r^7+27r^5-30r^3+9r,\qquad v=g(1+g).
```

We have $`y\le u/v`$ by (2). On the corresponding intervals of $`r`$,
enlarged to $`[0.900,1.180]`$ and $`[0.735,1.324]`$, the check gives
$`u<0`$ and $`v^4D(r,u/v)>0`$. For negative $`y`$, (1) increases as
$`-y`$ increases. This proves both exclusions.

They already rule out one pair. For $`N\ge27`$ the interval
$`[3N/10,7N/20]`$ has length greater than $`4/3`$, so it meets
$`[2/3,4/3]+2\mathbb Z`$. For the remaining lengths use the following
short check, which will also be useful with two pairs.

**Observation.** For every odd $`h\le33`$ with $`h>0`$ other than
$`1,5,7`$, there is an integer $`54\le j\le75`$ such that

```math
[h j/200,h(j+1)/200]\subset[5/6,7/6]+2\mathbb Z.
```

This is just the test $`1000\le 6hj\bmod 2400\le1400-6h`$.
Taking $`h=N`$ for $`11\le N\le25`$ gives the second forbidden interval.

## Bounding the powers

In (3), if any exponent $`l\in\{a,b,c,e\}`$ has $`l\phi\in\pi\mathbb Z`$,
the correction term vanishes. More generally (2) holds for any number
of pairs if all but one of the $`L`$ powers are scalar, or all but one
of the $`R`$ powers are scalar. Indeed a scalar can be moved past all
the other factors, and the trace is cyclic.

**Lemma.** For two pairs, if $`l\ge200`$ the distance from $`N`$ to
$`2l\mathbb Z`$ lies in $`\{1,5,7\}`$.

*Proof.* Call the distance $`h`$, so $`h`$ is odd and $`1\le h\le l`$.
Take $`\phi=\pi j/l`$ for all integers $`j`$ with
$`3l/10\le j\le7l/20`$. Since (2) holds at these points, the first
interval forces $`\cos(\pi hj/l)>-1/2`$. Thus the representatives of
$`hj/l`$ modulo two all lie in $`(-2/3,2/3)`$. There are at least
$`l/20-2`$ steps between consecutive representatives.

If $`h/l\le2/3`$, every increment must be $`h/l`$ since subtracting
two would move too far. Hence $`(l/20-2)h/l<4/3`$, giving $`h\le33`$.
The observation above excludes every case except $`1,5,7`$. Indeed the
grid of step $`1/l`$ meets every closed interval of length $`1/200`$,
and $`\cos(\pi N j/l)=\cos(\pi h j/l)`$.

If $`h/l>2/3`$, the increments $`h/l`$ and $`h/l-2`$ must alternate.
Each has magnitude greater than $`2/3`$. Put $`s=l-h`$. Two steps now
give $`-2s/l`$, so $`(l/20-3)s/l<4/3`$ and $`s\le38`$. But

```math
\cos(\pi h j/l)=(-1)^j\cos(\pi s j/l).
```

At $`j/l=1/3`$ the second cosine is $`\pm1`$ or $`\pm1/2`$.
Choose the parity of $`j`$ giving a negative product there. For magnitude
one take the closest such integer to $`l/3`$, at distance at most one.
The phase changes by at most $`38\pi/200<\pi/3`$. For magnitude one
half take the closest such integer on the side toward the extremum
of the same sign. The phase changes by at most $`76\pi/200<2\pi/3`$,
so the magnitude remains at least one half. Both choices are in the
required interval, contradicting the strict inequality. $`\square`$

Now order the two $`L`$ exponents as $`a\le c`$. If $`p\ge416`$, then
$`c\ge208`$ and

```math
N-2c=2a+9\ge11,\qquad N\le4c+9.
```

Thus the multiple within seven must be $`4c`$. This forces
$`1\le c-a\le8`$, hence $`a\ge200`$. But
$`N-4a=9+2(c-a)`$ lies between $`11`$ and $`25`$, contradicting the
lemma for $`a`$. We conclude that $`p<416`$.

## The last six exclusions

We can impose $`a\le c`$ and $`b\le e`$ since cyclic shifts by two
powers and reversal generate both swaps. For $`2\le p<416`$ the
forbidden intervals, sampled at all $`\phi=\pi j/l`$ as above, leave
$`2695`$ tuples. Testing (1) at rational points leaves $`25`$.

For $`(1,5,6,11)`$ and $`(1,11,16,15)`$ the
[lift congruence](jones-writhe-five.md#lifting-the-folded-braid) fails
modulo $`13`$ and $`23`$ respectively. In both cases the prime divides
$`2-\mathrm{tr}\,B(-1)`$. The necessary equations are respectively

```math
2X^2+5XY+8Y^2\equiv1\pmod{13},\qquad
14X^2+16XY+21Y^2\equiv1\pmod{23}.
```

Neither has a solution. Four more tuples fail by following an eigenline
past $`t=i`$, as in the
[earlier argument](jones-writhe-five.md#beyond-the-unitary-arc).

| $`(a,b,c,e)`$ | Endpoint $`r_0`$ |
| --- | ---: |
| $`(1,1,2,11)`$ | $`1.50`$ |
| $`(1,1,6,15)`$ | $`1.47`$ |
| $`(2,1,9,19)`$ | $`1.46`$ |
| $`(2,2,4,13)`$ | $`1.69`$ |

For each row the check gives $`m(\sqrt2)=0`$, $`D(r_0,y(r_0))>0`$ and
$`4g-rm>0`$ on $`[1.414,r_0]`$. To see the contradiction, write

```math
H(v)=\frac{\det(e^{2iv}I-A)}{2x^3 e^{3iv}}
=\cos(3v-3\theta)-\mathrm{Re}\big(x^{-3}e^{iv}\,\mathrm{tr}\,A\big).
```

For $`\sqrt2<r\le r_0`$ we have $`\pi/4<\theta<\pi/3`$.
Since the four-strand reduction gives $`\Delta_K=1`$, the Burau
determinant formula gives $`H(0)=d(d^2-2)/2<0`$. Also
$`H(\theta)=2-ry/2>0`$. For $`0<v\le\theta`$,

```math
\frac{d^2}{dv^2}\frac{H(v)}{\sin v}
=2H(0)\frac{\cos v}{\sin^3 v}-8\sin(3\theta-2v)<0.
```

Thus $`H(v)/\sin v`$ is strictly concave, starting at $`-\infty`$
and ending positive. It has a unique simple zero there.

At $`t=i`$ the condition $`m=0`$ gives eigenvalues $`1,-1,-i`$ of
$`A`$. Thus the simple zero just found continues the eigenvalue one,
whose line is the kernel of the preserved Hermitian form at $`t=i`$.
The other two lines span a positive plane there. Just beyond $`i`$ the
form has signature $`(2,1)`$, so the continued line is negative.
It stays negative since a simple unit eigenvalue has a nondegenerate
eigenline, orthogonal to the other generalized eigenspaces. Its
orthogonal complement is therefore positive definite. All eigenvalues
must have modulus one, contradicting the positive discriminant at
$`r_0`$. This leaves the nineteen tuples stated above. $`\square`$

## Reproducing the calculation

Run `uv run scripts/0005/check_mixed_folds.py`. All tests use integers
and rational arithmetic. The finite search evaluates (1) using (3) at
the 37 points listed in the script, with denominator $`1000`$.
Each exclusion needs just one violation. For an interval check of a
polynomial $`f`$ of degree at most $`n`$ on $`[a,b]`$, the script checks
positivity of every coefficient of

```math
(1+s)^n f\left(\frac{a+bs}{1+s}\right).
```

Forward differences at the integers from zero through $`n`$ recover
these coefficients exactly. In the two forbidden intervals the degrees
needed are $`9`$ and $`36`$. For the eigenline test use $`N+1`$.
