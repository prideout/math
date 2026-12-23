# The Jones Unknot Conjecture

- [Progress on unknot detection](#progress-on-unknot-detection)
- [The four-strand problem](#the-four-strand-problem)
- [A writhe bound for four strands](#a-writhe-bound-for-four-strands)
- [A tenth root of unity](#a-tenth-root-of-unity)
- [The HOMFLY-PT polynomial](#the-homfly-pt-polynomial)
- [A case of unknot detection](#a-case-of-unknot-detection)
- [Restrictions on the fold](#restrictions-on-the-fold)
- [Lifts of a single power](#lifts-of-a-single-power)
- [Approximating the unknot](#approximating-the-unknot)
- [What remains](#what-remains)
- [References](#references)

## Progress on unknot detection

The Jones polynomial [1] of the unknot is $`1`$. Does $`V_K(t)=1`$ imply
that a knot $`K\subset S^3`$ is the unknot [2]? This workbook accompanies
[note 0005](../notes/0005/jones-unknot-conjecture.md). The general
question is open.

Two computer-assisted arguments give actual unknot detection with
unbounded crossing number.

- [Planar diagrams](jones-planar-templates.md) with at most seven twist
  regions, at arbitrary braid index. A region can be a single crossing
  or a chain of crossings joined by bigons.
- [Closed braids](jones-braid-powers.md) given by at most eight powers
  of standard generators. Each power counts once, regardless of its
  sign or magnitude.

Both use a [reduction for any fixed twist number](jones-twist-regions.md).
On a fixed diagram with adjustable twist boxes the equation $`V_K=1`$
cuts out a finite union of affine lattices in the twist counts. On
each lattice we can test finitely many specified knots to decide if
they are **all** unknots. In the computations above, the groups of
the links obtained by adding circles around the variable boxes give
direct proofs for the whole lattices.

There is also a [way to search for a counterexample][shape] by looking
only at the Jones solutions. In full-twist coordinates every maximal
family of unknots is given by fixing sums on disjoint sets of sites.
A maximal affine family of Jones solutions of any other shape would
disprove the conjecture.

One [determinant obstruction][end] applies with arbitrarily many
twists and sites. Cap both ends of every box to get circles, and
make a graph with one vertex per circle and one edge per box.
Suppose this graph is series-parallel with no cut of size one or two.
In any nonconstant affine family of Jones solutions, some boxes
must stay fixed. Capping just the varying boxes must leave a connected
piece of the projection representing a link of determinant zero.
In fact, when the cut condition holds, finding a Jones family in
which [every box varies][parity] would already disprove the conjecture,
even without the series-parallel hypothesis.

For an arbitrary end graph with that cut condition, there is also
a [test for isolated solutions][odd]. If every partial capping leaves
only projection components of nonzero determinant, then $`V_K=1`$
forces **every** absolute twist count to be at most $`3s^{s/2+1}`$
on a template with $`s`$ sites.

Two coefficient arguments work with arbitrarily many sites.

- [Interlacing boxes](jones-interlacement.md). Suppose capping the
  boxes gives one circle. Join the two marks of each box by a chord.
  Make a graph by connecting chords whose endpoints alternate. If
  this graph is a cycle or a tree with at most one vertex of degree
  greater than two, two or more half twists of either sign at every
  site force $`V_K\ne1`$. Further tests handle
  [branching forests](jones-interlacement.md#a-stronger-forest-test),
  cycles that meet at vertices and some single crossings. Attaching
  [stars and squares](jones-interlacement.md#attaching-stars-and-squares)
  gives examples with both extreme coefficients large even for trees.
- [State circles](jones-state-coefficients.md). For **any diagram**,
  suppose $m$ circles give zero factors in the usual extreme
  coefficient. If at most $\nu$ disjoint pairs of those circles can
  be joined by crossings, the first $`m-\nu`$ coefficients vanish.
  A perfect matching sum computes the term at step $`m/2`$ for
  even $m$. When the loops on each of these circles do not
  interlace, [nonzero matching terms cannot cancel][same].
  A [family of determinant-one knots][gaps] has $3h$
  initial zeros followed by a coefficient of magnitude $`2^h`$ at
  each end for $`h=1,2,4,8,\ldots`$. These knots admit no semiadequate
  diagram and require unboundedly many twist regions. A
  [polynomial-time algorithm](jones-coefficient-algorithm.md)
  computes any fixed number of coefficients starting at step
  $`\lceil m/2\rceil`$.

[gaps]: jones-state-coefficients.md#determinant-one
[same]: jones-state-coefficients.md#when-matchings-cannot-cancel

The closed-braid approach below instead keeps the strand count fixed
and allows arbitrary words. It gives a reduction to other polynomials
and settles some cases on four strands.

## The four-strand problem

**Theorem.** If a four-braid closes to a knot with Jones polynomial $`1`$,
then its writhe is $`\pm1`$ or $`\pm3`$. Consequently, for knots of braid
index at most four,

```math
V_K(t)=1\quad\Longleftrightarrow\quad P_K(v,z)=1,
```

where $`P_K`$ is the HOMFLY-PT polynomial. This answers the
question of Korzun, Lanina and Sleptsov [4] about a counterexample with
nonconstant $`P_K`$ on four strands. Whether either polynomial detects the
unknot on four strands remains open.

[Note 0009](../notes/0009/four-braid-reduction.md) proves this reduction
as Theorem 2. It applies the tenth-root congruence first, so the analytic
estimate need only exclude $`|w|\ge17`$. Here we retain the independent
estimate $`|w|\le5`$, the bracket calculation and the full table of
discriminants.

Theorem 1 of the note treats Jones evaluations at roots of unity. On two
strands the value at $`-1`$ detects the unknot. On three strands no finite
list of values suffices, yet $`V_K''(-1)=0`$ characterizes the unknot.
On four strands even a finite list of values and derivatives fails.
[Below](#approximating-the-unknot) we also obtain uniform approximation
on a semicircle.

The proof uses two matrices of the same braid. One comes from the braid
itself. The other comes from its *fold*, the three-braid obtained by
identifying the two outer generators. The Jones polynomial fixes a linear
combination of the two traces.

1. On a short arc of the unit circle both matrices are unitary. A
   discriminant inequality bounds the absolute writhe by five.
2. At a primitive tenth root the folded trace has just nine possibilities.
   We rule out writhe five and its negative using arithmetic modulo five
   and the signs of an eigenvector norm at two embeddings. This step also
   gives a restriction on writhe from a single Jones value.
3. A degree bound and four specializations now determine $`P_K`$. In
   the special case of a fold conjugate to an odd power of a half twist,
   Burau faithfulness [5] also lets us recognize the unknot.
4. For folds given by a single generator power times a central braid,
   we reduce the lift to a word with alternating stretches. Comparing
   leading terms at zero and infinity gives unknot detection when there
   are at most three stretches, each of arbitrary length. The
   [height calculation][heights] also treats reduced lifts with up to
   ten $`Y`$ letters, or [at most four nonzero powers][sparse] with
   arbitrarily many $`Y`$ letters.

The [writhe-five appendix](jones-writhe-five.md) records the earlier
approach of constraining the fold first and then testing possible lifts.
It includes a lift criterion at $`t=-1`$ valid for any odd writhe.

The [five-strand argument](jones-five-braids.md) proves that a five-braid
closing to a knot with Alexander polynomial $`1`$ has $`|w|\le4`$. Thus for
braid index at most five,

```math
V_K=1\quad\text{and}\quad\Delta_K=1
\quad\Longleftrightarrow\quad P_K=1.
```

With only $`V_K=1`$ we obtain $`|w+3\sigma_\zeta(K)|\le4`$ on five
strands, where $`\zeta=e^{i\pi/3}`$ and $`\sigma_\zeta`$ is the
Levine–Tristram signature, negative on the positive trefoil at $`-1`$.
In this case a [finite image calculation][values] restricts
$`\Delta_K(\zeta)`$ to $`1,4,-2,-5,-8`$ depending on writhe modulo twelve.

A separate construction shows a limitation of tests at roots of unity.
Even at braid index four one can match arbitrarily many derivatives
there, approximate $`1`$ uniformly on the right semicircle, and still
have $`|V_K(2)|`$ arbitrarily large.

## A writhe bound for four strands

Close a braid by joining corresponding top and bottom endpoints. Write
$`\sigma_i`$ for a positive crossing of strands $`i,i+1`$. The *writhe*
$`w`$ is the sum of the crossing signs. For a four-braid closing to a knot,
$`w`$ is odd since the strands are permuted by a four-cycle.

**Theorem.** If the closure of a four-braid has one component and Jones
polynomial $`1`$, then $`|w|\le5`$.

Korzun, Lanina and Sleptsov [4, Sec. 4.3] tested unitarity numerically for
a collection of braids. We choose a single evaluation point depending on
$`w`$ and use both matrix sizes in the Jones trace. The proof applies to
arbitrary word lengths.

### The two traces

Take $`x=e^{i\theta}`$, $`t=x^2`$ and initially $`0<\theta<\pi/4`$. Put

```math
d=x+x^{-1},\qquad g=d^2-1,\qquad f=d^4-3d^2+1.
```

Let $`A`$ be the three-dimensional reduced Burau matrix of the braid.
*Fold* the braid onto three strands by replacing $`\sigma_3`$ by
$`\sigma_1`$, including inverses. Let $`B`$ be the two-dimensional reduced
Burau matrix of this folded braid. In our convention the Jones trace
formula [4, Secs. 2.3–2.4] reads

```math
d V_K(t)=x^w(f+g\,\mathrm{tr}\,A+\mathrm{tr}\,B). \qquad (1)
```

Here is a way to check the normalization and unitarity. For $`A`$, take
three vectors with Gram matrix having diagonal $`d`$, adjacent entries
$`1`$ and other entries zero. This is positive definite since
$`d>\sqrt2`$. For $`B`$, use just two vectors and repeat the first as the
third. In each space put $`E_j=v_jv_j^*`$, where $`*`$ denotes conjugate
transpose. The generator acts by $`I-xE_j`$, with eigenvalue $`-t`$ along
$`v_j`$ and $`1`$ on its orthogonal complement. Thus both matrices are
unitary with determinant $`(-t)^w`$. For computations write
$`A_j=A(\sigma_j)`$. In a rescaled basis these are identity matrices
with row $`j`$ replaced, respectively, by

```math
(-t,1,0),\qquad(t,-t,1),\qquad(0,t,-t).
```

In the bracket expansion [3], $`E_j`$ joins the two adjacent strands at
both ends. Use loop value $`d`$ and multiply the normalized closure by
$`d`$ to count every circle. The change from loop value $`-d`$ changes
the sign of each joining and contributes the overall sign $`(-1)^3`$,
which cancels $`(-1)^w`$. This gives the factor $`x^w`$ in (1). The
remaining weighted trace counts the circles directly. On the identity it
is $`f+3g+2=d^4`$, with the one-dimensional summand sending every
$`E_j`$ to zero. On the other crossingless diagrams we get

| Product | Weighted trace |
| :------ | :------------- |
| One generator $`E_j`$ | $`d^3`$ |
| Two distinct generators | $`d^2`$ |
| Three distinct generators | $`d`$ |
| $`E_2 E_1 E_3 E_2`$ | $`d^2`$ |

These products and the identity exhaust the fourteen pairings, using
$`E_1E_3=E_3E_1`$. Each entry follows by multiplying the rank-one matrices.
As a Laurent polynomial identity, (1) holds beyond the unitary arc too.

### The discriminant

For a unitary matrix of size three with trace $`z`$, determinant $`u`$ and
eigenvalues $`a,b,c`$, the characteristic polynomial is
$`X^3-zX^2+u\bar z X-u`$. Its discriminant divided by $`u^2`$ is

```math
D(z,u)=|z|^4-8\,\mathrm{Re}(\bar u z^3)+18|z|^2-27
      =-|(a-b)(b-c)(c-a)|^2\le0. \qquad (2)
```

Indeed $`\overline{a-b}=-(a-b)/(ab)`$, and likewise for the other pairs.

*Proof of the theorem.* Mirror the braid if necessary and suppose
$`w\ge7`$. Choose $`\theta=2\pi/(3w)`$. Scale both matrices by $`x^{-w}`$.
Their new determinants are $`u=-x^{-w}=e^{i\pi/3}`$ and $`-1`$. Write
their new traces as $`z=X+iY`$ and $`im`$, respectively. In dimension two
the eigenvalues have the form $`r,-\bar r`$, so $`m`$ is real and
$`|m|\le2`$.

If $`V_K=1`$, (1) gives $`gz+im=du^2+fu`$. Taking real and imaginary
parts gives

```math
X=\frac{f-d}{2g},\qquad
Y\ge\frac{\sqrt3(f+d)-4}{2g}.
```

Now $`\theta<3/10`$, so $`1.91\le 2-\theta^2\le d\le2`$. Both right
sides increase with $`d`$, as is clear on using
$`(f\pm d)/g=d^2-2\pm1/(d\pm1)`$. Substitution gives
$`0.27\le X\le0.5`$ and $`Y\ge0.969`$.

On this rectangle $`D`$ increases in both coordinates. Indeed, putting
$`R=X^2+Y^2`$, the two derivatives are

```math
D_X=4XR+12(Y-\sqrt3 X)^2+12X(3-4X),
```

```math
D_Y=4YR+24XY+12\sqrt3(Y^2-X^2)+36Y.
```

But already $`D(0.27+0.969i,u)>0.03`$ using $`\sqrt3>1.732`$. This
contradicts (2). $`\square`$

## A tenth root of unity

**Theorem.** Let $`\zeta`$ be a primitive tenth root of unity. If the
closure of a four-braid is a knot with $`V_K(\zeta)=1`$, then

```math
w\equiv\pm1,\pm3\pmod{20}.
```

All four residues occur. The braids $`\sigma_1\sigma_2\sigma_3^{\pm1}`$
and their mirrors close to unknots. Inserting $`\sigma_1^{20j}`$ preserves
the permutation and the value of (1) at $`\zeta`$, since the generators
are diagonalizable there with eigenvalues $`1,-\zeta`$.

*Proof.* At this root the folded trace has only nine possible values.
One embedding of the cyclotomic field gives a discriminant test. At the
other, the three-dimensional form has a negative direction. We use this
sign change to control the norm of an eigenvector in the last cases.

### Nine traces

By Galois conjugacy take $`x=e^{3\pi i/10}`$ and $`t=x^2=\zeta`$. Put

```math
q=-t=e^{-2\pi i/5},\qquad s=q+q^{-1}=\frac{\sqrt5-1}{2},\qquad
\varphi=1+s,\qquad \rho=1-q.
```

Work in $`\mathcal O=\mathbb Z[q]`$, with real subring $`\mathbb Z[s]`$.
A prime on a field element denotes the embedding $`q\mapsto q^2`$, taking
$`s`$ to $`-\varphi`$. Normalize both matrices to have determinant one,

```math
M=q^{-2w}A,\quad N=q^{2w}B,\qquad
a=\mathrm{tr}\,M,\quad b=\mathrm{tr}\,N.
```

Since $`d^2=2-s`$, $`g=1-s`$ and $`f=-2s`$, (1) becomes

```math
(1-s)q^{2w}a+q^{-2w}b
=2s+t^{(1-w)/2}+t^{-(1+w)/2}. \qquad (3)
```

The rows above give a preserved Hermitian form $`H`$ for $`M`$. Its
diagonal is one, its upper and lower adjacent entries are $`-1/\rho`$
and $`q/\rho`$, and its other entries are zero. Indeed $`A_j`$ sends
$`v`$ to $`v-\rho e_j\langle e_j,v\rangle_H`$. In the basis

```math
e_1,\quad e_3,\quad e_1+\rho e_2-q e_3
```

the diagonal is $`1,1,-s`$ and the other entries vanish. Thus $`H`$ has
signature $`(2,1)`$ and $`H'`$ is positive definite. For $`N`$ the
leading two-by-two block of $`H`$ works. This block is positive definite
at both embeddings since $`|\rho|^2=2-s>1`$ and $`2+\varphi>1`$.

It follows that $`b`$ is real with $`|b|,|b'|\le2`$. Writing $`b=j+ks`$
gives $`|k|\sqrt5\le4`$, leaving the nine values in the table below.
For $`M`$, preservation of $`H`$ gives the characteristic polynomial

```math
p(X)=X^3-aX^2+\bar a X-1.
```

Its discriminant $`D=D(a,1)`$ from (2) must satisfy $`D'\le0`$ since
$`H'`$ is positive definite. We need only check $`w=5,7,9`$, since (3)
depends only on $`w`$ modulo $`20`$ and mirroring conjugates the Jones
value. Here is $`D`$ by substitution, using $`(1-s)^{-1}=2+s`$.

| $`b`$ | $`w=5`$ | $`w=7`$ | $`w=9`$ |
| :--- | ---: | ---: | ---: |
| $`-2`$ | $`3684+2288s`$ | $`3332+1904s`$ | $`928+576s`$ |
| $`-\varphi`$ | $`2741+1672s`$ | $`2681+1627s`$ | $`366+197s`$ |
| $`-1`$ | $`1734+1077s`$ | $`2313+1335s`$ | $`12+8s`$ |
| $`-s`$ | $`1361+787s`$ | $`2224+1368s`$ | $`50-35s`$ |
| $`0`$ | $`868+528s`$ | $`2256+1344s`$ | $`184+100s`$ |
| $`s`$ | $`481+307s`$ | $`2236+1252s`$ | $`346+217s`$ |
| $`1`$ | $`294+149s`$ | $`2069+1259s`$ | $`436+228s`$ |
| $`\varphi`$ | $`37+24s`$ | $`1765+1015s`$ | $`486+297s`$ |
| $`2`$ | $`36-48s`$ | $`1476+912s`$ | $`576+272s`$ |

Substitute $`-1.6181<s'<-1.6180`$. This excludes writhe seven
entirely. For five and nine we need only consider $`b=-2,-1,s`$, plus
$`b=\varphi`$ for five. The
[arithmetic check](../scripts/0009/check_tenth_root.py)
reproduces the table and the substitutions below.

### The fold modulo five

Reduction modulo $`\rho`$ sets $`q=1`$ in $`\mathbb F_5`$. We will use
$`s=2+\rho^2/q`$ and the fact that $`5`$ is a unit times $`\rho^4`$,
by factoring $`5=\prod_{j=1}^4(1-q^j)`$. The integral matrix
$`S=\rho H`$ reduces to an alternating form with radical spanned by
$`r=e_1+e_3`$. Every generator fixes $`r`$ modulo $`\rho`$. On the
quotient, with basis $`e_1,e_2`$ and $`e_3=-e_1`$, the action of $`M`$
is precisely that of $`N`$. The two generators of $`N`$ are

```math
q^2\begin{pmatrix}q&1\\0&1\end{pmatrix},\qquad
q^2\begin{pmatrix}1&0\\-q&q\end{pmatrix}.
```

They reduce to elementary shears generating $`\mathrm{SL}_2(\mathbb F_5)`$.
The form induced by $`S`$ on the quotient is
$`J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)`$.

**First-order observation.** Suppose the reduction of $`N`$ is
$`\epsilon I`$ with $`\epsilon=\pm1`$. Write
$`N=\epsilon I+\rho C`$. Preservation of the leading block of $`S`$
modulo $`\rho^2`$ gives $`JC=C^T J`$ modulo $`\rho`$, since
$`\bar\rho\equiv-\rho\pmod{\rho^2}`$. Hence $`C`$ reduces to a scalar.
The same conclusion holds for the upper block of $`M`$ in any basis
where $`M`$ reduces to $`\mathrm{diag}(\epsilon I,1)`$ with
last vector $`r`$. The last row and column of $`S`$ in this basis
vanish modulo $`\rho`$, so the other blocks do not enter the equation.

If $`N`$ reduces to the identity, the determinant forces $`C`$ to vanish
modulo $`\rho`$. Thus $`2-b=\det(I-N)`$ is divisible by $`\rho^4`$.
Only $`2,s,-\varphi`$ reduce to two, and the latter two fail since
$`2-s=-\rho^2/q`$ and $`2+\varphi=5+\rho^2/q`$. Thus $`b=2`$, giving
$`N=I`$ by unitarity. Consequently reduction is injective on the image
of the fold.

In particular, if $`b=s`$ or $`\varphi`$, we can conjugate by a braid to
arrange, modulo $`\rho`$,

```math
N\equiv
\begin{cases}
 T^n,\quad n=\pm2 & b=s,\\[2pt]
 -T^n,\quad n=\pm1 & b=\varphi,
\end{cases}
\qquad T=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
```

Indeed the reduced trace is $`2`$ or $`-2`$ respectively. Choose an
eigenvector and complete it to a basis of determinant one. The lift of
$`T`$ displayed above has traces $`-\varphi`$ and $`s`$ on its first
and second powers, and the same on inverse powers. The full twist on
three strands lifts $`-I`$ to $`-I`$. Injectivity gives the stated choices.

### Two cases from first-order terms

**Case $`b=-2`$.** Here $`N=-I`$. Adjust $`e_1,e_2`$ by multiples of
$`r`$ so that $`M`$ reduces to $`\mathrm{diag}(-I,1)`$. By the
first-order observation there is some $`y=-1+\rho c`$ for which the upper
two-by-two block of $`yI-M`$ vanishes modulo $`\rho^2`$. Its off-diagonal
blocks vanish modulo $`\rho`$. Thus $`p(y)`$ is divisible by $`\rho^4`$
and the sum $`p'(y)`$ of principal two-by-two minors by $`\rho^2`$.
The cubic discriminant formula applied to $`p(X+y)`$ now gives
$`\rho^4\mid D`$. But in this row the table gives $`D`$ congruent to
$`3\rho^2`$ or $`\rho^2`$ modulo $`\rho^3`$.

**Case $`b=s`$.** In the basis $`e_1,e_2,r`$ we have

```math
M\equiv\begin{pmatrix}
1&n&0\\0&1&0\\u&v&1
\end{pmatrix}\pmod{\rho},\qquad Mr=r+\rho c.
```

Since $`Hr=(1,-1,1)^T`$ in the original basis, preservation of $`H`$
gives, modulo $`\rho`$,

```math
1=\langle Me_1,Mr\rangle_H\equiv 1+2u-c_2.
```

Expand $`\det(I-M)`$ along the last column. We obtain
$`-n u c_2\rho=-2nu^2\rho`$ modulo $`\rho^2`$. On the other hand (3)
gives $`a\equiv3+\rho`$ modulo $`\rho^2`$ for both writhes, so
$`\det(I-M)=\bar a-a\equiv-2\rho`$. This would make $`nu^2=1`$ in
$`\mathbb F_5`$, impossible for $`n=\pm2`$.

### The eigenvector norm

The last three entries have $`D>0`$ and a simple unit eigenvalue
$`\lambda`$ in $`\mathcal O`$. These data follow from (3) and $`p`$.
Write $`\mathcal N`$ for the norm from $`\mathbb Q(q)`$ to $`\mathbb Q`$.

| $`w`$ | $`b`$ | $`\lambda`$ | $`p'(\lambda)`$ | $`\mathcal N(p'(\lambda))`$ |
| ---: | ---: | ---: | ---: | ---: |
| 5 | $`-1`$ | $`q`$ | $`-4-4q+q^3`$ | 121 |
| 9 | $`-1`$ | $`q^3`$ | $`-q-q^2`$ | 1 |
| 5 | $`\varphi`$ | $`-1`$ | $`-1-2q-2q^2`$ | 5 |

Choose a primitive eigenvector $`v\in\mathcal O^3`$ for $`\lambda`$,
meaning that its entries generate the unit ideal. This is possible since
$`\mathcal O`$ is norm-Euclidean. Here is a short verification. Write a
field element as $`\sum_{j=0}^4 a_j q^j`$. Add the same real number in
$`[0,1]`$ to the five rational coefficients and round each to the nearest
integer. The mean sum of squared rounding errors $`c_j`$ is $`5/12`$,
so choose a shift attaining at most that. For the remainder $`z`$,
Fourier orthogonality gives

```math
2(|z|^2+|z'|^2)=5\sum c_j^2-\left(\sum c_j\right)^2\le25/12,
```

so $`\mathcal N(z)=|z|^2|z'|^2<1`$. The common shift cancels at both
embeddings.

Put $`m=v^*Hv`$. This is in $`\mathbb Z[s]`$, since $`\rho m`$ is
integral and explicitly $`(z-q\bar z)/\rho`$ is integral for every
$`z\in\mathcal O`$. Moreover $`m,m'>0`$. Indeed $`D>0`$ excludes three
unit eigenvalues by (2), so the other two eigenvalues are off the unit
circle. Their null eigenvectors span a plane of signature $`(1,1)`$,
leaving the $`\lambda`$-line positive. The other embedding is definite.

The eigenprojection gives

```math
\mathrm{adj}(\lambda I-M)
 =\frac{p'(\lambda)}{\rho m}\,v v^*S.
```

Multiplying by $`\mathrm{adj}\,S`$ on the right and using
$`\det S=s q\rho`$ shows $`m\mid p'(\lambda)`$, since $`s q`$ is a unit
and the entries of $`v v^*`$ generate the unit ideal. Hence
$`(m m')^2\mid\mathcal N(p'(\lambda))`$. By positivity and the table,
$`m m'`$ is $`1`$ or $`11`$. Both reduce to one, and $`m'\equiv m`$
modulo $`\rho`$. Thus $`m\equiv\pm1`$, a nonzero square in $`\mathbb F_5`$.

- For $`b=-1`$, $`\lambda`$ reduces to one and the quotient has no such
  eigenvalue. Thus $`v`$ reduces to $`c r`$ with $`c\ne0`$. Since $`Hr`$
  is integral, $`m\equiv2c^2`$, a nonsquare.
- For $`b=\varphi`$, the quotient action is $`-T^n`$ with $`n=\pm1`$.
  The image of $`v`$ in the quotient is $`(c,0)`$ with $`c\ne0`$ since
  $`\lambda=-1`$. On the quotient the adjugate of $`-I-M`$ induces
  $`-2\,\mathrm{adj}(T^n-I)=2n E_{12}`$, where $`E_{12}`$ is the
  matrix unit. But $`p'(-1)/\rho\equiv1`$, so the eigenprojection
  formula gives $`-c^2 E_{12}/m`$ using $`J`$. This would make
  $`m\equiv-c^2/(2n)`$, again a nonsquare.

Both are contradictions. This proves the congruence. $`\square`$

## The HOMFLY-PT polynomial

The two writhe bounds together leave just $`|w|=1,3`$. To see how the
last exclusion affects [4, Theorem 3.2], first allow $`|w|=5`$ as well.
Use the HOMFLY-PT polynomial $`P_K(v,z)`$ with unknot value one and
skein relation
$`v^{-1}P_+-vP_-=zP_0`$. For $`w>0`$ and $`V_K=1`$ we have

```math
P_K(v,x-x^{-1})=
\begin{cases}
1 & w=1,3,\\[2pt]
1-\displaystyle\prod_{j\in\{-2,-1,1,2\}}(v^2-t^j) & w=5.
\end{cases}
```

Indeed, for a knot $`P_K`$ is even in both variables. Regard
$`P_K(v,x-x^{-1})-1`$ as a Laurent polynomial in $`v^2`$ over
$`\mathbb Q(x)`$. It vanishes at $`t^{\pm 2}`$ by the Jones specialization
and at $`t^{\pm 1}`$ by the skein relation. For the latter two values,
$`v=x`$ or $`x^{-1}`$ gives value one on knots and respectively $`-1`$
or $`1`$ on two-component links, with the same factor per extra component.

The Morton–Franks–Williams bounds [7] restrict the powers of $`v`$ in
$`P_K`$ to the interval $`[w-3,w+3]`$. For $`w=1,3`$, the difference
therefore has span at most three in $`v^2`$, so four roots force it to
vanish. Substitution of $`x-x^{-1}`$ for $`z`$ is injective since
$`x-x^{-1}`$ is transcendental over $`\mathbb Q`$. For $`w=5`$ the
difference has degree at most four and constant term $`-1`$, giving the
stated product.

The tenth-root theorem rules out this last case. Thus on at most four
strands $`V_K=1`$ implies $`P_K=1`$. The converse holds
on any number of strands by specialization. Adding a strand with a
single new crossing preserves the knot, so the four-strand argument
also covers smaller braid indices.

## A case of unknot detection

**Proposition.** Suppose the folded braid is conjugate to an odd power of
the half twist $`\sigma_1\sigma_2\sigma_1`$. If $`V_K=1`$, then $`K`$ is
the unknot.

*Proof.* Folding preserves writhe. By the theorem and mirroring we have
$`w=3`$. The half twist has trace zero in dimension two, so (1) gives
$`\mathrm{tr}\,A=-t`$. Since $`\det A=-t^3`$, the characteristic
polynomial in (2) is $`(X+t)(X^2+t^2)`$. Hence $`A^4=t^4 I`$. This holds
on an arc of the unit circle and thus as a Laurent polynomial identity.

The standard braid $`\delta=\sigma_1\sigma_2\sigma_3`$ has the same
fourth power in the representation. By the faithfulness theorem of
Bharathram, Birman and Brendle [5], the original braid and $`\delta`$
have equal fourth powers in the braid group. They are conjugate by
González-Meneses [6]. The closure of $`\delta`$ is the unknot. $`\square`$

## Restrictions on the fold

To describe the other possibilities, put $`F=(\sigma_1\sigma_2)^3`$,
$`L=\sigma_1`$ and $`R=\sigma_2^{-1}`$. By the three-braid normal forms
[8, Sec. 2], a braid is conjugate to a power of $`\sigma_1\sigma_2`$,
a power of the half twist, or $`F^k W`$ for a nonempty word $`W`$ in
$`L,R`$. Write $`p,q`$ for the letter counts. Then $`w=6k+p-q`$.

At $`t=-1`$, $`F`$ acts by $`-I`$ and $`L,R`$ by the two positive
elementary shears. Thus $`|\mathrm{tr}\,B(-1)|\ge 2+pq`$. Indeed,
expanding each shear as the identity plus a matrix unit gives one for
each mixed pair and all further terms are nonnegative.

After mirroring, only $`w=1,3`$ remain. For either writhe, $`P_K=1`$
implies that the symmetric Alexander polynomial is $`1`$, by setting
$`v=1`$ in the skein relation. Thus the ordinary signature vanishes.
The signature starts at zero near $`t=1`$ and has no Alexander root
at which to jump. By the checkerboard argument in the
[appendix](jones-writhe-five.md#the-signature), the signature of the
folded closure has absolute value at most one.

In the normal forms of [8], a nonperiodic mixed fold has signature
$`q-p-4k=2k-w`$. Hence the following possibilities remain for a mixed
word $`W`$ after applying the signature constraint.

| Writhe $`w`$ | Central power $`k`$ | $`q-p`$ |
| ---: | ---: | ---: |
| 1 | 0 | $`-1`$ |
| 1 | 1 | 5 |
| 3 | 1 | 3 |
| 3 | 2 | 9 |

For the last row the [mixed-fold calculation](jones-mixed-folds.md)
excludes every $`W=L^p R^{p+9}`$. For two pairs of powers it reduces
$`W=L^a R^b L^c R^e`$ to nineteen tuples up to cyclic shift and reversal.
It uses angles where one power acts by a scalar to bound all four
exponents before the finite check.

For a single letter type the even $`k`$ formula adds
$`\mathrm{sgn}(w-6k)`$ to the signature, giving the same four rows.
In particular the fold $`L`$ is possible at writhe one, as seen from
$`\sigma_1\sigma_2\sigma_3^{-1}`$. Periodic folds of odd writhe are
covered by the half-twist proposition.

## Lifts of a single power

Consider the folds $`F^\kappa L^m`$ up to conjugacy. We can replace
$`\sigma_2`$ by $`\sigma_1`$ here by conjugating in the three-braid
group. By the signature calculation above, the possibilities for
$`(\kappa,m)`$ are $`(0,1),(1,-3),(1,-5),(2,-9)`$. The last one is
impossible. Its folded matrix at $`-1`$ is the upper shear with entry
$`-9`$, so the [lift criterion](jones-writhe-five.md#lifting-the-folded-braid)
would require $`9x^2=1`$ for an integer $`x`$.

We examine the other three using an expression for their lifts. Put

```math
T=\sigma_1,\quad U=\sigma_3,\quad X=TU^{-1},\quad
Y=\sigma_2 X\sigma_2^{-1},\quad
\Delta=\sigma_1\sigma_2\sigma_3\sigma_1\sigma_2\sigma_1.
```

Here $`\Delta`$ is the four-strand half twist. It folds to $`F`$ and
conjugates $`T,U,Y`$ to $`U,T,Y^{-1}`$, respectively. The kernel of
folding is generated by $`X,Y`$. Indeed the quotient identifying the
outer generators is the three-braid group, so the kernel is normally
generated by $`X`$. The subgroup generated by $`X,Y`$ is normal by
the braid relations. Conjugation by $`T`$ takes the pair to
$`X,YX^{-1}`$, and conjugation by $`\sigma_2`$ to $`Y,YX^{-1}Y`$.

After conjugating the lift we can therefore write it as a word in
$`T,U,Y`$ followed by $`\Delta^\kappa`$. If $`Y`$ occurs, we may assume
the form

```math
\left(\prod_{j=1}^n D_{\epsilon_j}^{p_j}Y^{\epsilon_j}\right)
\Delta^\kappa,\qquad
D_+=U,\quad D_-=T,\quad
\epsilon_j=\pm1,\quad \sum p_j=m. \qquad (4)
```

Use the convention $`\epsilon_0=(-1)^\kappa\epsilon_n`$. Count the
positions with $`\epsilon_j=\epsilon_{j-1}`$, calling the count $`k`$.
When $`\kappa=0`$ this just counts adjacent equal signs cyclically.

**Theorem.** For these three folds, $`V_K=1`$ implies that $`K`$ is the
unknot if the lift uses no $`Y`$, or admits the reduced expression (4)
below with $`k\le3`$. There is no bound on the powers or the lengths of
the alternating stretches.

### Reduction of the word

In the permutation of the two sets $`\{1,2\},\{3,4\}`$, only $`Y`$ and
$`\Delta`$ interchange them. A knot must interchange them, so
$`n+\kappa`$ is odd. The number of sign changes including the initial
comparison is $`\kappa`$ modulo two. Thus $`k`$ is odd whenever $`n>0`$.

Commute $`T,U`$ and use $`TY=YU`$ and $`UY^{-1}=Y^{-1}T`$ to pass
powers of the other generator through each $`Y^{\epsilon_j}`$. At the
end, conjugate to bring the power to the beginning, interchanging
$`T,U`$ if $`\kappa=1`$. Each power stops as soon as two signs agree,
so this gives (4). If $`p_j=0`$ where signs change, cancel the opposite
letters and repeat, using the same convention across the end. Call
(4) *reduced* when all such $`p_j`$ are nonzero.

With no $`Y`$ we have $`\kappa=1`$ and a braid $`T^a U^b\Delta`$,
conjugate to $`T^m\Delta`$. Remove the last strand, which crosses only
once. This operation, called destabilization, preserves the closure.
The three-braid left over is

```math
T^{m+1}\sigma_2 T\sigma_2 T=T^{m+2}\sigma_2 T^2,
```

conjugate to $`T^{m+4}\sigma_2`$. Another destabilization gives
$`T^{\pm1}`$, closing to the unknot. With just one $`Y^{\pm1}`$ we have
$`\kappa=0`$ and $`m=1`$. Conjugating by $`\Delta`$ if necessary gives
$`UY`$. A cyclic shift gives
$`TU^{-1}\sigma_2^{-1}U\sigma_2=T\sigma_2 U^{-1}`$, also an unknot.

### Blocks for alternating stretches

For the rest of the proof put $`q=-t`$ as an indeterminate, and set
$`C=1+q+q^{-1}`$. The folded trace is $`(-q^3)^\kappa(1+q^m)`$.
By (1) the required three-dimensional trace is

```math
\mathrm{tr}\,A=
\begin{cases}
C & \kappa=0,\\[2pt]
-q^2 & \kappa=1.
\end{cases}
```

Use the ordered basis

```math
-qe_3,\qquad e_1,\qquad
\frac{1+q}{C}\left(e_1+(1-q)e_2-qe_3\right).
```

Now $`U,T`$ multiply the first and second coordinates respectively by
$`q`$. Write $`P`$ for the swap of these coordinates and $`G_i`$ for
the matrix acting on coordinates $`i,3`$ by

```math
G=\begin{pmatrix}-C&C^{-1}-C\\C&C\end{pmatrix}
```

and fixing the other coordinate. Multiplication of the generator matrices
gives $`A(Y)=G_1 P`$, $`A(Y^{-1})=G_2 P`$ and $`A(\Delta)=-q^2 P`$.

Move all swaps to the right in (4). The index of $`G_i`$ stays the same
when signs alternate and switches when signs agree. Start at an agreement,
by cyclic conjugation. The product now has $`k`$ blocks acting alternately
on the two coordinate pairs and one final $`P`$. We have factored out
$`(-q^2)^\kappa`$, so the target trace is $`C`$ or $`1`$.

Each block, apart from the first diagonal power, is of the form

```math
H_j=G D(u_1) G\cdots D(u_{r_j-1})G
=\begin{pmatrix}A_j&E_j\\F_j&B_j\end{pmatrix},\qquad
D(u)=\mathrm{diag}(q^u,1).
```

Here $`r_j`$ counts the letters $`Y^{\pm1}`$ in the stretch, and each
internal exponent $`u`$ is nonzero by reduction. Denote by $`a_j`$ the
power **before the next block**, with indices taken cyclically.

### The two ends of the Laurent polynomial

Take $`q=Q^\delta`$ with $`Q\to+\infty`$ and $`\delta=\pm1`$. In each
block put

```math
d_j^\delta=r_j+\sum_u\max(\delta u,0),\quad
s_j^\delta=(-1)^{\#\{u:\delta u>0\}},\quad
b_j=r_j-\#\{u:|u|=1\}\ge1.
```

All sums and counts here use the internal positions with multiplicity.
We have

```math
H_j=s_j^\delta Q^{d_j^\delta}
\left[\left(1+\frac{b_j}{Q}\right)
\begin{pmatrix}-1&-1\\1&1\end{pmatrix}+O(Q^{-2})\right].
```

Indeed, dividing each $`G`$ by $`C`$ gives the displayed rank-one
matrix up to $`O(Q^{-2})`$. Between two copies, $`D(u)`$ contributes
a factor $`1-q^u`$. This gives the formula by expanding
$`C^{r_j}\prod_u(1-q^u)`$ to two terms. The error bound follows by first
dividing each $`D(u)`$ by $`Q^{\max(\delta u,0)}`$.

With one block the trace after the final swap is just $`B_1`$, regardless
of the initial power. Its growth is at least $`Q^n`$, excluding $`n>1`$.

With three blocks, multiplication gives the trace

```math
B_1 B_2 B_3+\sum_{j=1}^3 q^{a_j} E_{j+1} F_{j+2}.
```

Divide by $`B_1 B_2 B_3`$. For either $`\delta`$ the target is now
$`O(Q^{-2})`$, whereas the expression becomes

```math
1-\sum_{j=1}^3 s_j^\delta Q^{h_j^\delta}
\left(1-\frac{b_j}{Q}+O(Q^{-2})\right),\qquad
h_j^\delta=\delta a_j-d_j^\delta. \qquad (5)
```

At each end at least one exponent $`h_j^\delta`$ must be nonnegative.
The two sets of such indices are disjoint, since
$`h_j^++h_j^-= -2r_j-\sum_u |u|\le-2`$. Thus at one end just one
index $`i`$ is nonnegative. Its exponent must be zero and its sign
$`s_i^\delta`$ positive to cancel the constant term. The resulting
$`b_i/Q`$ requires another index $`j`$ with exponent $`-1`$. This index
is negative at both ends. The third index must therefore be the unique
nonnegative one at the other end.

Repeating at the other end shows that $`j`$ has exponent $`-1`$ at both
ends. Hence $`r_j=1`$ and $`a_j=0`$. Also the coefficient of $`Q^{-1}`$
in (5) forces $`b_i=1`$ at each end's unique nonnegative index. Thus all
internal powers in both other blocks are $`\pm1`$.

At the positive end's index let there be $`u`$ positive and $`v`$
negative internal powers. Then $`a_i=r_i+u=1+2u+v`$, and adding its
internal exponents gives $`1+3u`$. At the negative end's index, with
$`v'`$ negative powers, the corresponding sum is $`-1-3v'`$. Both
$`u,v'`$ are even because the leading signs are positive. Consequently
$`m=3(u-v')`$ is a multiple of six. This excludes all three possibilities
$`1,-3,-5`$. $`\square`$

### Heights of the lift

The [height argument][heights] moves the powers of $`Y`$ to the right,
turning each remaining factor into a power of $`Y^d U Y^{-d}`$.
When $`\kappa=0`$ it forces $`\sum_i\epsilon_i=\pm1`$. When $`\kappa=1`$
it gives two linear equations in the powers for each sign pattern.
In both cases comparing moments of the exponents of the trace rules
out every reduced word with $`k\ge5`$ and $`n\le10`$. There is also
a [test for widely separated heights][gaps] at arbitrary length.

## Approximating the unknot

How much can one infer from finitely many Taylor coefficients? Stanford
[9] uses braid commutators to match finite type invariants through any
given order. Kalfagianni [10, Theorem 1.2] matches colored Jones values at
prescribed roots of unity. Here we combine commutators with a theorem of
Thom [11] about words in unitary matrices.

**Theorem.** Fix finitely many roots of unity, an integer $`r\ge1`$ and
$`\epsilon>0`$. There are knots of braid index exactly four for which
$`V_K-1`$ vanishes to order at least $`r`$ at each prescribed root and

```math
\max_{|t|=1,\ \mathrm{Re}\,t\ge0}|V_K(t)-1|<\epsilon.
```

Among these knots $`|V_K(2)|`$ is unbounded. They can all be chosen with
writhe three and fold a half twist, the case of unknot detection above.

### Matching the derivatives

Include $`1,-1`$ among the roots and increase $`r`$ to at least four.
Let $`M`$ run through even multiples of the orders of all $`-\zeta`$ for
the prescribed roots $`\zeta`$. Put

```math
X=(\sigma_1\sigma_3^{-1})^M,\qquad Y=\sigma_2 X\sigma_2^{-1}.
```

Both braids fix the strands individually, have writhe zero and fold to
the identity.

At each $`\zeta\ne-1`$, the generators are diagonalizable with eigenvalues
$`1,-\zeta`$, so $`A(X)=A(Y)=I`$. At $`-1`$ we have
$`A(X)=I+M(e_1+e_3)e_2^T`$. Since $`A_2`$ fixes $`e_1+e_3`$, the two
matrices commute there. Thus every commutator specializes to $`I`$ at
all the roots. Further commutators double the guaranteed order of
vanishing at each step, by

```math
[G,H]-I=(GH-HG)G^{-1}H^{-1}.
```

Work first in the abstract free group on $`X,Y`$. Start with the free
pair $`XYX^{-1},X^2YX^{-2}`$ and repeatedly replace a pair $`P,Q`$ by
$`[P,Q],P[P,Q]P^{-1}`$. Each new pair is free, since the conjugates
$`P^j Q P^{-j}`$ freely generate by word reduction, and the new pair
consists of quotients of consecutive conjugates. After enough steps every
word $`\gamma`$ in the pair satisfies $`A(\gamma)=I+O((t-\zeta)^{r+1})`$
at every root. Every nonempty reduced word in the pair starts with a
positive power of $`X`$ and ends with a negative power when reduced in
$`X,Y`$.

### Uniform approximation

By Thom [11, Corollary 1.2], choose a nontrivial word in this last pair
whose value on **any** two unitary matrices of size three differs from
$`I`$ by less than $`\epsilon/5`$ in operator norm. Use the same word
$`\gamma`$ for all $`M`$. Close $`\gamma\delta`$ to get a knot $`K`$.
Subtract (1) for the unknot $`\widehat\delta`$. The folded terms cancel,
giving

```math
V_K-1=\frac{t(t^2+t+1)}{t+1}
\,\mathrm{tr}\big((A(\gamma)-I)A(\delta)\big).
```

The extra order covers the pole at $`-1`$. On the open right semicircle
the prefactor has modulus $`g/d\le3/2`$. In the unitary basis the trace
has modulus at most $`3\epsilon/5`$. The bound extends to the endpoints
by continuity.

### Distinguishing the knots

Now set $`t=2`$ and $`T=A_2`$. For each nonzero integer $`a`$, as
$`M\to\infty`$,

```math
2^{-M|a|}A(X^a)\longrightarrow
\begin{cases}
e_1\ell_1 & a>0,\\[2pt]
e_3\ell_3 & a<0,
\end{cases}
\qquad
\ell_1=(1,-1/3,0),\quad \ell_3=(0,-2/3,1).
```

These are the two extreme eigenprojections of $`A_1 A_3^{-1}`$, with
eigenvalues $`-2,-1/2`$. For $`Y`$ conjugate by $`T`$. In the reduced
word, successive powers alternate between $`X`$ and $`Y`$. Every
intermediate scalar $`\ell_i T^{\pm1}e_j`$ is nonzero for
$`i,j\in\{1,3\}`$. The trace closes the product with the scalar
$`\ell_3 A(\delta)e_1=-4/3`$ by the signs of the first and last powers.
Thus if $`N`$ is the reduced word length in $`X,Y`$, then
$`2^{-MN}\,\mathrm{tr}\,A(\gamma\delta)`$ tends to a nonzero limit.
This proves the assertion about $`V_K(2)`$.

Finally the *braid index* is the fewest strands needed to present the
knot. A knot of index at most three has a three-braid presentation, by
adding strands if needed. For its even writhe $`w`$ the analogue of (1)
is $`V_K=x^w(t+t^{-1}+\mathrm{tr}\,B)`$. Here
$`x^{-w}\,\mathrm{tr}\,B`$ is real near $`\theta=0`$ by unitarity and
determinant one after scaling. Taking imaginary parts of $`x^{-2w}V_K`$
and using $`V_K=1+O(\theta^4)`$ gives

```math
2\sin(w\theta)(\cos(2\theta)-\cos(w\theta))=O(\theta^4).
```

Thus $`w(w^2-4)=0`$. Since $`V_K(-1)=1`$, the trace at $`-1`$ is
$`2+(-1)^{w/2}`$. For $`w=0`$, trace three forces $`LR`$ in the normal
forms of [8] by the bound $`2+pq`$. For $`w=\pm2`$, trace one forces
the periodic form $`(\sigma_1\sigma_2)^{\pm1}`$. All these close to the
unknot, whereas $`|V_K(2)|>1`$ for large $`M`$. $`\square`$

## What remains

The [twist-number reduction](jones-twist-regions.md) is uniform in the
exponents, but the number of sites is unbounded. To settle the general
case by this method we need an argument about arbitrary templates.
The [eight-site calculation][eight] is incomplete.
The finite calculations suggest studying when the affine identities
force disks or annuli between twist circles. Even a theorem handling
all positive-dimensional families would still leave the isolated
solutions.

One concrete problem is to decide whether the [forest sum][forest]
can vanish identically on a graph with no one- or two-edge cut when
all edge slopes are nonzero. Nonvanishing would extend the determinant
obstruction beyond series-parallel graphs.

The [state-circle approach](jones-state-coefficients.md) gives a
restriction on every diagram of a possible counterexample. If the
loops on each zero-factor circle do not interlace at either end,
then at least one end must lack a perfect matching of nonzero
weights. With interlacing loops, even two nonzero matchings can
[cancel each other][cancel]. We can compute a fixed number of terms
after the first $`\lceil m/2\rceil`$ forced zeros from $m$ zero factors.
What is missing is a structural reason why enough terms must survive,
or a way to simplify diagrams when they do not.

[cancel]: jones-state-coefficients.md#a-cancellation-with-interlaced-loops

At absolute writhe one and three, we still need to treat the mixed
words in the [four rows](#restrictions-on-the-fold). Even the
[nineteen two-pair cases](jones-mixed-folds.md) in the last row still
allow lifts of arbitrary length. For a fold given
by a single power times a full twist or its powers, the first unresolved
case in (4) has five agreements, at least eleven letters $`Y^{\pm1}`$
and at least five nonzero powers.
Each of the three surviving folds admits a lift closing to the unknot,
so a condition on the fold alone cannot settle these cases.

For $`\kappa=1`$ the trace condition even gives an
[integral unitary conjugacy][integral] to the matrix of an unknot
braid. The remaining [orbit question][orbit] asks whether one can
reach the fixed line of the normalized matrix by a word in the braid
generators of the lift.

For each remaining fold with matrix $`B`$ we need to understand all
four-braid lifts satisfying the Laurent polynomial identity

```math
g\,\mathrm{tr}\,A=t^{(1-w)/2}+t^{-(1+w)/2}-f-\mathrm{tr}\,B.
```

Checking this at finitely many roots, even to high order, cannot by
itself give unknot detection, as the approximation theorem illustrates.

On five strands, reducing $`V_K=1`$ to $`P_K=1`$ is now equivalent to
showing $`\Delta_K=1`$. A
[failure of this implication](jones-five-braids.md#what-remains) requires
Alexander span at least six. At $`|w|\ge6`$ it also requires an Alexander
zero on the unit circle with argument strictly between zero and $`\pi/3`$.
Even the joint reduction using both polynomials is open beyond five
strands.

## References

1. Vaughan F. R. Jones, "A polynomial invariant for knots via von Neumann
   algebras," *Bulletin of the American Mathematical Society* **12**(1) (1985),
   103–111.
2. Vaughan F. R. Jones, "Ten problems," in *Mathematics: Frontiers and
   Perspectives*, American Mathematical Society, Providence, 2000, 79–91.
3. Louis H. Kauffman, "State models and the Jones polynomial," *Topology*
   **26**(3) (1987), 395–407.
4. Dmitriy Korzun, Elena Lanina, and Alexey Sleptsov, "Closed 4-braids and the
   Jones unknot conjecture," *Annales de l'Institut Henri Poincaré D* **13**(4)
   (2026), 711–746.
   [arXiv:2402.02553](https://arxiv.org/abs/2402.02553).
5. Vasudha Bharathram, Joan S. Birman and Tara E. Brendle, "The Burau
   representation of the braid group is faithful for $`n=4`$,"
   [arXiv:2607.05283v2](https://arxiv.org/abs/2607.05283v2) (2026).
6. Juan González-Meneses, "The $`n`$-th root of a braid is unique up to
   conjugacy," [arXiv:math/0306070](https://arxiv.org/abs/math/0306070).
7. Tamás Kálmán, "Meridian twisting of closed braids and the Homfly
   polynomial," [arXiv:0803.0103](https://arxiv.org/abs/0803.0103).
8. Dieter Erle, "Calculation of the signature of a 3-braid link,"
   *Kobe Journal of Mathematics* **16**(2) (1999), 161–175.
   [Full text](https://doi.org/10.24546/E0003685).
9. Ted Stanford, "[Braid commutators and Vassiliev invariants][stanford],"
   *Pacific Journal of Mathematics* **174**(1) (1996).
10. Efstratia Kalfagianni, "[A note on quantum 3-manifold invariants and
    hyperbolic volume][kalfagianni]," Theorem 1.2.
11. Andreas Thom, "Convergent sequences in discrete groups,"
    [arXiv:1003.4093](https://arxiv.org/abs/1003.4093).

[stanford]: https://msp.org/pjm/1996/174-1/pjm-v174-n1-p08-p.pdf
[kalfagianni]: https://users.math.msu.edu/users/kalfagia/RTW4.pdf
[shape]: jones-twist-regions.md#the-shape-of-the-solutions
[eight]: jones-planar-templates.md#reproducing-the-calculation
[end]: jones-end-graph.md
[forest]: jones-end-graph.md#a-nonvanishing-test
[parity]: jones-end-graph.md#a-parity-test-on-any-end-graph
[odd]: jones-end-graph.md#capping-only-the-odd-slopes
[heights]: jones-lift-heights.md
[sparse]: jones-lift-heights.md#few-nonzero-powers
[gaps]: jones-lift-heights.md#a-gap-criterion
[integral]: jones-lift-heights.md#an-integral-conjugacy
[orbit]: jones-lift-heights.md#the-remaining-orbit-question
[values]: jones-five-braids.md#the-alexander-value
