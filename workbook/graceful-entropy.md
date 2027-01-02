# Counting completions at an average of leaf counts

- [An inequality across different directions][mean]
- [A discrete transport inequality](#a-discrete-transport-inequality)
- [Averaging integer potentials](#averaging-integer-potentials)
- [Other dimer models](#other-dimer-models)
- [From a permanent to one coefficient](#from-a-permanent-to-one-coefficient)
- [Checks and sources](#checks-and-sources)

## An inequality across different directions

In the [dimer construction][dimers] we restore $`n`$ leaves at
specified parents. Each place $`x`$ must take a different length
$`y`$. Parent $`j`$ gives $`y=x+d_j`$. We may forbid individual
choices. Let $`Z(w)`$ count completions at the vector $`w`$ of parent
counts. More generally, give each allowed edge a positive real weight
and sum the products of edge weights over completions.

Assume there are three offsets, or four satisfying the
[period and gcd hypotheses][round]. Under those hypotheses the
rounding theorem gives a completion at every integral average of
feasible count vectors. We can also bound **how many**.

**Theorem.** If $`w=(w_1+\cdots+w_k)/k`$ is integral, then

```math
Z(w)^k\ge\prod_{i=1}^k Z(w_i).
```

The interesting case is four offsets. The $`w_i`$ need not be
collinear. We compare numbers for every choice of positive weights.
The [inequalities on a line][line] give stronger statements about
polynomials in the weights but use only one direction at a time.

For example on five places with offsets $`(-3,0,1,2)`$ we get

| Counts | Completions |
|---|---|
| $`(1,1,3,0)`$ | 2 |
| $`(2,0,0,3)`$ | 1 |
| $`(0,5,0,0)`$ | 1 |
| $`(1,2,1,1)`$ | 4 |

These are all the possibilities. The last vector is the barycenter
of the first three. No three of the four vectors are collinear.

The proof combines rounding of differences with the transport idea
of [1]. A recent paper on [Schur positivity][schur] prompted the
question of how to pass from inequalities at individual points to
inequalities on whole fibers. We need more than two inputs at once.
Here is a proof including that step.

## A discrete transport inequality

Let $`f_1,\ldots,f_k`$ and $`g_0,\ldots,g_{k-1}`$ be nonnegative
functions of finite support on $`\mathbb Z^d`$. For points $`x_i`$
write

```math
y_j=\left\lfloor\frac{\sum_i x_i+j\mathbf 1}{k}\right\rfloor,
\qquad 0\le j<k,
```

rounding separately in each coordinate. Suppose that for all inputs

```math
\prod_i f_i(x_i)\le\prod_j g_j(y_j).
```

Then

```math
\prod_i\sum_x f_i(x)\le\prod_j\sum_y g_j(y).
```

It suffices to prove this in one dimension. With the other coordinates
fixed, sum over the last coordinate by the one-dimensional result.
The resulting functions on $`\mathbb Z^{d-1}`$ meet exactly the same
hypothesis.

Normalize each $`f_i`$ to a probability law, ignoring the trivial
case of a zero sum. Draw all $`X_i`$ using the same uniform point of
$`(0,1)`$ in their increasing quantile functions. Let $`Y_j`$ be
the rounded outputs. For the ordinary discrete entropy
$`H(X)=-\sum_x p_x\log p_x`$ we claim

```math
\sum_i H(X_i)\le\sum_j H(Y_j).
```

To see this, record the points in $`(0,1)`$ where the quantile
functions jump. Count a jump of size $`s`$ as $`s`$ unit jumps at
the same point. For any one function the consecutive gaps between
its jumps, including the endpoints 0 and 1, are its probabilities
with possible extra zeros. Entropy is the sum over its gaps of
$`\phi(t)=-t\log t`$, with $`\phi(0)=0`$.

Pool all the jumps in increasing order. Each input divides them into
gaps by linking a point to the next one of the same input. Thus the
list of gap starts across the inputs consists of $`k`$ zeros and
all the jumps. The list of ends consists of all the jumps and
$`k`$ ones. The sum of $`\phi`$ of the gap lengths is maximized
by pairing the two sorted lists **in order**. Indeed, if
$`a\le b\le c\le d`$, replacing $`[a,d],[b,c]`$ by
$`[a,c],[b,d]`$ balances the lengths without changing their sum.
Concavity proves the claim by removing inversions.

Each unit increase of $`\sum_i X_i`$ increases just one output by
one, visiting the outputs in cyclic order. At ties we can read the
jumps one by one. Thus each output links jumps $`k`$ indices apart
in the pooled list. This is precisely the sorted pairing, proving
the entropy inequality.

Finally for a function $`f`$ positive on the support of a finite
law $`X`$, concavity of the logarithm gives

```math
\mathbb E\log f(X)+H(X)\le \log\sum_x f(x).
```

There is equality for the normalized law of $`f`$. Sum the equalities
for the inputs, apply the pointwise hypothesis and the entropy
inequality, then use the upper bounds for the outputs. Exponentiating
proves the transport inequality. $`\square`$

## Averaging integer potentials

Assume all input counts are feasible. Use the same cyclic group and
three rules $`0,b,c`$ for all matchings, as in the
[rounding proof][pot]. We regard each matching as a vector on the
edges, with entries 0 and 1.

For the mean count $`w`$ take an integer reference vector $`R`$
with the required row sums, column sums and totals in the three
rules. As before it can have negative entries and use forbidden
edges. Its existence uses the **ordinary** sum equation and
integrality of $`w`$. Take arbitrary integer references $`R_i`$ for
the first $`k-1`$ inputs, for instance actual matchings. For the
last one take

```math
R_k=kR-\sum_{i<k}R_i.
```

This is an integer reference for $`w_k`$ since the constraints are
linear.

Relative to any such reference, all matchings with its totals have
a unique representation $`R_i+Lx_i`$, with $`x_i`$ an integer
potential normalized to zero at site 0. Indeed [the polynomial
identity][pot] gives

```math
(Lx)_{u,0}=x_{u-c}-x_{u-b},\qquad
(Lx)_{u,b}=x_u-x_{u-c},\qquad
(Lx)_{u,c}=x_{u-b}-x_u.
```

The last two differences are integral and their steps generate the
group, giving integrality and uniqueness after normalization.
Keep only potentials giving an actual matching on the allowed
edges. Conversely such a matching has the required ordinary counts,
since the split of any merged pair is forced by the sum equation.

For any $`k`$ such input potentials take the rounded outputs $`y_j`$
of the transport inequality. Each entry of $`R+Ly_j`$ is an integer
rounding of the average input entry. This follows because each
row of $`L`$ takes a difference of two coordinates and the same
rounding shift is used on both. Hence all output vectors are
matchings with the mean counts. Also $`\sum_j y_j=\sum_i x_i`$,
so the pooled edge multiset is unchanged.

On potential space use as $`f_i`$ the matching weight relative to
$`R_i`$, zero off valid potentials. Use the weight relative to $`R`$
for each $`g_j`$. The pointwise inequality holds with equality
whenever all inputs are valid, by preservation of the edge multiset.
The functions have finite support by uniqueness. The transport
inequality proves the theorem. $`\square`$

## Other dimer models

The same proof applies to weighted perfect matchings of any finite
bipartite graph embedded in a connected closed oriented surface.
Orient edges from black to white. Fix one matching $`M_0`$.
Grade a matching $`M`$ by the integral homology class of the cycle
$`M-M_0`$. At an integral mean of classes, the sum of matching
weights is at least the geometric mean of the corresponding sums.

Indeed, complete the embedding to a cell decomposition, requiring
zero on added edges. Subdivided edges carry the same flow on each
piece. For each reference use $`M_0`$ plus an integral cycle
representing the desired class, taking the last reference as before.
Matchings differ from their reference by boundaries of integral sums
of faces. Every oriented edge sees the difference of the potentials
on its two incident faces. The face coefficients are unique after
one is fixed to zero, since the dual graph is connected. These are
exactly the properties used in the proof.

For the torus, full support at every integral height in the polygon
is known [7, Theorem 10]. See [2, Lemma 6.1] for a proof using face
potentials. Here we compare the sizes of the fibers as well. It is
important that the average be integral **in the height lattice**.
Taking ordinary coordinates after projecting several classes to
one may destroy the result.

## From a permanent to one coefficient

Write $`P(t)=\sum_v Z(v)t^v`$ with fixed positive edge weights,
and define

```math
C_w=\inf_{t_j>0}\frac{P(t)}{t^w}.
```

For a feasible count vector $`w`$ in the three- or four-parent
problem, we have

```math
\frac{C_w}{n+2}\le Z(w)\le C_w.
```

The upper bound follows by keeping just one term. For the lower
bound, the theorem shows that $`\log Z(w)`$ lies on the upper
boundary of the convex hull of the points $`(v,\log Z(v))`$.
Indeed any rational convex combination giving $`w`$ can be treated
by repeating inputs. The largest possible weighted average of the
logarithms is attained with rational proportions since the constraints
are rational. A supporting affine majorant through this point gives
a vector $`s`$ with

```math
\log Z(v)\le\log Z(w)+s\cdot(v-w).
```

Set $`t_j=\exp(-s_j)`$. Every summand after division by $`t^w`$
is at most $`Z(w)`$.

It remains to count the summands. With three parents there are at
most $`n+1`$ possibilities for the middle count, which determines
the others. With four use the [height coordinates][line]. They
lie in a translate of a lattice of index $`m`$ in the triangle
$`r,s\ge0`$, $`r+s\le n`$. The index follows from
$`\gcd(m,b,c)=1`$, and $`m\ge n`$ by injectivity. A collinear set
has at most $`n+1`$ points. Otherwise triangulate the convex hull
using all $`N`$ occupied points. There are at least $`N-2`$
triangles, each of area at least $`m/2`$ by the determinant formula.
Thus $`N\le n^2/m+2\le n+2`$, as required.

### A bound directly from fractional data

With unit weights, let $`Q`$ be any fractional completion giving
integral counts $`w`$. The permanent bound [3, equation (2)] gives

```math
Z(w)\ \ge\ \frac{1}{n+2}
\exp\left(\sum_e \left[(1-Q_e)\log(1-Q_e)-Q_e\log Q_e\right]\right).
```

Indeed apply that bound to the matrix with entry $`t_j`$ on each
allowed edge of parent $`j`$ and zero elsewhere, with
doubly stochastic witness $`Q`$. Divide by $`t^w`$ and take the
infimum. Terms $`0\log0`$ are zero.

The count bound can grow exponentially. Take $`n=3l+1`$ places
with offsets $`-1,0,1`$. Give each available off-diagonal choice
weight $`1/3`$ in $`Q`$ and put the balance on the diagonal.
The counts are $`(l,l+1,l)`$. Each interior row contributes
$`\log(4/3)`$ in the exponent and the two end rows contribute
zero. Thus there are at least $`(4/3)^{n-2}/(n+2)`$ completions.
Here we can check directly. Each permutation consists of disjoint
adjacent swaps and fixed points, giving $`\binom{n-l}{l}`$ choices.

### How the entropy estimate enters

For any law on matchings with expected counts $`w`$, its entropy
is at most $`\log(n+2)+\log Z(w)`$ for unit edge weights.
Indeed condition on the count vector. Its entropy is at most
$`\log(n+2)`$, and the average conditional entropy is at most
the average of $`\log Z(v)`$, bounded by $`\log Z(w)`$ as above.
Thus quantitative entropy results like [4] give bounds even on
a prescribed coefficient once the averaging inequality is known.
For bipartite graphs [3] gives the stronger displayed estimate
when $`n>2`$. The noncommuting extension in [5] led us back to
that permanent inequality.

The [fractional model for a whole tree][frac] allows the order of
the old vertices to vary. Its variables do not give a single dimer
graph with the fixed rules needed here. An average of orders there
still need not give the required coefficient by this argument.

## Checks and sources

[The script][check] checks the averaged coefficient inequality on
small weighted examples, including triples not on a line. The
proof holds for arbitrary numbers of inputs.

```sh
uv run scripts/labeling-conjectures/check_dimer_entropy.py
```

1. Nathael Gozlan, Cyril Roberto, Paul-Marie Samson and Prasad Tetali,
   [Transport proofs of some discrete variants of the Prékopa–Leindler
   inequality][transport], arXiv:1905.04038, Theorem 8.
2. Mounir Nisse, [Harnack polynomials and Descartes' rule of signs][niss],
   arXiv:2612.06475.
3. Leonid Gurvits, [Unleashing the power of Schrijver's permanental
   inequality with the help of the Bethe approximation][gurvits],
   arXiv:1106.2844.
4. OpenAI, [Approximate counting and entropy of perfect matchings][oa],
   manuscript collection, result 113.
5. Cinna Davis and OpenAI Codex,
   [Quantum Schrijver and Bethe inequalities][qs], result 138.
6. Jike Liu, [Convexity and Schur positivity][schur],
   arXiv:2612.49094.
7. Álvar Ibeas Martín, [Full support of the Kasteleyn operator
   associated with a bipartite toroidal graph][ibeas], arXiv:1206.5178.

[mean]: #an-inequality-across-different-directions
[ibeas]: https://arxiv.org/abs/1206.5178
[dimers]: graceful-dimers.md
[round]: graceful-dimers.md#three-or-four-translations
[line]: graceful-dimers.md#which-coefficients-survive
[pot]: graceful-dimers.md#rounding-in-a-polynomial-ring
[frac]: https://aixiv.online/abs/2612.05927
[check]: ../scripts/labeling-conjectures/check_dimer_entropy.py
[schur]: https://arxiv.org/abs/2612.49094
[transport]: https://arxiv.org/abs/1905.04038
[niss]: https://arxiv.org/abs/2612.06475
[gurvits]: https://arxiv.org/pdf/1106.2844#page=1
[oa]: https://github.com/openai/math/blob/main/lean/docs/113.md
[qs]: https://github.com/1337isnot1337/solved-conjectures/tree/main/results/quantum-schrijver
