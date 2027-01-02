# Zero displacements in a gap

- [How much space for the working parent][space]
- [One negative offset](#one-negative-offset)
- [A cyclic permutation for a group](#a-cyclic-permutation-for-a-group)
- [Separating overlapping cycles](#separating-overlapping-cycles)
- [Arbitrary positive and negative offsets][general]
- [Keeping a further gap](#keeping-a-further-gap)
- [Checks and sources](#checks-and-sources)

## How much space for the working parent

At a [working gap][gap] before $`g`$ the old edges crossing have
lengths $`[k,m]`$, and $`x=g-k`$ is a parent on the left.
Open $`n`$ places there. Place $`i`$ from 0 gives length
$`k+i+d`$ at parent $`x-d`$. We consider parents on the left
of the original cut. The offsets $`d`$ can have both signs.

We need a permutation of $`[0,n-1]`$ with a prescribed multiset of
displacements $`\pi(i)-i`$. We allow $`w`$ copies of 0, namely
leaves at $`x`$. The sum of all offsets must be zero. When is
that enough?

**Theorem.** Suppose the nonzero offsets have sum zero, minimum
$`-a`$ and maximum $`b`$. Put $`h=a+b`$. Each of the following
bounds on $`w`$ suffices.

1. If $`-a`$ is the only negative offset,
   $`w\ge a-1+\lfloor(2-2/a)b\rfloor`$.
2. Always, $`w\ge3h^2`$. In fact $`O(h^{5/3}(\log h)^{1/3})`$
   suffices with an absolute constant. An [explicit bound][general]
   also takes account of how many different offsets occur.

The first statement works with signs reversed by taking the inverse
permutation. Neither bound depends on the multiplicities. It is
useful to compare these bounds with [three offsets][three], where
there is an exact answer, and with the [interval theorem][interval],
where a long enough interval in the support removes the need for
extra zeros. Here the support can have arbitrary holes.

At least $`D-1`$ zeros are needed for the two offsets $`-D,D`$
occurring once each. The first bound therefore has the right order
of growth for $`a=b=D`$. If there are no nonzero offsets just take
the identity. Any further zeros can always be fixed points.

## One negative offset

Pad the list of **positive** offsets to length $`ta`$ with fewer
than $`a`$ zeros. Its sum is divisible by $`a`$. Order this list
increasingly and split it into groups of $`a`$ entries, each of
sum divisible by $`a`$. While at least two groups remain, take a
group from the first $`2a-1`$ unassigned entries by the
[Erdős–Ginzburg–Ziv theorem][egz]. The last group is automatic.

Let $`M_j,Q_j`$ be the maximum and the average in group $`j`$.
We will need $`M_j-Q_j`$ more zeros to realize that group with
$`Q_j`$ copies of $`-a`$. **The total cost is bounded**, however
many groups are present.

To see this, for $`1\le l\le b`$ let $`u`$ be the number of
entries below $`l`$. At least $`\lfloor(u+1)/a\rfloor-1`$ groups
are entirely below $`l`$. Indeed take groups until fewer than
$`2a-1`$ small entries remain. Hence in $`\sum_j(M_j-Q_j)`$ the
contribution of level $`l`$ is at most

```math
t-\lfloor(u+1)/a\rfloor+1-(ta-u)/a\le2-2/a.
```

Here a group maximum contributes one for each level it reaches,
and an average contributes the fraction of entries reaching that
level. Summing proves the first bound, subject to the construction.

## A cyclic permutation for a group

Take one group of $`a`$ entries, maximum $`M`$, sum $`aQ`$.
By [Hall's finite abelian group theorem][hall], order them as
$`d_0,\ldots,d_{a-1}`$ so that $`i+d_i`$ have distinct residues
modulo $`a`$. Use the interval $`[0,a+M-1]`$. Map each
$`i\in[0,a-1]`$ to $`i+d_i`$. From each of these destinations
walk down by steps of size $`a`$ to its representative in
$`[0,a-1]`$.

The downward paths use different residues. Their endpoints are
precisely the initial places in some order, so we have disjoint
cycles. The number of downward steps is $`Q`$ by summing the
displacements. We used $`a+Q`$ places. Fix the remaining
$`M-Q`$ individually. Concatenate these intervals. Since the sum
of the $`Q_j`$ is the required number of negative offsets, this
proves the first assertion. $`\square`$

For example with $`a=4`$, use the group $`1,1,2,4`$ in order
$`1,1,2,4`$. The first destinations are $`1,2,4,7`$. The paths
back add $`4\to0`$ and $`7\to3`$. The places 5 and 6 are fixed.

## Separating overlapping cycles

Here is a way to save space when packing cycles of prescribed
differences. We can allow overlaps temporarily.

**Packing lemma.** Suppose we have simple directed cycles on integer
sites in $`[0,h-1]`$ with $`r`$ steps altogether. Sites may have
one of $`p`$ types. Thus a vertex is a pair of a site and a type.
We may translate each cycle and may pass from one permutation to
a disjoint copy of the same set of sites. We wish to keep every
directed step with its displacement and both endpoint types. Steps
may be regrouped into new cycles. We can also use loops.

For any integer $`q\ge1`$ put $`W=q+h-1`$. We need at most

```math
B=\left\lfloor
\frac{\log(pW)+r\log(1+(\rho-1)/q)}{\log\rho}
\right\rfloor,\qquad \rho>1
```

copies of the $`pW`$ vertices on sites $`[0,W-1]`$.

Translate each cycle independently by a uniform integer in
$`[0,q-1]`$. For a given vertex $`v`$, a cycle of length $`l`$
has probability at most $`l/q`$ of visiting it and visits it at
most once. Write $`X_v`$ for the load. Convexity of the exponential,
or just the binomial theorem, gives

```math
\mathbb E\sum_v\rho^{X_v}
\le pW\prod_l(1+l(\rho-1)/q)
\le pW(1+(\rho-1)/q)^r,
```

where the product is over the cycles. Some choice therefore has
all loads at most $`B`$. It can be found by choosing each translation
in turn so as not to increase the conditional expectation.

Each vertex now has equal incoming and outgoing degree. Add loops
to make both equal to the maximum load. Split each vertex into
a source and a target. This gives a regular bipartite multigraph,
a union of perfect matchings by Hall's marriage theorem. Each
matching gives a permutation on one copy of the vertices. This
keeps every directed step. $`\square`$

## Arbitrary positive and negative offsets

First use up as many requests as possible in full rotations. Let
$`s`$ be the number of different nonzero offsets. For each
$`-i<0`$ supply mass $`i`$ times its multiplicity, and for each
$`j>0`$ demand mass $`j`$ times its multiplicity. Match these
masses greedily, exhausting at least one type each time and two
at the last step. This gives at most $`s-1`$ positive transfers.

For a transfer of mass $`M`$ from $`-i`$ to $`j`$, take
$`\lfloor M/(ij)\rfloor`$ copies of a rotation on $`i+j`$ places.
Addition of $`j`$ modulo $`i+j`$ uses $`j`$ copies of $`-i`$ and
$`i`$ copies of $`j`$. All remaining multiplicities are nonnegative
integers. The discarded fractional parts leave a total number
$`r`$ of nonzero requests satisfying

```math
r<(s-1)h\le (h-1)h.
```

Their sum is zero. Use the usual one-dimensional [Steinitz ordering][stei].
Starting at zero, take a negative step whenever the partial sum
is positive, a positive step when it is negative, and a positive
step at zero. The total guarantees an available step until the
end. The partial sums lie in $`[1-a,b]`$. Split this closed walk
at repetitions into simple cycles. The interval has $`h`$ sites.

Apply the packing lemma with $`p=1`$. Each copy now uses one fresh
interval of $`W`$ consecutive places. Thus for **any** $`q,\rho`$
as in the lemma it suffices to have

```math
w\ge WB-r.
```

For the quadratic bound, use $`q=h`$, $`\rho=2`$. With
$`\log(2h-1)\le(h+2)/3`$ and $`1/\log2<3/2`$ this gives

```math
WB-r\le 3h\left((h+2)/3+r/h\right)-r\le3h^2.
```

The logarithm estimate follows from its tangent at 6.

### A subquadratic bound

Put $`q=\lceil(h^4/\log(2h))^{1/3}\rceil`$. We may take $`r>0`$.
With $`\mu=r/q`$ and
$`\lambda=\min(1,\sqrt{\log W/\mu})`$, take $`\rho=e^\lambda`$.
Since $`e^\lambda\le1+\lambda+\lambda^2`$,

```math
B\le\mu+2\sqrt{\mu\log W}+2\log W.
```

Subtract $`r`$ from $`WB`$. The contribution of $`\mu`$ is
$`(h-1)r/q`$. The remaining terms are
$`O(\sqrt{rq\log(2h)}+q\log(2h))`$ since $`q\ge h`$ and
$`\log W=O(\log(2h))`$. With $`r<h^2`$ we get the stated bound.
$`\square`$

In particular if $`s`$ is bounded, $`q=h`$ and
$`\rho=\max(2,\log(2h))`$ already give
$`O_s(h\log(2h)/\log\log(3h))`$ zeros.

## Keeping a further gap

To insert again at an old right parent with offset $`e`$, keep
the two places next to the desired cut for the identity. As in
the [cut calculation][cut], this requires $`n+e`$ even and the
cut after $`(n+e)/2`$ places. For translations all displacements
must stay on their own side.

In the proofs above we have a list of independent permutations,
on intervals of length at most $`L`$. For the first proof take
$`L=h`$, for the second take $`L=\max(h,W)`$. Let $`w_0`$ be
the sufficient number of zeros from the corresponding proof.
Then it suffices to have

```math
w\ge w_0+|e|+2L.
```

Indeed a consecutive cut between whole intervals can divide the
constructed list into two parts whose sizes differ by at most
$`L`$, by taking the boundary nearest halfway. Each side of the
desired cut has room for one part and one extra fixed point. Fill
the rest with fixed points. In fact this proof only needs
$`w\ge w_0+|e|+L+2`$.

A [different construction][both] handles translations and reflections
together if one has many copies of a single reflection. There the
sum of translation offsets need not vanish.

## Checks and sources

[The script][script] tests the cyclic groups and the general packing
argument, including the separation into actual permutations.

```sh
uv run scripts/labeling-conjectures/check_padding.py
```

1. Paul Erdős, Abraham Ginzburg and Abraham Ziv,
   [Theorem in the additive number theory][egz], *Bulletin of the
   Research Council of Israel* **10F** (1961), 41–43.
2. Marshall Hall, Jr., [A combinatorial problem on abelian groups][hall],
   *Proceedings of the American Mathematical Society* **3** (1952),
   584–587.
3. OpenAI, [The Euclidean Steinitz–Bergström theorem][stei].
   The higher-dimensional result prompted the ordering question.
   Here the scalar proof above gives the actual width required.

[space]: #how-much-space-for-the-working-parent
[general]: #arbitrary-positive-and-negative-offsets
[gap]: graceful-gaps.md#which-gaps-work
[three]: graceful-dimers.md#a-closed-formula-with-a-zero-offset
[interval]: graceful-nullstellensatz.md#a-longer-interval-of-offsets
[cut]: graceful-mixed-gaps.md#leaving-a-gap-for-a-specified-vertex
[both]: graceful-two-anchors.md
[script]: ../scripts/labeling-conjectures/check_padding.py
[egz]: https://www.renyi.hu/%7Ep_erdos/1961-25.pdf
[hall]: https://doi.org/10.2307/2032592
[stei]: https://github.com/openai/math/tree/main/preprints/The-Euclidean-Steinitz-Bergstrom-theorem-September-24-2026
